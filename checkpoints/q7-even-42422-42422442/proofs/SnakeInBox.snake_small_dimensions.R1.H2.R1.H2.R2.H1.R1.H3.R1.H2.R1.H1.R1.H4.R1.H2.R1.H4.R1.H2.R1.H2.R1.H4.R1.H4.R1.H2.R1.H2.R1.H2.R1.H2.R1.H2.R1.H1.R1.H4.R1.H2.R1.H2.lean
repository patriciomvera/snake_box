import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s32332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 8781623046772594769956) (lf 57349)) (node (lf 88255274414894044227608610) (lf 900815593925050414) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 516151) (lf 9298077834343338311710) (lf 516151) (lf 516151)) (node (lf 6510338079) (lf 1130522266074546232) (lf 6510338079) (lf 6510338079))) (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 1008918473160097827) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 9298077842039919706156) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 134149546344456) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361898505) (lf 3441023) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638464533) (lf 963869282075574288) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 7896107289032050409536) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958063) (lf 9002749776382260445198) (lf 1958063) (lf 1958063))) (node (node (lf 1253401) (lf 1135014318682636312) (lf 1253401) (lf 1253401)) (node (lf 31339638497305) (lf 7379517368183718068248) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426915254295) (lf 1130494775867523092) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852597305) (lf 135252279214136) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1204363) (lf 3326247) (lf 7674737355146901635140) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 918833290969448500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 175926223011896) (lf 7084369471799921393704) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401323098192) (lf 140754334285892) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 110512261111943) (lf 3440987) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739125901) (lf 711652306021711888) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745161) (lf 7379562416274619760686) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 7969930263337716285448) (lf 16577781927) (lf 16577781927))) (node (node (lf 10182836929063844724740) (lf 107214463729680) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322458773) (lf 1008916274136809488) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978771065159878) (lf 9298122895628379537484) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1908945) (lf 7969741118750436147220) (lf 1908945) (lf 1908945))) (node (node (lf 119307280507017) (lf 918823944785068062) (lf 119307280507017) (lf 119307280507017)) (node (lf 7084382990303170461848) (lf 8265105198911463276568) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 135804653068439) (lf 1130512368188047382) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153060609606975676) (lf 129756331606096) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 1008906378532118582) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 9298167911833444024360) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1130538760896692312) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3178857) (lf 13624254603) (lf 13624254603)) (node (lf 12819226791) (lf 864777994168942608) (lf 12819226791) (lf 12819226791)) (node (lf 119310502109321) (lf 7379517383576880857140) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 127552744914956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1482901) (lf 123158389325840) (lf 1482901) (lf 1482901)) (node (lf 93696104703966975552176150) (lf 9297870665461944008728) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101206733) (lf 1130531058946473992) (lf 15101206733) (lf 15101206733)) (node (lf 16980549875) (lf 9076536757075279380502) (lf 16980549875) (lf 16980549875))) (node (node (lf 12617678988) (lf 900812295390167080) (lf 12617678988) (lf 12617678988)) (node (lf 1564861) (lf 8264916051025648255006) (lf 1564861) (lf 1564861)) (node (lf 53332287234073) (lf 14496235547) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 135255768875116) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3473729) (lf 2617368583) (lf 2617368583)) (node (lf 101716168335497) (lf 1135012670153392192) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217821732469624815622) (lf 7084369473998944649260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 81372987424776) (lf 7315693637) (lf 7315693637))) (node (node (lf 17043571204107) (lf 3408249) (lf 17043571204107) (lf 17043571204107)) (node (lf 1581225) (lf 918828887084204048) (lf 1581225) (lf 1581225)) (node (lf 1925323) (lf 7379562420672666271798) (lf 1925323) (lf 1925323)) (node (lf 15906676909) (lf 107761669537806) (lf 15906676909) (lf 15906676909))) (node (node (lf 118208171548823) (lf 864780748853870616) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 8264916047727113371672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564352149) (lf 1130537656284774412) (lf 14564352149) (lf 14564352149)) (node (lf 7986667575) (lf 108862791794726) (lf 7986667575) (lf 7986667575))) (node (node (lf 1335331) (lf 864785697394393132) (lf 1335331) (lf 1335331)) (node (lf 12953559221) (lf 7379517371482252951582) (lf 12953559221) (lf 12953559221)) (node (lf 778315) (lf 1130537657895387172) (lf 778315) (lf 778315)) (node (lf 3162383) (lf 8560118002699601379364) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548871) (lf 3490079) (lf 9003056033251550101540) (lf 548871)) (node (lf 6641602578041397330052) (lf 963865983540641827) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575607) (lf 6641602578033813061672) (lf 12953575607) (lf 12953575607)) (node (lf 15101321431) (lf 1107986671322202139) (lf 15101321431) (lf 15101321431))) (node (node (lf 13745036271621) (lf 3391821) (lf 13745036271621) (lf 13745036271621)) (node (lf 15771984011) (lf 1135019267223158860) (lf 15771984011) (lf 15771984011)) (node (lf 57730333745223) (lf 6715425586424339398702) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927719) (lf 7305658325498614562824) (lf 7449927719) (lf 7449927719))) (node (node (lf 1225023080250851340) (lf 10939293712) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93091568025198314593337380) (lf 900819985864507408) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1062962225558880396) (lf 8265060184905422045248) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958125) (lf 90169885884436) (lf 1958125) (lf 1958125))) (node (node (lf 31337759301641) (lf 774706001822973982) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543145) (lf 7379562404179991855128) (lf 4362543145) (lf 4362543145)) (node (lf 103366625961301253300994070) (lf 1130517865612050452) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693418338057388088) (lf 118760409858116) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1597587) (lf 3375405) (lf 7969930296323065118788) (lf 1597587)) (node (lf 100617059360903) (lf 1008905283517022260) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197728441) (lf 9297978760649094119464) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345441489) (lf 1130533262130511942) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 110512261243017) (lf 3408225) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992653) (lf 810731499300257808) (lf 12684992653) (lf 12684992653)) (node (lf 119310502125765) (lf 9298023799943902789678) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274537) (lf 1153055654153191432) (lf 7047274537) (lf 7047274537))) (node (node (lf 99516071190675) (lf 105557613084688) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 1135019264605519888) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1071978771065127054) (lf 1130480481410842632) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7986896979) (lf 108861718052886) (lf 7986896979) (lf 7986896979))) (node (node (lf 119309428007061) (lf 963857187447791646) (lf 119309428007061) (lf 119309428007061)) (node (lf 864792845495894168) (lf 6715371534432717832222) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9076798002144061571222) (lf 1130537656955863062) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640652382) (lf 17181573200) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 900827140743299136) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940559313576148996) (lf 7379481350381815316524) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 1130537662458789992) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 131404458746023) (lf 1008893184392282128) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906121) (lf 7896071253637961613364) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792429645) (lf 17181016076) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 17044108140551) (lf 734173610880778264) (lf 17044108140551) (lf 17044108140551)) (node (lf 135802102669491) (lf 7084306412609045069848) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843409) (lf 1130538755527983112) (lf 1843409) (lf 1843409)) (node (lf 139104664461493) (lf 101166076067876) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12617678988) (lf 963862690173468712) (lf 12617678988) (lf 12617678988)) (node (lf 1564851) (lf 7527055295275178770462) (lf 1564851) (lf 1564851)) (node (lf 14564384969) (lf 16846274670) (lf 14564384969) (lf 14564384969)) (node (lf 3326211) (lf 135256305746036) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 4765048839) (lf 4765048839)) (node (lf 101716168319113) (lf 918844288233209928) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512007) (lf 8264961094718503436332) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 7305586267904576503816) (lf 6778560549) (lf 6778560549))) (node (node (lf 25840603750407) (lf 3187075) (lf 25840603750407) (lf 25840603750407)) (node (lf 3557187603) (lf 810743593928343568) (lf 3557187603) (lf 3557187603)) (node (lf 59928820162635) (lf 9298023804341949300790) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127590605) (lf 127552879132686) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615985488019) (lf 900827138058944536) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813353) (lf 7379481339386699038744) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443449541) (lf 16845488142) (lf 16443449541) (lf 16443449541)) (node (lf 135805928259766) (lf 129753513033766) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 417827) (lf 963864884028997667) (lf 417827) (lf 417827)) (node (lf 1548469) (lf 9297978755151535980574) (lf 1548469) (lf 1548469)) (node (lf 1827019) (lf 1130511269750145062) (lf 1827019) (lf 1827019)) (node (lf 3457297) (lf 9076626836764408348708) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1153029269094957112) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1008913530592428078) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 7379481348182792060968) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 1130517868833275972) (lf 14967038111) (lf 14967038111))) (node (node (lf 40134926082057) (lf 3244369) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 1008923977362178134) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 7896017207143898185774) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 7674728314962298044424) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 86865915133968) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 1135007169977434128) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027415695) (lf 9298167925027583557696) (lf 14027415695) (lf 14027415695)) (node (lf 1958097) (lf 127553281785876) (lf 1958097) (lf 1958097))) (node (node (lf 48932092846089) (lf 819744752982736926) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288719541) (lf 9298023787849274884120) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748167) (lf 1130534358286712852) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 114362497499206) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483101701) (lf 3506477) (lf 1153055658179723332) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 1135006070465912884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 8265006128515753967656) (lf 565315) (lf 565315)) (node (lf 140752589668560) (lf 140754334302278) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 7379454317793297612932) (lf 3514795) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433647) (lf 918817891967762448) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 9298059828740921819182) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 6051198665889813790732) (lf 15638257865) (lf 15638257865))) (node (node (lf 12147925139) (lf 112163272884240) (lf 12147925139) (lf 12147925139)) (node (lf 65424767508519) (lf 6346391613663047041048) (lf 65424767508519) (lf 65424767508519)) (node (lf 44535388905489) (lf 16845438984) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880275) (lf 135249997512726) (lf 16577880275) (lf 16577880275))) (node (node (lf 972878684850667668) (lf 1134996726899245086) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499755) (lf 8264898036627138740254) (lf 499755) (lf 499755)) (node (lf 1777753) (lf 16845684774) (lf 1777753) (lf 1777753)) (node (lf 1720439936224313406) (lf 134154915053656) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786378440712) (lf 918841539252813888) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13490495621) (lf 9297942734051098345516) (lf 13490495621) (lf 13490495621)) (node (lf 1990819) (lf 1130537662727225452) (lf 1990819) (lf 1990819))) (node (node (lf 42334217674757) (lf 3162479) (lf 42334217674757) (lf 42334217674757)) (node (lf 12953444525) (lf 900812289282998288) (lf 12953444525) (lf 12953444525)) (node (lf 8560262142083443769480) (lf 8265042163909842763828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788191944845590604) (lf 7305649320498383061004) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 47832447049751) (lf 774708756306296856) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 8264898033328603856920) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101206729) (lf 16845471756) (lf 15101206729) (lf 15101206729)) (node (lf 2023543) (lf 118758262374436) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399830) (lf 1008898681950724136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126004373065187498) (lf 6715425577628246376478) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 119311441666201) (lf 2097179) (lf 119311441666201) (lf 119311441666201)) (node (lf 3482023) (lf 7231871364596804927524) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 13355786375) (lf 13355786375)) (node (lf 15637881001) (lf 1008916274136809539) (lf 15637881001) (lf 15637881001)) (node (lf 14430036103) (lf 8265006130714777223212) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 101164197019656) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745222795) (lf 3416479) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 918829986595848208) (lf 12148170899) (lf 12148170899)) (node (lf 59928551661581) (lf 9298059833138968330294) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 135249460641806) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532423) (lf 963853888912646168) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558553) (lf 9297942723055982067736) (lf 35737953558553) (lf 35737953558553)) (node (lf 134154915823812) (lf 1130512367651176462) (lf 134154915823812) (lf 134154915823812)) (node (lf 1112522164304265398) (lf 107764488110136) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1466531) (lf 1008900880973979692) (lf 1466531) (lf 1466531)) (node (lf 2072765) (lf 8265006123018195828766) (lf 2072765) (lf 2072765)) (node (lf 2056395) (lf 1130533259983028262) (lf 2056395) (lf 2056395)) (node (lf 3277077) (lf 9076680879959936892964) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1153049060304551992) (lf 1138823)) (node (lf 56628003282983) (lf 864790088998453300) (lf 56628003282983) (lf 56628003282983)) (node (lf 1441187619047702584) (lf 7084360464600666636328) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 1130533261996294212) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760605869320014209030) (lf 3490135) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11068532865973856059404) (lf 1135024766928781398) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259970569) (lf 7379517380278345973806) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 7674737322161552801800) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161191059) (lf 107213926793232) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 1008911876090232848) (lf 101716973625493) (lf 101716973625493)) (node (lf 13624729743) (lf 8265105225299742343240) (lf 13624729743) (lf 13624729743)) (node (lf 2105581) (lf 7231862348601457147924) (lf 2105581) (lf 2105581))) (node (node (lf 10330573028832560988168) (lf 878307491057238046) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288719513) (lf 9298059816646293913624) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804250415255) (lf 16845553686) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436585662906428) (lf 135253218738246) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 4630618117) (lf 3457327) (lf 8560262142076933308496) (lf 4630618117)) (node (lf 31338833174565) (lf 918834390481076278) (lf 31338833174565) (lf 31338833174565)) (node (lf 1614019) (lf 7896125290236420390952) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1130538760359821392) (lf 1892581) (lf 1892581))) (node (node (lf 5033287691) (lf 3228003) (lf 5033287691) (lf 5033287691)) (node (lf 11142112669538808283150) (lf 774706000279355408) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147913) (lf 8265105211006091182126) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 107761535320076) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268876933) (lf 117660831105040) (lf 10268876933) (lf 10268876933)) (node (lf 65425170161703) (lf 7379409281792660979736) (lf 65425170161703) (lf 65425170161703)) (node (lf 1513254010118275088) (lf 1130511267736879112) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 68727329415221) (lf 7231862349700968775702) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 253979) (lf 783718705078321192) (lf 253979) (lf 253979)) (node (lf 516123) (lf 7084324430306089467934) (lf 516123) (lf 516123)) (node (lf 5973401673) (lf 13288128539) (lf 5973401673) (lf 5973401673)) (node (lf 17248821441) (lf 134155988795496) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1543577607) (lf 3350935) (lf 1543577607) (lf 1543577607)) (node (lf 92919941079177) (lf 963877535526600768) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412634141899923931268) (lf 7527082324569524437036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 140754334679156) (lf 7852597349) (lf 7852597349))) (node (node (lf 13758472325) (lf 3342703) (lf 13758472325) (lf 13758472325)) (node (lf 1581231) (lf 810742494416699408) (lf 1581231) (lf 1581231)) (node (lf 12175328511995280900106) (lf 9298077846437966217268) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906726093) (lf 82472901722126) (lf 15906726093) (lf 15906726093))) (node (node (lf 100615582834835) (lf 810731500307120152) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 6715389545532692463640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 1130512367516958732) (lf 16309215443) (lf 16309215443)) (node (lf 974903) (lf 134151425392676) (lf 974903) (lf 974903))) (node (node (lf 122056462221454) (lf 810742501865848876) (lf 122056462221454) (lf 122056462221454)) (node (lf 8389140541) (lf 7896017198347805163550) (lf 8389140541) (lf 8389140541)) (node (lf 1008925627905540248) (lf 1130512369127571492) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211529) (lf 9076545771971115532324) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 963882476215304227) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 8265042159511796252716) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 118756383326216) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745353871) (lf 3539325) (lf 11745353871) (lf 11745353871)) (node (lf 1482805) (lf 819754091852234768) (lf 1482805) (lf 1482805)) (node (lf 100344827939107644646129676) (lf 8265105215404137693238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958123) (lf 7231862345302922264590) (lf 1958123) (lf 1958123))) (node (node (lf 7896026205551489900690) (lf 1008889885857701912) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655833) (lf 7527082313574408159256) (lf 3825655833) (lf 3825655833)) (node (lf 134154915709076) (lf 140754333843470) (lf 134154915709076) (lf 134154915709076)) (node (lf 7986815065) (lf 127555697705016) (lf 7986815065) (lf 7986815065))) (node (node (lf 29140078338053) (lf 1135014320024813612) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362592287) (lf 8265042151815214858270) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 140754334040102) (lf 8389369933) (lf 8389369933)) (node (lf 3375385) (lf 9076689887159191650340) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 9002983975657512042532) (lf 90117)) (node (lf 88255274378863047984037892) (lf 918829986595848227) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 8265105202209998159902) (lf 4228243487) (lf 4228243487)) (node (lf 778327) (lf 1130531062167699512) (lf 778327) (lf 778327))) (node (node (lf 13745036271623) (lf 3490121) (lf 13745036271623) (lf 13745036271623)) (node (lf 15772000427) (lf 1008918477656555596) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852103) (lf 8265105209906579554348) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274535) (lf 135249057988616) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361882121) (lf 3473791) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864357) (lf 1008905279020367888) (lf 64325255864357) (lf 64325255864357)) (node (lf 1062963875027697860) (lf 8265042170506912530496) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040911023) (lf 9076536752677232869390) (lf 16040911023) (lf 16040911023))) (node (node (lf 13745439023113) (lf 756694358199435294) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639465) (lf 7896026202248525037592) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003799) (lf 1130504671472320532) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852466233) (lf 17181376568) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1335435) (lf 3408169) (lf 7969885260326791331908) (lf 1335435)) (node (lf 100617059377319) (lf 918833285130903604) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575609) (lf 7379517376979811090472) (lf 12953575609) (lf 12953575609)) (node (lf 123710025179345) (lf 1130517868967493702) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 92919001325701) (lf 3539291) (lf 92919001325701) (lf 92919001325701)) (node (lf 12684992677) (lf 756688302966505488) (lf 12684992677) (lf 12684992677)) (node (lf 99135164195684672269221896) (lf 7527136368864564609070) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 8560226073697495678984) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182836929063844724740) (lf 100066497314832) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 6936804533563976614036) (lf 1135017065582231568) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999913480043151502) (lf 9298167931624653324364) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2105553) (lf 1153022669609173012) (lf 2105553) (lf 2105553))) (node (node (lf 119309428007063) (lf 918821190502998046) (lf 119309428007063) (lf 119309428007063)) (node (lf 864792845495992488) (lf 9298122867041077215256) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804116066455) (lf 1130517865746268182) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606910140) (lf 130855843250256) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 1135007172595253302) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940561512800755778) (lf 6641611587432091074604) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925351) (lf 140754334449752) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 11745419407) (lf 900806791724777488) (lf 11745419407) (lf 11745419407)) (node (lf 128106595131529) (lf 8264961099116549947444) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 129751768203276) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 138549404860432) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 6346436649659320827928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1712333) (lf 1130533257969762312) (lf 1712333) (lf 1712333)) (node (lf 139104664576181) (lf 7305658333195195957270) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1212556) (lf 900827139132686376) (lf 1212556) (lf 1212556)) (node (lf 1548467) (lf 9297933719155262193694) (lf 1548467) (lf 1548467)) (node (lf 6510288921) (lf 16846094424) (lf 6510288921) (lf 6510288921)) (node (lf 3219847) (lf 17181802604) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 4764852231) (lf 4764852231)) (node (lf 12416524453) (lf 1135012667535679552) (lf 12416524453) (lf 12416524453)) (node (lf 12027736550504384708614) (lf 7379517379178834346028) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693605) (lf 1153002877594271752) (lf 7315693605) (lf 7315693605))) (node (node (lf 17043571204103) (lf 3424633) (lf 17043571204103) (lf 17043571204103)) (node (lf 105564794618024) (lf 963864884028997648) (lf 105564794618024) (lf 105564794618024)) (node (lf 1663115) (lf 7527136373262611120182) (lf 1663115) (lf 1663115)) (node (lf 16980484301) (lf 108861181181966) (lf 16980484301) (lf 16980484301))) (node (node (lf 100615582834823) (lf 864774695835664408) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 9297933715856727310360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443400389) (lf 1130538755796418572) (lf 16443400389) (lf 16443400389)) (node (lf 135805995245751) (lf 114360350015526) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 303139) (lf 864785690951942188) (lf 303139) (lf 303139)) (node (lf 1581245) (lf 7527091324072197799966) (lf 1581245) (lf 1581245)) (node (lf 778267) (lf 1130538757407031332) (lf 778267) (lf 778267)) (node (lf 3244303) (lf 8707691955289546227748) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3522847) (lf 9076843009546522525732) (lf 548883)) (node (lf 8412526040113757855906) (lf 963865988708352046) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575583) (lf 7379472340983537303592) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 1130538758749208632) (lf 1843423) (lf 1843423))) (node (node (lf 22541666230281) (lf 3457357) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633859947400709554314) (lf 1135019264605519939) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 7084360467899201519662) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 9002839845076273135624) (lf 7986798663) (lf 7986798663))) (node (node (lf 1225023080250851336) (lf 89620398407696) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93091568025198314593337364) (lf 918834384642424848) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1062963875027648652) (lf 9298077853035035983936) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17248936169) (lf 91269397528596) (lf 17248936169) (lf 17248936169))) (node (node (lf 48929945346057) (lf 783715955963707422) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543129) (lf 7527136356769936703512) (lf 4362543129) (lf 4362543129)) (node (lf 103367511432038939215151126) (lf 1130522263658627092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693417238545760312) (lf 127556503011396) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 8560226106682844512324) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 1008905279020490804) (lf 127005875364007) (lf 127005875364007)) (node (lf 17248559293) (lf 7379562412976084877352) (lf 17248559293) (lf 17248559293)) (node (lf 1153045214564909264) (lf 1130534361642156102) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 756688309476966532) (lf 3440993) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15906218125) (lf 819738698689216528) (lf 15906218125) (lf 15906218125)) (node (lf 128106595147973) (lf 7527172397661583638574) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258185) (lf 1153056753664835592) (lf 7047258185) (lf 7047258185))) (node (node (lf 10268876947) (lf 109964249595920) (lf 10268876947) (lf 10268876947)) (node (lf 1499191) (lf 1008923970718318608) (lf 1499191) (lf 1499191)) (node (lf 1071978770662473870) (lf 1130481580922486792) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986896947) (lf 114359276273686) (lf 7986896947) (lf 7986896947))) (node (node (lf 119309428007049) (lf 1008895937332641822) (lf 119309428007049) (lf 119309428007049)) (node (lf 864792845361676440) (lf 7084306415907579953182) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9076770979996205891734) (lf 1130538756467507222) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640652350) (lf 127557845188696) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 918839882200645667) (lf 57728185999369) (lf 57728185999369)) (node (lf 11953940561512599404548) (lf 7527055302971760164908) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925315) (lf 1130538761970434152) (lf 1925315) (lf 1925315))) (node (node (lf 24740152582155) (lf 3178861) (lf 24740152582155) (lf 24740152582155)) (node (lf 131403384938639) (lf 1134993975837704208) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443769540) (lf 8265006135112823734324) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68726792429613) (lf 6125057699778824273932) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 30238650343447) (lf 711652308504789016) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 7379454317788934766616) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556937) (lf 140754333794312) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980549813) (lf 107763145932836) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 963862685005930536) (lf 1302559) (lf 1302559)) (node (lf 2056383) (lf 7895990176750040891422) (lf 2056383) (lf 2056383)) (node (lf 14564384921) (lf 16846323828) (lf 14564384921) (lf 14564384921)) (node (lf 3350935) (lf 17181868148) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160357) (lf 963880282359513160) (lf 128105521160357) (lf 128105521160357)) (node (lf 127008023060679) (lf 7379562415175108132908) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 1153003977105915912) (lf 16443580645) (lf 16443580645))) (node (node (lf 9961376916589078724614) (lf 3219847) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7717953587) (lf 819750793317302288) (lf 7717953587) (lf 7717953587)) (node (lf 59928820162629) (lf 7527172402059630149686) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 129751902421006) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118208171532435) (lf 918823944382414872) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813337) (lf 7527055291976643887128) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564237461) (lf 1130494775464869902) (lf 14564237461) (lf 14564237461)) (node (lf 135805928128694) (lf 134151559610406) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1351843) (lf 963864889196724268) (lf 1351843) (lf 1351843)) (node (lf 16980091061) (lf 7379562407478526738462) (lf 16980091061) (lf 16980091061)) (node (lf 2056415) (lf 1130512369261789222) (lf 2056415) (lf 2056415)) (node (lf 3490065) (lf 1153022670682914852) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 1153030368606601272) (lf 1204357)) (node (lf 1368103) (lf 1135002774548742190) (lf 1368103) (lf 1368103)) (node (lf 864796144030826654) (lf 7895990182247599030312) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826975) (lf 972885277557686299) (lf 1826975) (lf 1826975))) (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068316684945203691532) (lf 1135024762163740707) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535120437257) (lf 8264952088618760306734) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 7969876220142187741192) (lf 16577798375) (lf 16577798375))) (node (node (lf 3422740499) (lf 107212987154448) (lf 3422740499) (lf 3422740499)) (node (lf 134702322573461) (lf 900825483422728208) (lf 134702322573461) (lf 134702322573461)) (node (lf 14966988999) (lf 7896125307828606435400) (lf 14966988999) (lf 14966988999)) (node (lf 15906709713) (lf 134150351650836) (lf 15906709713) (lf 15906709713))) (node (node (lf 10330428896601853558792) (lf 819741998096760862) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107974313) (lf 7527172385566955733016) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610110881991) (lf 1130537656821645332) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072701) (lf 118760544075846) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 7969930297422576746566) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 864791194952532022) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 581699) (lf 7527172394363048755240) (lf 581699) (lf 581699)) (node (lf 140752589619408) (lf 1130522267685158992) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 900812294652502150) (lf 3539297) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 61026049810471) (lf 963853888912556048) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455614601) (lf 7896125293534955274286) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257833) (lf 90169349013516) (lf 15638257833) (lf 15638257833))) (node (node (lf 10268876933) (lf 117653515821072) (lf 10268876933) (lf 10268876933)) (node (lf 65424767508503) (lf 6420178589958019465240) (lf 65424767508503) (lf 65424767508503)) (node (lf 53331750395921) (lf 1130493675550572552) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 17181098006) (lf 2007157) (lf 2007157))) (node (node (lf 7969822186296669536392) (lf 1134993975838007326) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499739) (lf 6420241643651337650206) (lf 499739) (lf 499739)) (node (lf 53332287348809) (lf 16845832248) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249050849) (lf 135254426697816) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221798021) (lf 3440955) (lf 13221798021) (lf 13221798021)) (node (lf 10920940896786378424328) (lf 963875879145439267) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15369609413) (lf 6715425585324827770924) (lf 15369609413) (lf 15369609413)) (node (lf 8929278100447367282850) (lf 140754334613612) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11610988683) (lf 3211631) (lf 11610988683) (lf 11610988683)) (node (lf 1433773) (lf 963862685005709328) (lf 1433773) (lf 1433773)) (node (lf 8560262142083443753096) (lf 9298059832039456702516) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13429788191944845590572) (lf 7969732107153134878732) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 84022336846697872777953286) (lf 783709901133471768) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669479) (lf 9297915701458217795608) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761491) (lf 1130494775330652172) (lf 1761491) (lf 1761491)) (node (lf 974963) (lf 127554355527716) (lf 974963) (lf 974963))) (node (node (lf 10551960982613777399822) (lf 1008913530189774888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548349) (lf 7084360459103108497438) (lf 1548349) (lf 1548349)) (node (lf 15101272265) (lf 2097403) (lf 15101272265) (lf 15101272265)) (node (lf 3514795) (lf 7305658340891777351716) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3162439) (lf 10134610055) (lf 10134610055)) (node (lf 15637749897) (lf 1135017068199903304) (lf 15637749897) (lf 15637749897)) (node (lf 15503777927) (lf 9298023798844391161900) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 107761266884616) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911367) (lf 3441021) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 963865983540641808) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114947140) (lf 7896125297933001785398) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960495) (lf 17181032462) (lf 7449960495) (lf 7449960495))) (node (node (lf 118209782210711) (lf 963859940656201752) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543159) (lf 6715425574329711493144) (lf 4362543159) (lf 4362543159)) (node (lf 118761350267028) (lf 1130531059349127182) (lf 118761350267028) (lf 118761350267028)) (node (lf 7986913385) (lf 108863999754296) (lf 7986913385) (lf 7986913385))) (node (node (lf 1351717) (lf 1008913530458210348) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 9298023791147809767454) (lf 1564735) (lf 1564735)) (node (lf 137453853360330) (lf 1130534359494672422) (lf 137453853360330) (lf 137453853360330)) (node (lf 3162391) (lf 7969885242734605287460) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1153052358839484472) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 878307492533633076) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702584) (lf 7379508369780556333096) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348696) (lf 1130534361507938372) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 79791760605869320014209028) (lf 3539287) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11068532865973856010252) (lf 1135030262339436640) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333810761) (lf 7527091332868290822190) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911047) (lf 7969885227341442498568) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 95668450738192) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 1135012667535654928) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040681615) (lf 9298122893429356281928) (lf 16040681615) (lf 16040681615)) (node (lf 1941713) (lf 7305649324896429572116) (lf 1941713) (lf 1941713))) (node (node (lf 10330573028832560971784) (lf 900809546275553310) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 101717107875993) (lf 7896125281440327368728) (lf 101717107875993) (lf 101717107875993)) (node (lf 135804116164807) (lf 1130494776001740822) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711436585126035516) (lf 17181491270) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 2483200005) (lf 3277107) (lf 8707836094666878156880) (lf 2483200005)) (node (lf 22542605918217) (lf 963870386754863158) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 8265060171711282511912) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 1130531064315183192) (lf 1925349) (lf 1925349))) (node (node (lf 80396297311661228071944203) (lf 3260771) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 11142328850567594852390) (lf 783713199668314128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311039013061) (lf 9298122879135705120814) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449960491) (lf 108861046964236) (lf 7449960491) (lf 7449960491))) (node (node (lf 12147957909) (lf 123151745048592) (lf 12147957909) (lf 12147957909)) (node (lf 65424633159703) (lf 7526983234382605828120) (lf 65424633159703) (lf 65424633159703)) (node (lf 1513262256791060496) (lf 1130512367248523272) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 8389566517) (lf 7305649325995941199894) (lf 8389566517) (lf 8389566517))) (node (node (lf 221203) (lf 810740302842593320) (lf 221203) (lf 221203)) (node (lf 417835) (lf 7379472335485979164702) (lf 417835) (lf 417835)) (node (lf 48934106505241) (lf 16845946950) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304157438144) (lf 135255500439656) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 12416524455) (lf 1008911880586788928) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 7896017206044386557996) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 140754334695542) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758734477) (lf 3482023) (lf 13758734477) (lf 13758734477)) (node (lf 12953428137) (lf 819749693805658128) (lf 12953428137) (lf 12953428137)) (node (lf 1679563) (lf 8265105214304626065460) (lf 1679563) (lf 1679563)) (node (lf 15906726061) (lf 90169483231246) (lf 15906726061) (lf 15906726061))) (node (node (lf 118207768879251) (lf 878300893584719896) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 7084324427007554584600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 1130522263121756172) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 135250937036836) (lf 7986667575) (lf 7986667575))) (node (node (lf 122058542669974) (lf 878300894926897196) (lf 122058542669974) (lf 122058542669974)) (node (lf 4094074925) (lf 8264952079822667284510) (lf 4094074925) (lf 4094074925)) (node (lf 778333) (lf 1130531060825522212) (lf 778333) (lf 778333)) (node (lf 3293449) (lf 7231952429390097743908) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 13355901063) (lf 13355901063)) (node (lf 3154485291) (lf 963882481382768716) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 9298059827641410191404) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 127552476479496) (lf 15369543845) (lf 15369543845))) (node (node (lf 783713206178758790) (lf 3359103) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638579237) (lf 864790088797028368) (lf 31339638579237) (lf 31339638579237)) (node (lf 112713566560397) (lf 9298122883533751631926) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 7305649321597894688782) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026202252887867526) (lf 1008913529116033048) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542185) (lf 8264952076524132401176) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 9932333076) (lf 1761367) (lf 1761367)) (node (lf 7986815033) (lf 129754720993336) (lf 7986815033) (lf 7986815033))) (node (node (lf 55528894341157) (lf 810743601377476654) (lf 55528894341157) (lf 55528894341157)) (node (lf 532543) (lf 9298059819944828796958) (lf 532543) (lf 532543)) (node (lf 1826911) (lf 1130511270958104632) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 1153030367264423972) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 9076770951952484466724) (lf 155653)) (node (lf 88255274414891845003001860) (lf 918829992434565166) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516143) (lf 9298122870339612098590) (lf 516143) (lf 516143)) (node (lf 6376054815) (lf 1130533261190987832) (lf 6376054815) (lf 6376054815))) (node (node (lf 22541129293831) (lf 3244363) (lf 22541129293831) (lf 22541129293831)) (node (lf 11745452171) (lf 1008918473160097859) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 9298122878036193493036) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986864231) (lf 17180983304) (lf 7986864231) (lf 7986864231))) (node (node (lf 1224988445433233416) (lf 3506559) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 1135006070465789968) (lf 64325255864341) (lf 64325255864341)) (node (lf 936861435992506508) (lf 9298059838636526469184) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040960233) (lf 1153022669206519822) (lf 16040960233) (lf 16040960233))) (node (node (lf 31337759301653) (lf 756691603313459230) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825639449) (lf 8264961083723387158552) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 1130511268542185492) (lf 65426780905495) (lf 65426780905495)) (node (lf 7047159865) (lf 108864805060676) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1597579) (lf 3424553) (lf 8560181070686570725444) (lf 1597579)) (node (lf 100616656707719) (lf 963869287243235380) (lf 100616656707719) (lf 100616656707719)) (node (lf 17248559295) (lf 7896026211044618059816) (lf 17248559295) (lf 17248559295)) (node (lf 141302345490649) (lf 1130522267014070342) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 110511187370117) (lf 3318163) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611185293) (lf 774702701744422928) (lf 11611185293) (lf 11611185293)) (node (lf 99135754527523827993837576) (lf 7896071250339426730030) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076870068535266164902) (lf 8560262102494514708488) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1243022085866012676) (lf 100060054863888) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9002857885867424759972) (lf 963882476215304208) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071971074081079438) (lf 9298167937122211463254) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1153052362330144976) (lf 90170020102166) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 101715094446217) (lf 918841536971112478) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 9298167903037351002136) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076798002144061571270) (lf 1130522263792844822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1139548161054703804) (lf 134154378182736) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 900825489529700416) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953832472922519257092) (lf 6715398563727063498796) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990887) (lf 1130533264412213352) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3228009) (lf 13624270987) (lf 13624270987)) (node (lf 16040452263) (lf 918821190502694928) (lf 16040452263) (lf 16040452263)) (node (lf 128107668971721) (lf 7379562419573154644020) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792478797) (lf 134149814779916) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 17044108140563) (lf 138546787147792) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107957927) (lf 6641584554839210524696) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206729) (lf 1130534357481406472) (lf 15101206729) (lf 15101206729)) (node (lf 16443662517) (lf 1153022669743390742) (lf 16443662517) (lf 16443662517))) (node (node (lf 1540244) (lf 918826693899681832) (lf 1540244) (lf 1540244)) (node (lf 1548459) (lf 6641611579735509680158) (lf 1548459) (lf 1548459)) (node (lf 5973286937) (lf 16846225512) (lf 5973286937) (lf 5973286937)) (node (lf 3260675) (lf 135255903092846) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617434119) (lf 3522881) (lf 2617434119) (lf 2617434119)) (node (lf 11342749833) (lf 1135014321366990912) (lf 11342749833) (lf 11342749833)) (node (lf 14430052551) (lf 7527091331768779194412) (lf 14430052551) (lf 14430052551)) (node (lf 7852564549) (lf 82472499068936) (lf 7852564549) (lf 7852564549))) (node (node (lf 25840603766799) (lf 3449251) (lf 25840603766799) (lf 25840603766799)) (node (lf 1466419) (lf 1008900880973791248) (lf 1466419) (lf 1466419)) (node (lf 15772246155) (lf 7896071254737473241142) (lf 15772246155) (lf 15772246155)) (node (lf 16980484269) (lf 114358739402766) (lf 16980484269) (lf 16980484269))) (node (node (lf 118207768879239) (lf 878307490654584856) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515577) (lf 6641611576436974796824) (lf 1515577) (lf 1515577)) (node (lf 14161584277) (lf 140754333827084) (lf 14161584277) (lf 14161584277)) (node (lf 135805189939383) (lf 118758396592166) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 319523) (lf 900814494413422636) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 7896026205547059920926) (lf 16980123837) (lf 16980123837)) (node (lf 12765570287955020955674) (lf 140754334023716) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3375377) (lf 8781478931584518651940) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 7674674288259443916838) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 963865983540813870) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292335) (lf 8264916056523206393896) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 140754334187576) (lf 15101321375) (lf 15101321375))) (node (node (lf 40133852274697) (lf 3178833) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 1008923970718318627) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 7379508373079091216430) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 1153022668803866632) (lf 7986798631) (lf 7986798631))) (node (node (lf 1225023080250834952) (lf 83567380201488) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93091568025198314593222676) (lf 963870381587218448) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027415751) (lf 8265105220901695832128) (lf 14027415751) (lf 14027415751)) (node (lf 1958121) (lf 101165002326036) (lf 1958121) (lf 1958121))) (node (node (lf 31337759285257) (lf 810737553727979550) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825541145) (lf 7896071238244798824472) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215052822) (lf 1130531059751780372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072827) (lf 135253084520516) (lf 2072827) (lf 2072827)))) (node (node (node (lf 872488965) (lf 3440941) (lf 8560262135479863541828) (lf 872488965)) (node (lf 6715398561535624495238) (lf 1008913530995081268) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17248559289) (lf 7527136365566029725736) (lf 17248559289) (lf 17248559289)) (node (lf 123709958062288) (lf 1130537660177088582) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 900803497552822404) (lf 3473761) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739076749) (lf 864774695634010128) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 7896107279136445759534) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047028777) (lf 78074720927756) (lf 7047028777) (lf 7047028777))) (node (node (lf 12147925139) (lf 112161125400592) (lf 12147925139) (lf 12147925139)) (node (lf 31339772796967) (lf 1135024762163740688) (lf 31339772796967) (lf 31339772796967)) (node (lf 1712209) (lf 1130484879457419272) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 118757322850326) (lf 16577896691) (lf 16577896691))) (node (node (lf 828746454143238280) (lf 1008893184392585246) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516157) (lf 7379454321087469649950) (lf 516157) (lf 516157)) (node (lf 9076798002144061472918) (lf 11006148635) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640521278) (lf 129756868477016) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 13221601413) (lf 3277113) (lf 13221601413) (lf 13221601413)) (node (lf 10920724715757726105608) (lf 918839888039215168) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13758963909) (lf 7895990184446622285868) (lf 13758963909) (lf 13758963909)) (node (lf 1925283) (lf 140754334580840) (lf 1925283) (lf 1925283))) (node (node (lf 24740152582149) (lf 3244397) (lf 24740152582149) (lf 24740152582149)) (node (lf 8781505959233624260750) (lf 810740295393411088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7969930299079227113608) (lf 9298023803242437673012) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 59930162339885) (lf 6789140486433576091660) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 47830836387863) (lf 878288798956634136) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091735) (lf 7527028270378879615000) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027432137) (lf 1130481581190922252) (lf 14027432137) (lf 14027432137)) (node (lf 16443547829) (lf 108862657576996) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551816850382935736334) (lf 963877533915988008) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1466539) (lf 8264925058224903012382) (lf 1466539) (lf 1466539)) (node (lf 123709622509769) (lf 16509747227) (lf 123709622509769) (lf 123709622509769)) (node (lf 3416479) (lf 17181884534) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 963880277192015939) (lf 128104447385737) (lf 128104447385737)) (node (lf 118210990497927) (lf 7527136367765052981292) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 90169080578056) (lf 15638241477) (lf 15638241477))) (node (node (lf 96217938911371) (lf 3375485) (lf 96217938911371) (lf 96217938911371)) (node (lf 92487031301390908245950482) (lf 864786790262095888) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535388872717) (lf 7896107283534492270646) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 130851414065166) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782145171) (lf 918817891968114712) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 7895990173451506008088) (lf 3825655861) (lf 3825655861)) (node (lf 16443449493) (lf 1130504671069667342) (lf 16443449493) (lf 16443449493)) (node (lf 1112522164304265398) (lf 135251071254566) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368227) (lf 963864884029186092) (lf 1368227) (lf 1368227)) (node (lf 1548461) (lf 7527136360068471586846) (lf 1548461) (lf 1548461)) (node (lf 1728715) (lf 1130522264866586662) (lf 1728715) (lf 1728715)) (node (lf 3522833) (lf 7305793448880598712356) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1153035866164822072) (lf 1335429)) (node (lf 30239724216359) (lf 819754099167117364) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 8264925063722461151272) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1130522266879852612) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605864921497911300) (lf 3408215) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532865973856059428) (lf 1135024764781297750) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333745221) (lf 9297969756748374245422) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 8560172030501967134728) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 92369915805712) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 918839882200645648) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040730823) (lf 8265060189303468556360) (lf 16040730823) (lf 16040730823)) (node (lf 1941737) (lf 135249863294996) (lf 1941737) (lf 1941737))) (node (node (lf 10330573011789929414664) (lf 864780749256523806) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107974297) (lf 7896107267041817853976) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415303) (lf 1130538756333289492) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585663037532) (lf 127556637229126) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1409392645) (lf 3408175) (lf 8560262136579375169606) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 864791188510081078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 8265042157312772997160) (lf 614467) (lf 614467)) (node (lf 843877) (lf 1130531063778312272) (lf 843877) (lf 843877))) (node (node (lf 900812294652502148) (lf 3162467) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61026049810447) (lf 1008889885857349648) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668906183) (lf 8265060175009817395246) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638012073) (lf 91268860657676) (lf 15638012073) (lf 15638012073))) (node (node (lf 12147957909) (lf 117658683621392) (lf 12147957909) (lf 12147957909)) (node (lf 65424633258023) (lf 6641539518842936737816) (lf 65424633258023) (lf 65424633258023)) (node (lf 53331750363153) (lf 1130494775062216712) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566579) (lf 6125057705276382412822) (lf 8389566579) (lf 8389566579))) (node (node (lf 972878684850667656) (lf 1135014319085289502) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516147) (lf 6641602572536254922782) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 13153894427) (lf 6510288983) (lf 6510288983)) (node (lf 17249050817) (lf 17181638744) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1105927) (lf 3506491) (lf 1105927) (lf 1105927)) (node (lf 11342766245) (lf 963875884313002048) (lf 11342766245) (lf 11342766245)) (node (lf 13758931077) (lf 7084360466799689891884) (lf 13758931077) (lf 13758931077)) (node (lf 1876069) (lf 1130537662861443182) (lf 1876069) (lf 1876069))) (node (node (lf 13758472331) (lf 3244399) (lf 13758472331) (lf 13758472331)) (node (lf 12953444521) (lf 1008898681950502928) (lf 12953444521) (lf 12953444521)) (node (lf 1663051) (lf 7896125296833490157620) (lf 1663051) (lf 1663051)) (node (lf 13429720636300764741676) (lf 8560027917512914272268) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84023517546404981246148614) (lf 783715955561054232) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 6420241640352802766872) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990867) (lf 1130504670935449612) (lf 1990867) (lf 1990867)) (node (lf 974951) (lf 129753378816036) (lf 974951) (lf 974951))) (node (node (lf 105014031999119) (lf 1134999476013858856) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575925) (lf 7379508364282998194206) (lf 4362575925) (lf 4362575925)) (node (lf 15101272217) (lf 1130494776941264932) (lf 15101272217) (lf 15101272217)) (node (lf 3547567) (lf 7969741127546529169444) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 1135017065582231619) (lf 128105521160329) (lf 128105521160329)) (node (lf 127008023044231) (lf 7527172396562072010796) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 108860778528776) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480967) (lf 3473789) (lf 10671480967) (lf 10671480967)) (node (lf 16308953267) (lf 1008901980485435408) (lf 16308953267) (lf 16308953267)) (node (lf 100344237589254090412032012) (lf 8265060179407863906358) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927727) (lf 6125057700878335901710) (lf 7449927727) (lf 7449927727))) (node (node (lf 118209782145159) (lf 963853888912908312) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772715033) (lf 7084360455804573614104) (lf 31339772715033) (lf 31339772715033)) (node (lf 134154915823764) (lf 1130533258372415502) (lf 134154915823764) (lf 134154915823764)) (node (lf 7986913369) (lf 114361557975096) (lf 7986913369) (lf 7986913369))) (node (node (lf 29140078370853) (lf 1135001675037114412) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592311) (lf 7527172388865490616350) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 1130537658029604902) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 8560181053094384680996) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 1153055657374416952) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 900818886352863267) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223028284) (lf 7896017203845363302440) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348688) (lf 1130537660042870852) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92919001325703) (lf 3359067) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611234469) (lf 1135030259721961539) (lf 11611234469) (lf 11611234469)) (node (lf 48933703852041) (lf 7896026214343152943150) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 8560181037701221892104) (lf 16040911015) (lf 16040911015))) (node (node (lf 945853788350218387) (lf 107214061027344) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702591025301) (lf 918844280247222288) (lf 134702591025301) (lf 134702591025301)) (node (lf 14966907023) (lf 9298167929425630068808) (lf 14966907023) (lf 14966907023)) (node (lf 17248886993) (lf 7969732111551181389844) (lf 17248886993) (lf 17248886993))) (node (node (lf 84122774184073) (lf 900806791725080606) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 8265060162915189489688) (lf 106115288703129) (lf 106115288703129)) (node (lf 118211661586583) (lf 1130504671606538262) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088509751603462204) (lf 118761215164496) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 4630683653) (lf 3309875) (lf 1153055659521900632) (lf 4630683653)) (node (lf 57727112241189) (lf 963870381587324982) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 8265105207707556298792) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1130533263338471512) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 810734797835190288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035269) (lf 9298167915131978907694) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 114358605185036) (lf 15906726091) (lf 15906726091))) (node (node (lf 12147925125) (lf 123156241842192) (lf 12147925125) (lf 12147925125)) (node (lf 93696104730989123407855654) (lf 7895918115857467949080) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1513262256791027728) (lf 1130517864806744072) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7852564533) (lf 7969732112650693017622) (lf 7852564533) (lf 7852564533))) (node (node (lf 221195) (lf 819747502097350696) (lf 221195) (lf 221195)) (node (lf 417819) (lf 7527046288075924013086) (lf 417819) (lf 417819)) (node (lf 5973401625) (lf 13959299099) (lf 5973401625) (lf 5973401625)) (node (lf 3162371) (lf 17181769832) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3408193) (lf 4764803079) (lf 4764803079)) (node (lf 11342766217) (lf 1008911876090257472) (lf 11342766217) (lf 11342766217)) (node (lf 12027736550504451858498) (lf 8264952087519248678956) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047258149) (lf 76974940848136) (lf 7047258149) (lf 7047258149))) (node (node (lf 918828891447050372) (lf 3252619) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1417385) (lf 864785690750451728) (lf 1417385) (lf 1417385)) (node (lf 15772262603) (lf 9298122882434240004148) (lf 15772262603) (lf 15772262603)) (node (lf 16980484325) (lf 91268994875406) (lf 16980484325) (lf 16980484325))) (node (node (lf 87421443301511) (lf 819744752580083736) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925142) (lf 7527046284777389129752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564352197) (lf 1130531059214909452) (lf 14564352197) (lf 14564352197)) (node (lf 7986896983) (lf 17181212708) (lf 7986896983) (lf 7986896983))) (node (node (lf 122058542669966) (lf 819749701120606252) (lf 122058542669966) (lf 122058542669966)) (node (lf 8389107765) (lf 9297969747952281223198) (lf 8389107765) (lf 8389107765)) (node (lf 761939) (lf 1130533259848810532) (lf 761939) (lf 761939)) (node (lf 3326217) (lf 7305739405685070168100) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 13356032135) (lf 13356032135)) (node (lf 7181017131) (lf 963882476215304259) (lf 7181017131) (lf 7181017131)) (node (lf 48933166964805) (lf 7896125292435443646508) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 129751499767816) (lf 1892455) (lf 1892455))) (node (node (lf 9346855575561) (lf 3383707) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 900818886352863248) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306155323589) (lf 9298167919530025418806) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958119) (lf 7969732108252646506510) (lf 1958119) (lf 1958119))) (node (node (lf 7896026205551489900678) (lf 1134996726496591896) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953542169) (lf 9297969744653746339864) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426915254343) (lf 16845537300) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986683961) (lf 130854232637496) (lf 7986683961) (lf 7986683961))) (node (node (lf 55528357404677) (lf 819750800632234030) (lf 55528357404677) (lf 55528357404677)) (node (lf 4228309039) (lf 7896125284738862252062) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 1130512370469748792) (lf 6510338135) (lf 6510338135)) (node (lf 3424537) (lf 8560262117887677497380) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 548869) (lf 3473695) (lf 1153040262869221412) (lf 548869)) (node (lf 99517413531813) (lf 918841538044854318) (lf 99517413531813) (lf 99517413531813)) (node (lf 516127) (lf 9298167906335885885470) (lf 516127) (lf 516127)) (node (lf 778271) (lf 1130537659237564472) (lf 778271) (lf 778271))) (node (node (lf 40133315338247) (lf 3375437) (lf 40133315338247) (lf 40133315338247)) (node (lf 15772016811) (lf 1008918479804039244) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 9298167914032467279916) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 6789140484234552836104) (lf 7449927751) (lf 7449927751))) (node (node (lf 10035389073414974177288) (lf 3539327) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987297813) (lf 864791188308672528) (lf 64324987297813) (lf 64324987297813)) (node (lf 1062963875027697804) (lf 7896125303430559924288) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17248936173) (lf 1153003977911222292) (lf 17248936173) (lf 17248936173))) (node (node (lf 48929945346069) (lf 774708756708950046) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953443865) (lf 9297978751853001097240) (lf 35737953443865) (lf 35737953443865)) (node (lf 103367511432038939215151174) (lf 1130512368053829652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693418338862694456) (lf 114362363281476) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1335443) (lf 3457321) (lf 1153030369411907652) (lf 1335443)) (node (lf 127004935774343) (lf 963869282075697204) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953559225) (lf 8264961092519480180776) (lf 12953559225) (lf 12953559225)) (node (lf 141302345490641) (lf 1130531063107223622) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 110512261111941) (lf 3375457) (lf 110512261111941) (lf 110512261111941)) (node (lf 15906218149) (lf 783709901133381648) (lf 15906218149) (lf 15906218149)) (node (lf 114912455614661) (lf 8265006131814288850990) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 1153040260990173192) (lf 1908841) (lf 1908841))) (node (node (lf 10268876947) (lf 105564055535632) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424759956) (lf 1008918473160097808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1071978771065159822) (lf 137997836312584) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986913395) (lf 101165136543766) (lf 7986913395) (lf 7986913395))) (node (node (lf 119307280490633) (lf 963859941058854942) (lf 119307280490633) (lf 119307280490633)) (node (lf 833265998702641304) (lf 6641584558137745408030) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8191327264458147414166) (lf 1130531059885998102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986864191) (lf 135253889826896) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 900825483422752832) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 7084333445201925619756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1130534363923857512) (lf 1892547) (lf 1892547))) (node (node (lf 909820592747806859) (lf 3309929) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 131403384971431) (lf 963857187447488528) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311039013001) (lf 7527136372163099492404) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792478765) (lf 135249326424076) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 47830433718291) (lf 138551552344080) (lf 47830433718291) (lf 47830433718291)) (node (lf 101717107957911) (lf 6715371531134182948888) (lf 101717107957911) (lf 101717107957911)) (node (lf 1712329) (lf 1130537656016338952) (lf 1712329) (lf 1712329)) (node (lf 16980549861) (lf 91270471270436) (lf 16980549861) (lf 16980549861))) (node (node (lf 1540236) (lf 918841537642201128) (lf 1540236) (lf 1540236)) (node (lf 2056381) (lf 7084333437505344225310) (lf 2056381) (lf 2056381)) (node (lf 15101272279) (lf 16846258284) (lf 15101272279) (lf 15101272279)) (node (lf 3293443) (lf 17181818990) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3547567) (lf 4764917767) (lf 4764917767)) (node (lf 15637749925) (lf 918844280247222339) (lf 15637749925) (lf 15637749925)) (node (lf 15503794375) (lf 7896026213243641315372) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 6124994647185017716744) (lf 7852564517) (lf 7852564517))) (node (node (lf 25840603750411) (lf 3506553) (lf 25840603750411) (lf 25840603750411)) (node (lf 3691421747) (lf 1135001672419213328) (lf 3691421747) (lf 3691421747)) (node (lf 1679437) (lf 8265006136212335362102) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 118756785979406) (lf 15906480301) (lf 15906480301))) (node (node (lf 118209782161559) (lf 900803493190197272) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558581) (lf 7084333434206809341976) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443400341) (lf 1130484879860072462) (lf 16443400341) (lf 16443400341)) (node (lf 135805928259798) (lf 127554489745446) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 352291) (lf 900827139401121836) (lf 352291) (lf 352291)) (node (lf 12685058221) (lf 8264961087021922041886) (lf 12685058221) (lf 12685058221)) (node (lf 1827027) (lf 1130504672680280102) (lf 1827027) (lf 1827027)) (node (lf 3440913) (lf 9002839860469435924516) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1153022670817132582) (lf 1106053)) (node (lf 8412526037914533249156) (lf 1008901984982138926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292319) (lf 6715398561528040243240) (lf 12819292319) (lf 12819292319)) (node (lf 1827031) (lf 1130512371275055172) (lf 1827031) (lf 1827031))) (node (node (lf 40134926016521) (lf 3211601) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403964965) (lf 1008923970718318659) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852101) (lf 7527082325669036064814) (lf 48933703852101) (lf 48933703852101)) (node (lf 6912794663) (lf 7305793433487435923464) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 89620801110032) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 1008906378532012048) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040730827) (lf 9298122889031309770816) (lf 16040730827) (lf 16040730827)) (node (lf 2105583) (lf 107762072190996) (lf 2105583) (lf 2105583))) (node (node (lf 48929945329673) (lf 810734798842003486) (lf 48929945329673) (lf 48929945329673)) (node (lf 94298575369917379513745432) (lf 8265006119719660945432) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 103367511432038389123694614) (lf 1130533258775068692) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056435) (lf 17181474884) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 1153040265016705092) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 1135006073083625524) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1153027620231151800) (lf 7896071247040891846696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589668568) (lf 1130538759688732742) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 900812293645844612) (lf 3490145) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8707709974640019669132) (lf 900803493189845008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013063) (lf 8265042160611307880494) (lf 119311039013063) (lf 119311039013063)) (node (lf 13282128667113555558440) (lf 81373255860236) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220755) (lf 112155286855696) (lf 1220755) (lf 1220755)) (node (lf 31339772698647) (lf 1135030259721961488) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750395977) (lf 1130485978969063432) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 127553416003606) (lf 16443662515) (lf 16443662515))) (node (node (lf 972861642219094152) (lf 1008913529518686238) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499763) (lf 7895963155152276619294) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 16845668388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014103650366) (lf 130856380121176) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 10920940896786378440740) (lf 918839882200670272) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 112713432342661) (lf 8264925065921484406828) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 1130534364192292972) (lf 1990851) (lf 1990851))) (node (node (lf 42334217707533) (lf 3309933) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745468585) (lf 819747494782369808) (lf 11745468585) (lf 11745468585)) (node (lf 8560226109437932765320) (lf 7527172400960118521908) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 7231862344203410636812) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447000599) (lf 756694357796782104) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505339063) (lf 7895963151853741735960) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101206733) (lf 1130484879725854732) (lf 15101206733) (lf 15101206733)) (node (lf 1135041812513980596) (lf 114360215797796) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10551960965571011592206) (lf 1008898686447255592) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056371) (lf 9297942726354516951070) (lf 2056371) (lf 2056371)) (node (lf 123709622509721) (lf 16846340214) (lf 123709622509721) (lf 123709622509721)) (node (lf 3449251) (lf 6789149506826970382372) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 11208302727) (lf 11208302727)) (node (lf 12416524425) (lf 963880284506996808) (lf 12416524425) (lf 12416524425)) (node (lf 15503909063) (lf 7896071249239915102252) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 91268592222216) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671480971) (lf 3391869) (lf 10671480971) (lf 10671480971)) (node (lf 12282405043) (lf 900815587817930768) (lf 12282405043) (lf 12282405043)) (node (lf 59928820162573) (lf 8265042165009354391606) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 134149948997646) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615985488007) (lf 918841536568459288) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558569) (lf 8264925054926368129048) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443285653) (lf 1130511268139532302) (lf 16443285653) (lf 16443285653)) (node (lf 135805122822326) (lf 17181229094) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1400995) (lf 1008900885470511148) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 7896071241543333707806) (lf 16980091053) (lf 16980091053)) (node (lf 2056403) (lf 1130531060959739942) (lf 2056403) (lf 2056403)) (node (lf 3195157) (lf 7969876235535350530084) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 9076770962947600744504) (lf 1597573)) (node (lf 25841275035655) (lf 864790095440904244) (lf 25841275035655) (lf 25841275035655)) (node (lf 1441187619047702584) (lf 6715425583125804515368) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 1130531062973005892) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760605869319544422404) (lf 3424599) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532857727317475340) (lf 1135024762163740739) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933166948361) (lf 7084369475098456277038) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 1153029265873731592) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 94568939094032) (lf 12013707411) (lf 12013707411)) (node (lf 134702859493557) (lf 963875879145439248) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027382927) (lf 9298077857433082495048) (lf 14027382927) (lf 14027382927)) (node (lf 17248919761) (lf 17181081620) (lf 17248919761) (lf 17248919761))) (node (node (lf 10330573028832560988180) (lf 864777994370547742) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288719529) (lf 8265042148516679974936) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311441649815) (lf 10066550806) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585663037500) (lf 129755660517446) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 2483134469) (lf 3440943) (lf 1153040265150922822) (lf 2483134469)) (node (lf 1384489) (lf 900819991971561526) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 9298059825442386935848) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1130537660848177232) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3195235) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 1134990677302771728) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125705) (lf 9298077843139431333934) (lf 119310502125705) (lf 119310502125705)) (node (lf 1049465172316979368) (lf 101164465455116) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1253525) (lf 117653516083216) (lf 1253525) (lf 1253525)) (node (lf 65424633258007) (lf 7084261376612771282968) (lf 65424633258007) (lf 65424633258007)) (node (lf 1513262256791060552) (lf 1130504670667014152) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7852679221) (lf 6789140491931134230550) (lf 7852679221) (lf 7852679221))) (node (node (lf 972878684850651272) (lf 774711505823563816) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516139) (lf 6715389548831227346974) (lf 516139) (lf 516139)) (node (lf 53332287348761) (lf 16845930564) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224555201) (lf 129757942218856) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1006706695) (lf 3522875) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335525) (lf 963875879145463872) (lf 101716168335525) (lf 101716168335525)) (node (lf 15369543813) (lf 7379508371979579588652) (lf 15369543813) (lf 15369543813)) (node (lf 7315726437) (lf 1130538762775740532) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988677) (lf 3285391) (lf 11610988677) (lf 11610988677)) (node (lf 1433769) (lf 783720896249823248) (lf 1433769) (lf 1433769)) (node (lf 7181279307) (lf 8265060178308352278580) (lf 7181279307) (lf 7181279307)) (node (lf 16980484331) (lf 7969930265536739541004) (lf 16980484331) (lf 16980484331))) (node (node (lf 87421443301523) (lf 810737553325326360) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968320663) (lf 6641602569237720039448) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728659) (lf 1130511268005314572) (lf 1728659) (lf 1728659)) (node (lf 974935) (lf 130852890460196) (lf 974935) (lf 974935))) (node (node (lf 104464276177038) (lf 783720904101576748) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362575917) (lf 7527082316872943042590) (lf 4362575917) (lf 4362575917)) (node (lf 14564270233) (lf 1130504672546062372) (lf 14564270233) (lf 14564270233)) (node (lf 3178761) (lf 8560036937906308562980) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 13355835527) (lf 13355835527)) (node (lf 8560118005452542083208) (lf 1135017070347386952) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486466154191170060422) (lf 7896107278036934131756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 114358336749576) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222791) (lf 3506557) (lf 11745222791) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 1135002771930857488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939109294114947084) (lf 9298077847537477845046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648378493627318318) (lf 6789140487533087719438) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7895918115861830975622) (lf 963877532842246168) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655849) (lf 7379508360984463310872) (lf 3825655849) (lf 3825655849)) (node (lf 134154513055892) (lf 1130537656418992142) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986913337) (lf 118759604551736) (lf 7986913337) (lf 7986913337))) (node (node (lf 24741763391493) (lf 1135001672419401772) (lf 24741763391493) (lf 24741763391493)) (node (lf 4362592303) (lf 7896107270340352737310) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 1130538757541249062) (lf 8389402717) (lf 8389402717)) (node (lf 3277079) (lf 9002902910864219226148) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 1153056756886061112) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 900818892459933748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028280) (lf 8264952085320225423400) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457315920) (lf 1130538759554515012) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110511187370119) (lf 3391835) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234445) (lf 1135030264486920288) (lf 11611234445) (lf 11611234445)) (node (lf 57729796874249) (lf 8264961095818015064110) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 1153030365385375752) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 98966985670672) (lf 1220629) (lf 1220629)) (node (lf 134702859460773) (lf 963880277192015888) (lf 134702859460773) (lf 134702859460773)) (node (lf 16040648847) (lf 8265105227498765598796) (lf 16040648847) (lf 16040648847)) (node (lf 2105577) (lf 8560027921910960783380) (lf 2105577) (lf 2105577))) (node (node (lf 101715094462601) (lf 900827138461597726) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973658265) (lf 9298077831044803428376) (lf 101716973658265) (lf 101716973658265)) (node (lf 135804653068487) (lf 1130511268676403222) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664527037) (lf 127557308317776) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630814725) (lf 3326259) (lf 1153056759033544792) (lf 4630814725)) (node (lf 31338833174537) (lf 1008906383028650038) (lf 31338833174537) (lf 31338833174537)) (node (lf 1728707) (lf 9298122875837170237480) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1130537661385048152) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3342691) (lf 11476770955) (lf 11476770955)) (node (lf 11745452199) (lf 819741997224149008) (lf 11745452199) (lf 11745452199)) (node (lf 114912455598217) (lf 7084369478396991160372) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 118756651761676) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220741) (lf 123151745310736) (lf 1220741) (lf 1220741)) (node (lf 93696104730989123407855638) (lf 8264852997332330070040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027432137) (lf 1130522262853320712) (lf 14027432137) (lf 14027432137)) (node (lf 68727329300533) (lf 8560027923010472411158) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12684796045) (lf 864783498371137576) (lf 12684796045) (lf 12684796045)) (node (lf 11584834534455200006170) (lf 7895981169550786134046) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510288969) (lf 16846028880) (lf 6510288969) (lf 6510288969)) (node (lf 3187075) (lf 130857722298476) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3440961) (lf 1543626759) (lf 1543626759)) (node (lf 15637749927) (lf 1008913531800387648) (lf 15637749927) (lf 15637749927)) (node (lf 12027736542807803314182) (lf 9297969755648862617644) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852630117) (lf 78074452492296) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 1581229) (lf 900814488306286608) (lf 1581229) (lf 1581229)) (node (lf 13758980235) (lf 9298167918430513791028) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 101164599672846) (lf 15906676941) (lf 15906676941))) (node (node (lf 100615985504407) (lf 819738699561877528) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 7895981166252251250712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443449555) (lf 1130533258238197772) (lf 16443449555) (lf 16443449555)) (node (lf 7986896951) (lf 101166210285606) (lf 7986896951) (lf 7986896951))) (node (node (lf 999903581552427150) (lf 878301994438541356) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8389107757) (lf 7084369466302363254814) (lf 8389107757) (lf 8389107757)) (node (lf 761883) (lf 1130534359360454692) (lf 761883) (lf 761883)) (node (lf 3358987) (lf 7969822192339821985828) (lf 3358987) (lf 3358987)))) (node (node (node (lf 7305658333200028598407) (lf 3424585) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 963882483530252364) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 8265060173910305767468) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 130851011411976) (lf 7449944167) (lf 7449944167))) (node (node (lf 44531361898509) (lf 3408255) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412517) (lf 918833285130780688) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724033677) (lf 7527172407557188288576) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 8560027918612425900046) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026205551422750854) (lf 1134990677303123992) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 7084369463003828371480) (lf 4362543157) (lf 4362543157)) (node (lf 48934106488855) (lf 1130493676355878932) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852597337) (lf 134152767569976) (lf 7852597337) (lf 7852597337))) (node (node (lf 88253503491431971867082756) (lf 864786796906020910) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309023) (lf 8265060166213724373022) (lf 4228309023) (lf 4228309023)) (node (lf 794719) (lf 1130517868027969592) (lf 794719) (lf 794719)) (node (lf 3490073) (lf 8707836070477622345764) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p32332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x441a8bcc4330d1615f42305177835609bc05942a98aa616ba14fc2a9053e0f428bad0a110e945ce452881e8f7f1efc43451718556140406e516fa1ca23022d6c4310cca11222d5c5ab0bce16b28b6c5cb2199001602c8155000a025a8b2c33b22c945ae345858508c11f6e45287daa2d3068403680b086c31a7c038847686bf0d7c1e48360a1b3078c86c516583ca45928b3c17b002602b23f1c8dd0fc545963418065043d458e0f28111030a0cbc10f8155103a1fde46b87f6a2c306e42ff84070f5a413c0e8515f8c1e11942d2515d8c1218b284fc07d213d456e0b086110b51456609b8574a2af152430586308a97152c8a15155a2a633341ef8c54a2a70f641ea83d718bd05f602080ab003203720bcc17d003605e28a8d15122a63d4c1228f78a2a709241258f48a2a339ec73882471cd93c5e7e58f5d060e3c5a8a7ce611d020c1c736514d83d6012c104514b87f2180485e514987020da41bd8b7ea28f0e341c48b74a28b136c29151438ba618b28a0c5f9019e43243678299227f23d4417c8db105d44f62948521018a03ea89dc27b057944e633d8210a26f15942f951358e5a1d3a899c72d0cee1d3a898c3c1225f18340ee512d81de00aa895c34f06920f42894c67b02820842893c40d06b1449608a8176836b06d415e48c990b22322891c7bf1181080e0f180370522080a890c141064d447e05e80faa23b183c2f9511b817a03723b7c78d0f751dae3b586450edd43b617383bf21da23b2839d0730be5446609781c4a22f184c0ed4857920e0efc4338856a22b0cfc480884991ca2122889c56f0389429e20890a6a2231da43b383570b4d443e1aa85a6a21b1834316428183de0a04015510b8662087a439c7d70f7f1efc439845ea213007432951078d1e117e219845ea20b10cc0348460a2070bbc1e8510183da1a7432950ff90321f5a87ec2610d3a01bc11850fb91d61f6287cc819118143de43988e90fad43d624f84851a75364e70383011b2543ce329878f0e6217ca878c37907163382877c3bf10b643b647e884e91df0fdc20c47cd91de1f34454861aa1d723cc471c7870f9f1f3c47150e987b21e5a873c5f70f29111e218844688bb10cc22e50e591d221ca871c331184543860f182028abf157c2f950df8862196c2488446a1bb136c28250db8c1618b286cc3010cba00ec10250d78e961e8286ac533021141862079060a17b42f430d50d3889a1412868c1b907fe052c0e850c187ee4302867c7470e82194a3d4c7570f5143261ef86cf0f35430e30e90bd883a42c645788b110c53d8630281b9029a073c76cc58b04d3426440240b583d6011433c831b04d2083a059c0b5001e02ca3e1c06d01651f0600687c30f811ff630e84b18f5e097e47d88a6846b23943fe408580b2016c02e805700aa02147718f291ec20b0c0f690c91f2a08d43508f990ef63dcc12d8351045908d68648f9503da42c411a8f7306ae1dec7cc40878cba080a042c10300b2015c0428f2b0a2e3b62042c10300b6015c02a80851dca3d8c16186a3219242948588f9f06ae3dd43bd8fa6810b0214041808700b6015c02a90bd0d4612c4858825f0a2e432485fd0bf1dd1097e35190b109620b0c12f90bf9dce1e1476f50b183da433a258c43b2161097e0f686a305863ba4258825f217e430a867c25b06a208ca85fd0bf046543362a985a8a197165423b45638ac617ca864c1ed0d2e097c11850c786ae1db2862c2f507a1430e21d84b10d2a11da860c3d9083942fe0b38b4a909b235c42650bd8a2e3b7285dc7791dd11fbe47587ee91a323a446850b98a1a144c2ce85f2a16f19ec029845890df2294437480f91d6203a3b6c72d0ed942d617c83a4a1670d9c5a250b18b2e12bc23b48178b2a1db23e5c7cb102d0afe16082bf07a142ae26d85410a091f56405861d0faa22ca400d0ab100142be3508232a15b0fb421050ab91fa229a854c13f025e00aa09cc12b027200aa853c61301f20772852c1ed0d4608d2851c5530aed1fc646b87f0919b237446647a38f1a1e8a850c8eb10d5427e3518232a13b233446e886c912723f4449482b91e220aa84dd055115122664588898a1331f3c44b484b913222c4425509787c6071a84ac86b11d6230a849c3f1038d42461fd84051941423e39d83dd0f31423631c8768a117422c3bf87811eed422e7bc87831f5542267bf8fb10f0a3ee2843c38303ea3d22842c8fb11d9420e1b183cd0599420606c81c6a0ff07bc0f883d0a0fb137c2f9507b8f1a0fbc37687a4a0f31dd43b98faaa0ef08f47ad506387ea418a3e8c7d10fd2042283ad06708311fae43181090fa71f4c3f54c7b87b20f5c63d50738236076a838c30b20df2174420c8f1108141b621e843f0be541ae177827f07ce0f42834c37f0e7610643cb9067a0aa2172832c3e9026a071264cc3f707ea3262831c2e7067d41860af81daa0bf203440cc8e910314176483905b883221963ea8864916b1efc45a8636836b416c3d74163813a058c0da505b920620e646d8838906723f44195059822a00aa82bc5530ae9415647888eea0a7216c828c8fd1001413e48288099162202247dc8fd11f5413620e904b91f623f442d504981b6411e1f681c6a08b0fc4210c1370389107e21083ad083d410e0dc860107f20742310c4dd0a05187e31085db0c3d41061b883f5083d) (ReplayFast.packedGroup 6 0x41ac7fa91fd0ad21e047fb43cd9e9e483c023917f08ee0d848ff86490c72116426d85270bce0974137804708720f3401580c7050a2baa55fc35f158e2afc3b08fe9241a3f621e6c26f04ba04ac08e83c9079a0b34575c35f1e923d1c9068aeb056e3d5a906c32f06623d028f9c4ed088d18d631a8446a2ff45fc03691f311fa48328f9d1f322ff01b48bf8013211547ce8f9920da2fe011c02181a12419483e76d80ff1d6548368d28572a3e745fc009806d211647040cf81a123a647ca905d09524014826900865b007a230c903d0a10891481630585d8972b16d42e18b94a40741440e852018cb61aba8ffc69b08ed47f67f084851fb947ee8b58f4ea3f33d4c2488f4aa2ff45fc03691f90162067c7a451f984de3d228fbcf531ea21de47ad51f59ea6126c7a851f39fbe47c67f487791fc145ce8b9918086af0d5c7a351ef89da437a8bfc06d22fe45a48e988fd0a4a1c2c7ae517f84e601b48bf91d2a3d33d4c3bd8f5aa0171df43c2900aa3a73d443c28f52a363045484551a58bce17b4291519780da45fe0d080aca2d73d4c2428f4ca2cf3d442418f4ca2830fa40e3506ba0d63fcc2428ffca2531494888c2c521af1a74118508b82ee05ec20790898c260772835c49b09063fd2831c6a308ed23f634a847691e3061c8d248e98d424442472c25b23a52376039916691b707ac89448d78d0e45fa45fc3df228122f68459088917710e48f448b9808241aa458c06b20d522be0349196914b10cc8b548a380d246c2043c1e3010d227e3c690d68f53180c3d441cd837207320e9c1b903a508060f1820083ff078c0ff420583c60812221c431088511162188444889710c4225489d86ce418a0e8c1b903a1073e0dc81ce8443079411044618866118210ec1e50439086e0f2821a88c710cc2314867892a19ca405c86710151fb643387ec910722c445748599162220a3ffc8b10ffd1f7e42c87de8f9321643e447dd90b21f723e3c8a50f8d21ee452887a9117236c445488191b62202413c8db104d1fa646d87e890ff239443f484391ca210a412c8e5104920fe478883e907723c441d488991e22222428c8fd10a102ee47e80ba908b23f442247c591ae1f1226cc8dd09b1224646e88908f7b23a43de4637917e18da442c8bd0c6d215645d863690a722e431b45e591461792428c89d0bc920fe44f85e489b3221426c43bf90aa0efa41ec853077d20ee42883be85db20f417647df907e0bb23e2c83b05d902ee3ef80ba801b1f1400647bd8f7a00323e3c7c700191f263e4800ca32b018c8ca51ed8b8e45728c0c06923010d8621d8360a27307ac89c42038cc6080a883c069220d436612390d8851707bc145423183da08c2117c1ed045d08460f58210841f07ac107420b83d6082a106c1eb041908b60f6822c8d831e4436047a18f1a1e8223bc43b08ed0bde0f882f6841307ac10447a58f1a1e9222cc43908b10d5e03c8356a3831a7c8e050a580fa429285bc439216d47ae03180691de947a627f8458a3cf154c2d247c384ba1f0a8f2c1570055478e0cf826f0f85427e130909ea1fb01bc0f6825d058608c2835c26f0155228624a88a08ce700f44504501896e10ec2ca8360859319cc28042c7881a41aa119c26100de07b487e869d058e0b24119518b80de09848c5482190b220828f0c26f085a0eaa8d1c2412345477e05b80ea846708cc1a2c34507a1030e07d82e3223e030c38c82aea3bb136c28351db8d321d9a87cd0f90d5d42be34091228ffb17fc3fe435783da0d5c857516fa2de1aba8ecc5ed0b5d475e30991d589b614828e9c1ed046608c41a282bea31707b48c551d184b6427a8e2c4332389473e0f282b7043911262188448a30710c432d9182843f079410f51a383ca1a0c8d151cd84b60d441d4517f83ca465415b917e90e71a0443951cb8d02117a84fc1ed213d4726017818f012d471e078802aa38b15fc23048a18862196c22448978b0e179444b88e51141427e1a8909ea38703042f9518b8d42462a464c7dd11921aba8dbc111030e05522cfc1a5236d166e2cf859a8ac315842f9451d8a3a17ca8e0c43b00f6168c23b51bf8d0a23ae35c88b78dee18dc46988eb116d458e0329162a37b1c34292452989b617ca292c5250bd214a28ddc1cb02ed1f8647487e091ab237446a51b9834e46de02180b0909f23f442783be853f0794195829f072208848dac2b105c546ce39687668c6b18d422f51b1865e46028d7c1a7235b010c056517b80d245ec8c051ab83da427a8d4c19d0161469e02180aaa2f301a48bc517ba2f620828c6c5ed0bd21692435c86b11d601a48c6518f8986463a8d2c03d022211240aa88690fe723a43f951a3865e087a280c439009a14028d0c2b10ded45e68bc91730135467e02e917da2fa025a1a7c4db0a4d026e0f2809a86931ae436a429f86920d3c14f519d8af61daa8cdd117223d46660888154868f0d1c1e8519788660cec8b5918122e745cc43d45018a021162865c4fb0be5166e2cd85f2896b10ec34984b521954656343845ea32723ac45b8636a32307b411944ab8d2a12ac8c7c66d0d6d463643a9106a217079402d809b8d1a442a04cc0990002026a8c5c353046546262189182a30f0a1c1e850fba1f621aa8c2c0330b59460e0198448a3030794347821ea2ff21ec8b9821ca2fb1f748bdc85910fa)) (q (ReplayFast.packedGroup 6 0x11e40f2868f220e21d443b887d0fc6208476a80b709823b3c01a91de816f45ac05b900a8f7b1ef47e984b71fa91ef63b683cd00da079403087bd096e3b447fa47bd80c207947fe87bd1da51db63b684b71de91db67f984ad1fdd0f3623c81a1033e3ff47ea900b1fbe1e0434180610ef6400c80283cd2002235c15b8ff3043a12b440c91e91fdd0a7e758829f013a16c422084cb1ea61dfc3bc8f5b0eda3d62758c45b1ea61de43bf88af9dfe149214fcf4b013a12b47fa87790efe22bc7fc41799eaa0aac0be410f87520a7c1d54035a14201840f281cb02ee05e4892810f0656088407387c1006a3b3c01e8eb0806b2afc01a8f189da31ef476840b780da067c45c8ed3016e03ac0e58177224a043c7808f1c9dab01b43f08ed5016e03ac0e58177224a043c78f8f01806a1f2277fcf5b079a3d6277dc06523451ef621880b7157e00e43de88688fc3010405547bd8fc21ef4075810f2375054e07081529df33d248d18f24813709cc04d4ef589823fb2457cff7079a14923b6c69f2365046e2e185b51565026e04e823708f209bc04d811b1fae3f849098ff5096e3ff47a087830d3e46cc804411b813609bc11b809d08f21db477a8ef7065e45ec08d8efa8edb026c137809d0eda3f3c45786811fa612dc83548af84de3f3c4578fd10cb6017c11b84790f0a3f5425b8fd31d9b45bc22f48af898241aa3b6c26f046e11e43b68ecd1df23f74457917b1fd20cac3b54ef9896e3f7c7a0877f0d3e46cc7f34ecd8d06017c11b847923460cbc40f881910f6230488387851d9a12dc9008fec9d9b3c047f7476d80be09bc11b8479095a13047668fdd1fbe22bc46b917b1fd23f9419586990efe1db47f34ecd80be468c40f887b220e1e147f9409b84de027411b847901363bd477f8ef70d06046c77d91eb22463be2339c8c121ca441a08dc4b72431026e1378237013a11e404d8f3f1e6a3cdc34186731e76441c87288c10236480479c411b8982046a339cf3f04de3cdc25b811b8f0a3cf204dc26f013a028405480a7046e11e4766811b1fc6132c7ff823701363f4c7e880630d0247bc22f409b846e459c04d8fdd23f23f6a04dc061046e026c0bd832b043e207c339887b220e1e042b68ff68137018411b81150ce6087c04d832b1e36441c87288c124021dac7f84f1b8ed63fe2339c81b103e428443d91071fda19cc78d4fe382363b3404e80a10152029c11b84791fc63ffe7fa8fd722f60cac0bd81790042184c8a282dd01b93f8e13780a10152029c11b84791ffe3f747e78681220e45ec872832b118205ec010917122523f8a7ffc4c120d6130405080a9014e08dc23c91670f0a3fcc883917b21ca0cac460817b004245c47ff91298cae1aba835c7851fa93c06341821f103247a2766c26f013a0284054823708f23d3c08d91291d9a45fc90e8f011fa647f47e84f0183ca41ac78084311fd948767688ecb1d9e47fe34091f9a20e47be87291e991824802780c0b700c2459c8358fed00723c028bfc479046e02a489484c10f0a45aa766cfdd1f9e41ac766516b9fe63f548358ed2a2533fd47eb8ed520d7018405b80ff220e45ec43b832b0fc605e40e580ea8237027405080a9096e12b408d4f01957e21a440c87bd043e043c195817a9dfb136c869411ba116045408d85729df31abc90086590f0a3be478085691df9027604e806f20d6418c894506b84ba0272098c13102392afe01c91ee879b1cb48ed409d879a02721b0d0950885027604e80b306c22afc8bf826f046e3c947a68f4724263d221b0c09d016609bc1b091e8957f02748358abf22d617628fbc0470cda11628fac7010a4945ae38f9156a2cf1a0c3478ff4a0d73d3c8b5807111fa47fc23b8639157e3d3c8fc809d008e116426d92050a4d3c0e34986b6957f3d3c8b3807111fa47d204ed06b157e47dc04e917f237a0104781921b80de09740574f0383563c0a90ac3e30389463e20581d68b5b00f42d6506b9db62afc8fb917f0a4a2bac8c7921501ca41ac3808caca4331e1477e5217881e075a90ad06b17ed484e197917a957f01c41b088fd157e06ac8f4d1e91e912afe03888fd157d47de7a791f7242648547a751fb8d2646ca8fbd1fb23ee46f28fdd1fb23ef3d3c03888fd23ee47d204eceb31e9e027490b8f4b09da3d3c90790dd1639485e90992159e9a11ec7a5521380e223f48fc52118ae617b428247bf807247bc34087bea41b09740379110a3fb1a0403180390f7e47ba04ec09d079b0f348de409d813a47de0d585691ea63d243c08f58a3e318340ec470580c207947848eb31e4a044401a80b70f8102767a7920f0e0a02748bf918f963e41ae7a68f510afe3c92781cf471e9241ac781917b1e99420e7a987851e9141ae1978f24a0173f7c7fe82411fa91c1604e804722fe3d3c038836120c647fc23b863908b2136c2938613157e06ac90787049e83402c8f84abf86c247da382c35f157e2c7c58481510ec23d021e6c07111f902763828071013a0f342928691231d1c161e688fd008e19b422c85250e0a47721e6cf4f079a01c48b543cd9e9e0f348b54f5789be031a1e6c3cd22fe3d3c1b090631eae06ac8fa4fd9881a420a7abc35f1e923d1c9068f03184a1d5c7ad4f0384823d4a1e6cf4f079a116c8b54aeb8c2607621e6cf4f04de2bac1b083cd1e063bfc3bd8ef695d7) (ReplayFast.packedGroup 6 0x4a1606c81c88bd317b42f485a89003074c14dc8010c350a5e14d83b1052d4a0e2e5926ea50323ec828840724a6074c37880df0a55476630791d90a5549fe2a9860f08ca17248af85a722c31d440a19160869f150c1a7527d844a0d7a93dc223075549e61f887a0a4ef217420c524187ae4902421c84324a149d633c8210a4e703248bdc137038543262fa917b219149c63718502a4df04dc2b9526d90ca1792935c13524d30fc40e25267a0961eb2932c0c90381498e2fb908ea4c309ec45f525f8ab6047292ec5410c59496e1f287a2a4b30f8c210525780ea08b292ac73b0f0d494e20386070f5d0c264218308a4a30f6c0fa83830619493e27180c6a49b19d4106524b8f6e1e8a42bc75905ce215c3d650fb8f0e43ec3d652498cea082a923c215057149161dd8308a48719e433a87a4a48309ec14c479d8d9e17e43ce523f87e21e8a91ec5f9219148ee26d8502a4730a641858843105948de1da830aa46b182431852338f66455a918d12910b91b863e388848db71b8436d8652a45f0fec8f4c60323d148b63ab922b87f61eb2909c73b242548a644c858aa44f23ec912c5ff21ad47ae1f791eaa44741d43cc52218ea2050c1af521f8c0e435a90ed0670f35212e425833ea433411c0e2804901a6049c015521385ce47261ee91c8a41f19dc22c51fd8d3a08ba8f9c60b0a9218b28f7c2f31e0147ae3d9917ea3d31d5c3d651df91da423a8e4c30b108623cc3cc51c5840e0c928dec5530b4d46ee2378652a347085419e5195823e07128c8c75919d9462e2ea862ca2ff1b943d1517b91ee220c30b51758f72455a8b8c60d20c145be89f8294a2d716d430f5167880e1eb482781d2a253415484751238282071288ed0850f3143fe3c390fb8f9e2402147c28f107543de3b087aca1af10043ac87aca1ab18242e3862e8d2f1a5c117489991322412863c679041541ae47987cf0f15416647a888b09ed402e0278208a013050c3a8835ca00b10241cc842e9e87033c07281d321aa3a263f488069cd310341a282cc9ccf3d0c734806900ce399a734cf431d1201947344f4380b2016c02e8f42a007016c245868f012e43dc2305001833a44927ffc66f008a083204cc07320b1021604b80850131228601791c921f62282165c07505953ff6427882905313fee025820c9ff3216c20e4ff788f211223dfc6690f7d3fd630881dc9fe71cbc17b4eff8cf6014c77f4ff1809e19e4190820e9fdf00cc04b4fed84c60c6c1074fe991920252289c5130be5164628685930b2217ca091c12304091ef615b87bc9fcf060c04b4ecd8cfe3b32336c66d097a22ee02688ba8a3b146428e4fe58632083a7f1c669088d3f8633491f29fbf0bbc1ae4fdd822a076a7edc32f18453f5e03e88e49fab1a2402d8101056e025487f821c9fa7025c90387d89fa33d544728639041e0834187829d057e0f441a5822c9eab0a8c18a82089e831a8c1184f3f853a0f42049c057232a43dc0494f3d80de02c279dc447212a1aba79cc065065e087a79bc679041d3cd6177840d06b93c7e0ad811c9e3b19bc106488d8cca00f44464f1b8aa6447278cc03f0cd2481a339c6730d5d3c062ab811c8247204c3f881229dff4644118820f058e083277cc67b041d3bd630890cc9dab19ec1064ed3854a0832768c06d033e02aa767c60f069d3b2e407836d04093ac6037825d015522be30785a4897301c425c80ae911b21ac2244877808e130c05747e387d207123dfc03f08911ef6341824304391e7e3ec87d7101e206410290e1043a087c1ed82fd04f60ff441d876d908e0cfa382c05b04864722165c2cb21ad1afe015816901f51a2e9058abe8c6b019c8e244298d42431a001c0031db50a86396879f0e9d0a7e15082878d7e03aa087c03909da043a119c61b107e22a2087c539111e223485090e50c690276350823081370a1c32940358bce17b429340038006027401a810f013605e638f8f5c8137018c23c918b1eb61a2c22f887521423d4c04d87731ea23d642608f4b0cb615b4224803d1e11043e01a845b000602747a4810f09923d443c1877d115d043e7a48f530ef61e047ad81791eb102de8ba9194806b000c04e80b70eda043c22086a7006a3764265829f035609848c58ff90ee63fdc7fd852504660c5e18b842907550a7e7ee877b0f023fe47fb81798d4246ca075c0bf051502de05b80eb1e99043e0878ff509923fca087c4b709723ff201ac0350139026e04d8f5281d7027425c8f52816f000c353809ba1061de48c58f5a806b12dc7a840039db6027400184b92379000e04d809d053e000c01a80b71e8e3d447a9809d098211e47a7910710fa208443a868f00c610cc07580ff1e963c940bc91a3021e3d22075c09d08f23d3c88388752142018c43e882109823d2c55f868f086603ac7a48705021f15b46d78eb31eb21dcc7ad8f5d085a043a382cf4f02f342843828f09007a437c27384eb02f10f3627590de81d709048bd8379154502de7a3806308f2441c43e88211ea206ac77c8f52806b027401a84b71e9900d614f8f5080070a7c04d809d08f23d3c03683cd0fc2483c3de8063016e000c7eb87bf1d95000e04e844100c63d3c219806d0fc2483c23c81e50d1e441c43a887710fa42843f188211daa00d432d80eb0006112205bc0b71faa13047e840b780c6116c219806d0fc2))) (q (q (ReplayFast.packedGroup 6 0x75a9dfd12d03ad4ef623293bb8c1e14829dcc7bb1f694ede02080aca76b3d9c9d9c71f1edd4ec603580ab002203ea827c605080e43dc0a8904ea75f4ebc122823f1e8d4ebe73782391cd94eb620291e8a717184c0ed938b03b91ec63a887b0a757004c0bd53a982960cfa9d3c14303b54e960649334a6cb02342e2819aa4af0e4c1f3820705de4d928fed1fd24ad4e8e30390d0a74346942d35257a14a495c292539fa52e2e829cec08b1ce14e6e0808fa8a7330f643cc53978ede374a9cac82f100d4e4e3a89302a72344b40ee53378a864cda9c7c4db0ade140a19ec33d0f554e363079062a717055c89652898a624a2295ed2bd24814e161f59384a7131b8c3d1538787d61b8c9c2c74b0f494e0e0358073035d4e062328524a6ff059423685aaa6fb4c0c827d04f03a14dee981900903a14dde309870126ed4de61c4841ea6ef03e41a7537583e24d4a9b9c60f069d4d0e3039342a5fb4bf415d51e582ba47929b8c06b015d20c6047824c8fa31f4440347d38fa620c29b7c1571e0144b607a912ca2b3172c2a99158a6db023c3568252867b0eec159833ca6d7100c0e951c781ee471a076c0f301d94a1609e9284a6d308547af536782760c8a9b2c14106454d8e226929c846301e41185361a13a1b529afc12d027a00aa9aed05308394d6e1fc838b257e4bea285c44d0a1544861f49120a6b3414c0e95357a53e076a076c0ed00551ffe3ff8862a6ab1384360535385e200aa991c44d264615c29a8c2ad0651137e2f6852089bb137426f828aa69f3e7c7a7823d1ec54d3676e8edb047a3ba29a4c1c52692071a04dd07f01360f429a5c3f907ea2f9a78ec04b1e394d2602480dca68f071c0e2804922354d1621c843b09954d0e07281d29023233440852b9887a4ae279fc3e7061e3cfa9a0c02102f54cfe2268f8ea67b01bc116533b889a140a99cc44d0bae15e299bc0c923b94cd60a081c8a6670e2c7c153098d9e4c2282fc20520be087a937c5d724dd4cc629f90d2a65f0f6491e88bf11f20edc996c86508394cae41792409da7012c76953298a9a4c9e226923aa2470fa4891532590ca4bfa991c5ed0a054c861f38141263f036c0e4531d889a15e2987c08b03314c260678298a5c71be437e86529fa3183c29346ff819e4a6237dc6fb0dfe194a7a1c4031e85043e23d810e84af095c7e848db80a6236a970c48525c14b0634192c0a56b016c95a48a1892a22827ebc6a31fad3b362428ecc8d17124434552cd8cce4b8a941c05d259947162a99282a2ff0fbc8bf4085805a02127f0c3e723891c1625087048f7b016c3de4b95806e3f82176c5bf172906f60f482ec817706f405d47df83d21f7a3e2c1e90f89136621a84d8a607181c98750f7880243da925c60b26113f8e01f8fe28dbf19e436f5185892e4612800c06d20011e761ef879c885316642144f5584c63d52452c067114947de205912ea0d30f6483443138c264c0a08bc313022d3b560298ed49fff0f94925426d84da3ffa261c4c323ed418e03e9062a273014c89c5319880e414447d9318a637102c94853198c0e4c3c0e88751028616a2922d24505254c5e0e392a101b94c560e281c7017a42a2989c13f03914c4647c886521814c3e20387aca61b088c89350f78c0643da985c60307f61d5c93392fea613136c2a08526a60f0f5c20b53058c0e414447d81d106661eb2981c41101f2077a980c5ff0c3548661f69218a5ff0e2c20f4d5b9ab617ca90bc173242d3b6676c81d0a5fb23ec3d787ab0bc60cd4427410b83a63a2408552fb8c0a05340e852f98c364bde12f87aca45317742ed83fb0eae48a43d652f582be103c1ac52f389b6150428352eba5d6149a978c077223d4bbe3ea81d2a5db150c8ee52eba23e01dc29052e98bea18727f9c32d05710d0e022826524990d061a183b50681045e08b8ff2a5cf136c78d52e58b8a170c2de8d18a5c70c1c10252e180d23b3296fd0a125ad4b761318326a40f00fc90350f9a1f2087296dc53f2289235e03488d6a5b300fc33490e0a213007c88450b5830242d296bc65b088d13f625384fd216d0ab602582aca5ab014c92652d3833a02aa156c675055a0832926c2a724993fb633c8fec8247199c1838122a5a31c3429552cfa0be4382966c48108bd4b2e06f8522a5931a24248823d0d154b1e7f6820f258b0c642ba52c38c0e074a960c65704861aba95fd05308353d0603e8f40a57b20bc43052bb8c0e487c82790d0a007062c2bf9002a57310ec29051678c0e459a93ac04f24e94ade02e8460a56b08fc0c88096a5671f2c31b52b1903e21ec23143318662305a957c6790aed4ab602380430ae54aae2788499088d20063008800a33315ec195805903064662954c59506b94a9e467886f08954a961fc841a913f0fac44f4eff8d4601f477f46df8636082a36cc6d90dbe194a8fac54708ca03e48fa52a3818a02f42f983c7038d4a86849804924d14a7e0b58171005518862a686e30aa6172422692870ae21884867529d8aa617242b95275864249d23a4c6dd0dae194a3a1c7430e92194a94dc5ff244a097c30d52998116043294bc40f0c2205cc0ed5295881e057c0eb52938c2205840ec52918c2205840ed528f881e05bc0eb528d87e21e34371854309b61e94945c5630a051fb630f81090fda22ca944c08f02194a1e358846b0995) (ReplayFast.packedGroup 6 0x11fc74d54fd891a126481152b387b24acaa7dc6750ddd53e6900909525ad53de1eb92b289bf137c2d754bba9762ae2a7ad093017a4c5aa79d29b161553c629985350b862e4aa77d053284153b61fd93f4a9d7426c3cc54e987d61d0c3d252f98bfe4be2a73c3e926ea0c9c19281eb26bd53962038800a9c7100ca6b54e183d607b413b429b8aae0a6a78fc5bf1a3512ae5df8c050d9e2ff2178c4db0a0612ac290413185e204c214dc2f11e3d073e300829b039d537e2fb85f516514f769ee8f48a9bb14cc67f54db9dbe3dd407f8eb69d5b3ab4a6d8ebd01fa39daa6dc0ff02023972a6cc071008a02ba756cee51d5a040c72f54d78c020a6c0e8535987f24d62a6ac3f727e9534e0b085d10b4d5346577852f15e1533e07289fea99b17dc2fa8c00a99717dc9cc54c98bee17d468554c78a6a345a471c8e3083d53161f49353a0fe4d4c1e854c391061872806c2152019530639993f587b24fd49cc54bf8d5a1e2aa5ec403100152ee91e8aca995714d42998caaa3470ff48d154b99106187a3c4c5c30f1152de1eb83d915cd128e2e0808d0a6a128aa5ac5fd0b0d4d0600c9340a0bb0fec82e91e8a9671cec3ce5439a872423aa58d0cf0f4152be863901ca95b16f40a6941b25f551e6200947885b71ccc16d54aba29a402c0e0547d87fe51f2a54c1370aed529e33c874ea94351c4a508652a94b035c09981c0a9470e947c154a1a212009407d549f83e2009c00e817706c552760fa8c30a90b52148ef549ba5220f04210548d82665232a4cd06711dd50ce30993a6a6af18449ab531f87da4c7a0c9c19328660732989c3ed01ae4c4aa4bc0e502154d0e2029342a92b07d47ae54938192424aa48c3d50615523e3079318a91b03640e1548b87aa0f5c62e548982e60c4a346c6890d1a1eaaa43c3d90f3552161ee833d91f60cf42f190d6a90751149db415da25a057401550f38d3e43caa40c531021951fe2a18502a8f351e49d1547d900a21249d45479900a2124a3c547b84f60f6c41d54798eb24ea2a01c5f9211d1e5e39d8796a7530b9c1b593a8a6fb037c29242db823e0c2a143c407280647a208bd23f24f20fc43c6840b27b6424c9348397022e0b5416d8286a61b103411184070c0e4c349be835aa8ef10241cb842ea8eb20ac41d82ff05294ffe4018807107620e417293ff057151ce309907f2102136c8399390a8e3008c00e80fa8e5f1cbc3a7516d828645b2a37c367286d487e825921ea87f101ca1f542f87f650baa36d2910ed50cfe19f946b82860c4aa34c3d528c5519e37287b524b50cf6173833ca8cb176c8475115829e445219ec7590679514ea29885aa8c70fec1dd546190b623ec8f4545fa0a223ec961925301be517a41ec0a903650c26184883ca8bf1bc4166545d8d861ccc3d2472d8e5a1da29efc40327bd516e2bf81d08d2b1a54329545985fa0a4aa2bc2231fb10eee1bf841a85f70eec17d8292a22b10043b0911521ed5156337820ea8a74144961450b8a9a142a8b6c60f22d9514617388ff1202210442487cf06160cfc0c38786a89f18e43a74ef980a63be2335c66b0e9d006e009801b01554f769ee8f78a89b10fc21c8570863b0fac18e842ea79b1d649e6544b87ae0a5296ed2dd06514eaea2293ab01b951263ac90fea88f0f5c14c54458032003c06e54438ed6407aa20c607080e0742982c4072609486e020921aa587101c9615417a82e0114191543f8836414c9d1543d8f763e0aa1dc701069d3aae3ab8eaaa87317742c54f57850a03547ab543787ea105aa1ac0c928694e86232860f274150d608f81c8a86708d44025431889a15caa17d05d0f5d493e142924ea66b138478d513fa27e1e5a7fdc3e9266a05047fd54178646505c10651878f22461aa16c5530b9211342b8416f82de05a401543378802181c981833703a14cc626d9330a85739ec737823d1cd950a637192ec863b0c7493c52bda57a50829d2c3e927494a161f49284873f0e7c17154278aa615dc2ba85c90591509644c8586a847156c2f953918c2641b49c8542187ae1072a0fd0511066073415c814304260d62a0ec74b2241506e4028235032d46ee293852509c246ea541ca83150e00aa7fdd4171ff60c8aa0cc6f126e54dee303840720a223ec9bd5417864619e419354158ea216baa09c40f06b5504627180dca81b50349a153dfa7be4acaa07c11f24d1503640483bea817032484b44dd89ba0f42a04c0e522cd0a1e14383d0a80f3a2408254058dc61e92a01c90510124beaa00c78d25cd4ffe109835aa5fb101441992fca7fb1b0c97652b387f61072100d2b304014fee1c6808b03350cf61fe88fb108a0cf442753f984f60a4a9fbc06b01554fd6833841ca7e71ed421753f189d63f8a9f7c40b03b94fb634f8768a7d7184c8304ff39006201c41d88391fe54fa6338866b0e494f9e2f78572a7cb10148289342863b0c7493448e391c6217a76cc6051db12bae02d821e82bb057457553e3a1260aac3d253e1a14e2fc29efd05326854f7611e8f5ea7b7102c217537d8ea2050c9be53d98f6a227a063c0d3018d4f5e8968aeaa7ab1d5c8b353d388ce14929aac6db26aa194a9e8c4db27794f3e10a8f6ea79b1d5c67c53cb85de0d629e4c08d0b8a06629e3c1db00e607729e2c3e7027a035c0e053c381561f8402181c0a78323ec87b519ba336)) (q (ReplayFast.packedGroup 6 0x1a7c0c587710b2a38027f7c68300b62304463881921ca1f6c8c08461029e399a7f3c2651a6e099c7018da900b61e442f885eb03d610e433d90f31bfa42bc1328d3704ce380c6d482370f1e1e347f78e071fce081ca534fef8d0619643574fe78bd607ac21c87910be219ec8798dfd24ea360c01790030ad238026d4c499091a37ec6fe869f2ae9366e13280051a6e379c02d8d9d04ce380c11b83c7079e459440f87db1b3636a425084991c0237ec2b59527227136a63b98e0724ea360c0178fe69b37099c0028e031bce08dc6ce9165103642841328d37054e0a947028d551b3637ec6d484a12ad638026d4c6571bce36748b288191182369e34186ae9b3700b432b92aa914713c4223400584ce08dc00288a31b3637bc6d3805b2216062440f87db1b52385c0198097092638d46d5c7231c9936a613387770efa39242b48e3a9b371dec00248a384ce09943bd8d40800b099c1e783cb06b2099411b878f000a228c9f68d48914710ec3c885f10f1e17ac0f588a31bde366c6fb805903121a7c87995750ee219e46f485951bea399c6f68da90fb1228e02d88a30d3e392c6d58efb0312207c3ed8e671c3e458c2508e410ad25632733c4991fdd228e02d843b0f221e3c0f595750ca619e4451958d0ee216543c785eb0bde1da42d448a391461e3c6d38e4b1c2e39240c487710066025c2ca87d91c7636a6850918491471e3c4518e4b1c2e1dc424b85951c75228e3c784a10932387c40b8e14800b099c1e783cb06b2099411b878f1b5255d400295952b265594ac887712ade15ec451848d0932383a451c2652b3634ea002ce670f1e00143b48d48800b228c002918291471e3c3b48daa800b0cbc0c4800511463bec71340058f1e207440f87f70fb6001404b857b00661dc470f51838f1e55f26d4c2651cce099c1e783cb06b208dc33e8da91bde34d46cd8deb1bee12348c187d721ca467423051838312123404280971aa600bc1528d8124ea55c26d4c2651cce099c11b8da90d32392c6a48dab1c5e123477d8189103e1f6c8b1c085012e1e046b1802f1cae0a9493a8d949b5309947338267079e0f2c1ac86a522c60cbc6978da70ed63684246867d0bd617bc2bd85a708c221d485087811b5215a48c18d9ea2c719f41338265046e17ac2f7821f103a207c3fb87db10f61dac2bd85a72b3a389c6d08d3b22c606246c38005093215ac707559d84ca08dc230959b091a369cab291630ad63632acdc265046e3504697847f22c634e42b58d2cab331d5c64e55979c4212046a555959a9238bc2408e1eab2734d46f584811bd15646ac88d3f1c4a120470a5591ab2234e42458e0eab2311f424b8d3aab17562c70a84911c65563e70084891bf955a6ab48e0b2b1b1e0472b55698ef655a2ac5c49509363842ac4ce392b0f1dec6ff55858ef637eaac1ce0d0ef6396aac0d581090a124470755819c4611fc708557faafe11fc2448e14aaff389424a8e0eaae717bcab9557d8ed237daabdcdfd00d2379aabcc62d0edd55de3bd87791c01237625b859703422372abac7910f1e07ac21c867b0ca555ce33c8570aae31e046fa556f8d021a0c6f5556d8f0a1de4705556b8ad255a63b98e06aacf38b42b48e24aacb389c70b84811a81558e32d86591c390966037804504b202baab0c3e303811b5635c82910da9557e18c914ca1f31a0c87c555da85609241218f46aa930fec2fb9548876310741d882bca86f0fe430090c2a8370dcca1b51a98c1a102c0ed5037829643441b5941a9d4f00cc33084489d3f01b402191a89d2f3a5c7538e9ea04f0cac8c04ea7a04e125c81b4e979d2e3a9c240902e9d2f11f42458e96aab70cac40c9180aab301ac0565557854a3b5278ec2a51e3944163479104aaab3d247af823b1ce1554e1488e7ca4cf0fec30192672565530ea61922aa6e34dc429552f78bfe4bdaaa8c5c30c3d4d5e2059356a0af171c82b554f85ce4452aa6c54521b5552ea29841eaa930f6498092f9115222cc82a886527321ddc20d554786fe54e2a5cd4b9083555162df861eaa870f943da9388aa8316fca5cd4b910c554fe0fa8f4eaa7b187c8589462aa770f541bf905caa73542c8b546e98dd21d1c3d25537880e47a21ddc3d5077554d62fe85b50c3516363ab858ca6ab4d542925533880a4be29f1c3ef27c54f6e1f193daa6df04ac9b752cd80764b32927c0f1249d1e7e01d879ea48b0f6c92252818c0e4a0242bc40110ad1afe03986be91e310c4478553186321f8a9bac3e926be4dd41944949934e16dc4a4552f8802325a258c5ff0962186aa96c5972a393a9674984911d4954ae2e18b3085370f7c3cc412982520a6aa94d227114d549e2b48326a97b0394a5e55258f3623dc4419300aa470fe497d5393a7260aa29b5c0e526d554862f585f10a4d547e30785a6aa3b01ec23b551b8d46194a3a6c5750ae61d340268458a6ab3f4423b46c189c63f42144c2890d810a0e329828326a953fe74994ff1d49546685382e2a987530c48252f7a5ee1872a8bc5ff245554562718522aa270f241e08324aa2317fc1fd83d72185543e2ff83fb2185543630f950ba162107a010c02100260372a84c5eb0be21482a82c5bf2a09541e2ab8130aa0b170c5575503811a0662a80c499205153f63729384925724c4297892a8da720443695035a9fa40b42409034a9ff) (q (ReplayFast.packedGroup 6 0x356a0efc47903be207417890b709fa19b438e95968cdb19b424384811c2119b669e847b1a7113f60ef847905e242dc27e881d1a76383c24986731c450bc640e80050bd6213476a95750d22141c373866d05e1213640e8713000a17c438d8f1d0a111c4e00285f10a0a0ab42814507800a17c42838ed50a0a1c4c28445078be21b9c3908506903b371427e81df1b761234698432fa1ea34f42468e2283bf13f423c8005008a36a419794551df22074713957f016601bc0368da11bd601ac6b885f10bd60f2c1e781ab03be37f240ec4fd000a0cbc77c804528aa36a4035806d00de207423f8dc4903b11e42f885eb07960f3c70b8de91ade367cabf917703be37ea1c7ce5b216d0cbe23c8005016636a403585eb003e13f43c885f10f1e07ac1c7832f1c4e19bc6d58652865f36a403684fd1b4201bc6f5806b1ae200142f885eb07960f3c0ef8dfd035647e20efc1df06ca09041978359159e2ea40728c0f0e0214aa1c7cda903020be41e5806b0bd601b40ef806f000a1e341e79185091211fc954836506b221341c783c7079e369440e8d9e909b0f1c1e78ded1bd220760d39526871f0cbc1208efb18522ea440e877b080e2134981838f120e0f6499652a9878e0f3c8fc81ab034e549c6fd51f989fa17bcac780b5258946168c28dc4a33f17ac2f8852aa30b36a403584fd0be217ac9684dab8d2214aa6d4c04508f2001405748d99c4e385c23d8e3489fb11e400288d929b213f246cc8d9005a11e46d48e17216e36ac72dc0050be24b54aab85069b5736a40168daa9b53236424f84a11b231aac6c8877b0ee636a446b8e370e4639626c8c5eb087607ac3c885f10cf643cc71c88cb8e46396a355c78f1c2a19f46c88e1e8cfb1dec3b98dfb11ae387227ec02d1a821aac46c8d390bd610ec0f587910be219ec8798d49005a350427e919f1a7913f627e88d91a7255d42f5843b03d61e442f8867b21e635248018d3508f219f40168d41230a232c40c86ad00121d6410f44fd83d6236469c867b200634d40f295750d3635142f5843b0f2217c48798d490cfa11e4029802d1a82467c69e84fd230a350c46686b910a61c9c6a38fed0ef634da8cfc49b1a7e15a43b98d46a30b55d434d8d45216e139c0028ed5051a13f41a48d4291b307ac3c7879108764614329869b0cfa17ac2f890f3200645f424884990cb610c423c91831a7a34d46a48d450a2e34ac15b806103ca1c6c6a186b90dee234c46c919310421c9c10e8d470482235c69b5185a2fa124424a8499088211e4002867900f634f4ac58e37008a01c405881ab0f0237fa03dc6790cea196c2188517230a015403d807d00e234bc69a8d3f1a86351c69586830a2a351435c82b7233a3b346a4519d83ca1c9c19d86372313208411051858c7211dc33c91831a7e351c2ca87731a91460e00294d8a2fb3714016c1eb0cde00b240bc78f0d3e205a8bcd1ab2552418a8b9c0590312399a8b1cdcb0f0236ca878ce070efe3802857c0330799400e3c8878f0876546a002c25500093fbe2cc8e549fcf1f647e9d0a115d539563c786a10ecd37de72a8ded11ae37d476687731bed3b363c78d909cab10ec3c885f10bd607ac3bc8df721e619e43bf8df49c631e3c9f6400584c60012717c8d71a8d364634f85950ecd2bae32d8aea9b0f12647084aeb8932462246bc78f0f1a235a46dc7d721ca467488248d78636529a133c78f0ece1da42bd832b0641001600282671b891a568788b8106e62e22339c71d1c610c868b99104805b1e443c7843b0d2900166d9800504ca00b41908d350ce634e23b8c04b054a446a339c2650ce634ec3c28d3f0b2e361c3c787708ce71a0c11b847f23f10c860168db3000a08dc3c7878d03d61e143bd878111ae19e4a53832127ce236c3398d6709324624434887110321f746c885990ed61d9c195867d0d3e2bac6f54d919bee365402d818d1ccd359e3c885f10bd6387c707843b21e5236e32d86571c421c6470c4673891a017411b8005005a36cc3c2877b0f02235c3c7878d294e0c843398d811bd200bc0c68fd28ce7123434082370ce5235e3c795631c7e395c72c8df50b32476c02d87671caa1a7c7168ecd0e4638da016cdb311b63f9c717802d0f0a13fe3c08e3e805b15bc01687851bd900b6801848d00ba116caba86a704ca08dc27f84d122fa1234017802d1b16362416491791b1e365432b869925c2364227fd003091a55d40298fef005e00b46c582a509fe45e488d8d951ace1a6446b8d90a00706440c68d8a9c5f15a41e383cf0ad638ba7f7c48d233d00b6016802f1a9d3f9e6d98fe70ad209943c08d469fcf09943c28d3e91b719ec21c82651b661e442f885eb03d6236c69d90f31b0f1dec6a448db91b6361c71487191c61361e46d8db30cf610e43c885f10bd607ac8798d870e32560a6c3c77b1f81236e6d983c7079e236c6c3856b0ad238be96e82dd2271361e2f5867b03d610e43c885f121e61decab68e4091b708dc6d995750cfa00146f5805b0ef638bc7f388c1118e20643ed821f06563fbc71284a103221c140428d871ab20a9446d4fef8b321daa7f3d2c109421e04ab34da98ee655dc2b48e069b3700b408180948ee31a7c3b3400584ca08dc3c783cb079e0d6413380051a6e379c7018d9d00b61a0c6cd8e0b1b523f9c6fd9201118e3fbc3ed8dfd1cce) (ReplayFast.packedGroup 6 0x8fc6f442f18cae077c01988a325ae34b471f867905e134b60ef803325ae139c125819110ce4ad473380571a5a35843b88d769a5b00140f586791fe235525d4c0051bf6380470388671fe2360a339c8e90cda19ca465c67f0d72195c0ef80051186234c35792c10496354c6f3407b9852195c0ef8d3700f6230c35787810ef61e146a38d5b1a7d01ee69c8c290cae077c00290a1114634a4769878500f519b66b88d6d0cfe30a435c865703be001446588c31182428440c88d111ae35ac3368d391a8e228c2d68d29175234b26b5c0051aa746847a0466d91ae4284614865703be001433687bd1bd237d445185ad1aa636045d4c2a52abd19b633f8d6b0486016c10f832b214230a40ef866d1c623a9c70f48cb91ae10ec61481df0f2217c42f581eb0cda35e43bf88cb21e63b345d48ded258201ec3554d799a8e395c9608ba91be919b646b86a70e4619b26b8c1a91b7535b60d48d6d1ae2131c7128d790f0a37f26bcc1a9016a1dfc7164d71808a1bc400285f10bd64dc26b6c005184901ee69f84af00f535ae28b8d6a9aab400c6c04d4d9ca21dcc7668fc098531c6c3918e52984b12cca6c49cd9c3219d433ec67d1acd23a60d48e23005a38d434881a91c4600b471a843b0f2217c42f581eb0cf243cc46b9588914b1e443c694fa8d2338dc3b9877f1c723b347194445a6c2228a0d4cd89114a1c3447488a5088a06a4389845b000a17c42f582cb139a309461487711aa6090c1208d290d223552614c0051ad6353412082a51ada54c48a64c2588b617c42f592ca939b116c2f885eb1aba012c152911b0a4523a64528db70352116c0ef80050be217ac4e6870f059623a47228def0cc221ac45148e98bd617c4002845b035222941658db7021e2afc43490a121ca230c0ef878f1bf244142bd88e923b6560a474cdb70cb61a040d4845b03be00146bc869111d127360d489c38e261f72087c06301fe043a452c45b03525422446c4ef01fe14e23eec7910f1a19d46b84691808a01ac45880af0356132a222c4451b6d132603191ca85970b2c29144498d225422222c1a90e26077c00287910f1e07ac4e1888d0cde3634446866f13861984222803d023e06a40ef8005139a4f9c22488d710d221c46ff90e50fba309469e8045099245a47818da3114a38e2612c05d1b39273608f8d9e911b111408f85ef255e22324e3c3cd212a3692446c44503be22344e18661088a00f40d4871308b6077c002878f03d638d42758c33138e111c267886d008a2334106828d06924b8c72349c3888a047c9f38445023e06a438981df0bde15dc44681eb0bd61e3c2f88791000a077c22d8679139a17244e186530dfa14824e6c8d70cf2116c00287910be21e3c2f583cb079e30a43a88757139a1d64612835b22021482614c6790f221e346148d71854e1bba614ce4523f63f02446c681241111160d4871303be00142f7888d1fe215c46c48c29007213b461989c7088a17244348c3910321d5c6c28d710d021a2a6c2c7910f1e07ac3378d8a9ae3392c72a876b204e37ba614cd89000a22347f885ef0ae206a4389845b03be35c46ca8c2909d630cc22184cf0bae42844618da51b0a35726d2c681240130a60028c29103a0c6433a900b054a357a614c0051fe236946b88da9055a30a46aa4da99c0a1e047224da5800a39441568d609b2b196c3328e489ae3013c6ca866f000a3b4c6b84d958cde077c00287910f1e07ac6c6c4eb1866271c6c5c6b10ca536260d48dbe9b0b0a940be48a38072228a6b8c005249a357a614c7811ab922360d48d891ae21c4c0ef80050bde15dc9f38679185222346c64d71800a13ac2768d8f055a353a614cc330b9230e48fd87571b292236340888d0d16353a446c0051da510a63bf8428835306a42d884fd035216c4426c5ef0ae110a63c28e06835335c421481a90ce71c8c3c08e0c88531c846e284290cb6195c70c87171c4110a644688c31182231c85087db0ce6372c87281a9109a077c00281eb0cf23fc42148c291c3e37ec6c28d8b098e34e46d0c05d005e36760c680969b1743943c8878f1386194c35091071bd130a60ef84490002472a178c0050be217ac2f7871b05e1223633986810352077c44686af085300147f88681035221340ef8d5b1c1637ec6c1803d089221a48728c29085239546ce857b00ce1182614c68108b6077c00283cb079e55ec6f38461048615ec69b876b18520d626adc24b048236c40028ff10cf2077c3c8878f03d6356c6a48d2d08521a8472a8d2f0ca617242e5818512d122360ef8e070d5e092c1208d471ab637d20d4c84d1b9e06a44464ba98f1e0d4e35083530ed106a639188d70bde15dc39081df000a1e3c40e83190352402c32a86390cea0e9c3b383530af6362c5d48e171a8239146f78033220a21d485082a5088e13c46ae4d8b898e02ca5d4cd4b1bf2090c13348e997521aba446c84d08b6077c002878f0bd617bc70a8e4111ae38fc4468d8b103a18e43b3910f0ed1223622d878f0bde17ac474888d1bd9367e2f7857685e338f476982f0909b21346b8475f8ebe464a6b8c7211b89213639087231099356e2638258985301142639168981f06ac0594ba99a96090c6fc484d8ea219b446b9582903b013c7f246e78ee619ce27e8e3e8cdb39343b98e58847f08fc88544fd800a3fc49f342f189e2))))) (q (q (q (ReplayFast.packedGroup 6 0x11162228dbf09fa3ea2283c5e10c3910a628384290872189c6db906c8a0f10e47c344ff8c8e193c3b344fd8c4a41b225fd123145912f62da8a7f0a6624e2224c9130a662692222c6290c46374c836442988723e3a1c7c439087e29bc2db8573026e25a21a5c43b087212742459020868b15349a24327a3ae528218dc34b06890b2e037859e855b015c080849f012909b632e86ae83bf0f8c98a41a9a2e251b20c8c661114501ee03d8fab1f3a12147c9413b82763ca42c08f98827715fc2be8f308163420c7a8407b80f63e7c2448f9080f7126c2418f94805b11ec43593f0800b06a401680b11c6601ecaba80051df206446ff831b1c6e1dfc3ba813a83231df43c2813b9c721a4c71a40b1800a01ec77c867b02760c6c0c880b1216e22ec3918507055902c603d813b0322001477c831b1fe255d40ef84bf097a129c058807b097a0644391826c8163360c7018d371bfa55b43508de70e0a090c05842ad9c1a09b63c28e4c832306a43918e428277001403d81a9027619ec40e85ef0ae904ee0d4807b027612f40c890f11c05064603d813b097a06a413681a9032109b63c084291c7d06461368e488277001403d8ef9078e0f3c193813b03521c8415682cb000a02cc0d481df03221c8c6a5419184962d2c0c884fe85971c8c70642ad9c92380c136c7831c7506a60d487231ba506a6002807b1daa0e3c2e981a8805b001403d92d5005a371a058c7d72ab6236a016c52d00f655d4058802d089102c603d852d071e02c413684c11a6109b6002807b1daa0b7c136852d0d8617c42f5844505960ab2222c52d00f609b4aba84450d325422223c5eb2af1111603d826d2aea19ec21c878f03d64b8c352426d80f614b41c780b10cf610e43c885f10bd607ac87984a9095a34fc136956d1a8102c6361852d00f655d40028ed50bd60204058838f05be1ac4268869b055b55e4392426d80f619ec02980050bde4b1a058c07b016219ec21c878f03d64b8a0d4c2df272d02c603d80b1095214b4a8440b18a5a0e3c03dc00500f614b46b880b11e8201f444640b1835235c401680b100f6077c1368e1700661984275844710da224429c8d71005a02c403d852d0e2604040818d730ee23572136c1a9016201ec296871303be09b46f482432582230440c82ad09de355c3b88d6f0f7a386c3878e20855b35c401680b1010201ec296871303be001461984d30b621aaa136c07b035235c405881df215e428446192c104da092c6fb8de684db077c05881a900f642bc85088c32582480433f8df90e1e37ca0d4cd71005a10ec058807b0a5a1c4c0ef80050f221e3c0f581a9055a3864722803309da357c025826d1c9e1a6c32986791ca211146f8824300b61dc41528d750412040404a87d9214216b43c08d8f06323812222c2ad1ae209b4727800500fa4442136c2ad00f635c41368df1000a3d04378852d109909b6156807b035238642768d5f1ae200b472280b1006614b438981df04863f543b88d74835301ec296871303521f7470c41a99ae200b403d852d0e2619b40588033010235c4016807b0a5a06a426990df10d22064156826d1ae202c42228df10d06016c10f832b0eb2205c7e044459ae207ac80186791a9909b66b880b100f614b4389824b0fba381446b8d4c835335c401680b100f614b438981df000a17c461987dd1c8a090c6f88f410d4601f488882c326a902c605881a9005a34ec136828d1c1e19bc03d852d0e26077c00287dd1da638a46ac866109d6228c43688cd06921c3471540b1835236ec03d852d0e26111434580b10fba350a156c07b0a5a270a058c1a903d62734058843b00f614b4389878f03d613f4156877f0ef2394472b88a50d3e1b6a156c43b0f2217c42f581eb1c7a38fc33a877321e63902058c04500f614b438981df000a0f2c1e784b70a0202c41569169235613b46cc8ceb1b620cec6e742ad800a371c1568d508d17111403d852d0e2619b63ee8e44888b11143458dc51b6e011400283cb079e19b48d580b10dcd2236888884d85865482058c071096e1404058916903560d72373c1eb0cda55cc801466d9b9201ec2758db103d61e3c3c8843b0d36194c33c807b0a5a1c4c0ef80050bde1b9c120866d18651b9e0f5878f0f2210ec34d86530cf201c40228005109a12dc05881ab1b651a2e222843b0f221e3c0f58d411a8a1a6c32986790cfb351c3b9877f1a923b3469f444580f6077c00286b9088a350469c86570cfe13ac33e8d290d162afc434886d119a2244368888d1a561b9c69a82c31e811b9e69c843103ca090445a8d370e6a38ba33ec07b0de214b438987712a4111168c184450cf217bc336c4b70ae111162228045000a083415281a903d619f40228005041a0a342f5843b03d61e442f890f30cae01c403d84eb0692233c4378abf079a358c01e87790dce353c25b91b8888b011403d86b903be001470b866109d619b41068ed3051a11146ae466d800a19e442684b729b101ee03d88e9035219b43908e268cdb45f403dc07b0cda23a2339c06d25a519b66b885151b910bc6121805b21f101ee474866d1ae235b433f8c290cae077c002878d00f6232c850867305e216c42578db3049630dc3918d910066228c96b86cf18160a946b242f19852195c0d481df03d62ea412586af1182231c40c87db05e2387433c90031ace) (ReplayFast.packedGroup 6 0x24743078938923b55244a3953b0e262482481c8a720a2183c30989029233005c2e18964922703ec21d843d0c36187c2fd852d0a411c4e0a087128f9b0f543e64679a0a223ec82186792455240e00b896513320d2c52c47cd86fa106a355c6ab002e0e2c1c28a1a8d57005c4b2837f12b51a4e453861e8c8f26944b7828714fd189e2e195328a47102429145ad9eda3f1415b8ef0802f0b7c00b45a18bfe191a2cfc0fb087610f430985470a4114e631392248a470e447ef401f8c1e16ba00bc01f002d0d2e20392fa8217022c08543458d263d7200fc543003d00a675d8f4d05223e5a012c1b9080e503200fc0251226005c1a28025069600a421e84392a8627e42fb85ff0a061414361801f0b62186c94d88a913be415484790e713b61ccc25ec2ef0722448200fc43b003e10e426584cd0d6a1f821a2c0fb087610e400b923b0d86149406f843d23ae00949de834b0052550c1a285b1097a26d42fb83df2a4912f62d88539097a148c4c045399532148e2fb94e4897b05342d881cf0bba1d5c7b0438f864e14920f4c5c30051009600b802520da17ec21e84390a061b0c1c781e90b62550c1a58029097a14d42cf8538897b24644a383df0bee1f343cd438f869600a400b9543004a10f421c89e714ee17fc2fb83df0a0641b4361879b11ee220c2fb843b087e186c2d8838f0b5a1684a8f43458e2a0d12214d1af0389009600b85430851005e84b8017004a0372224d085247903ee07d83b1869600a207dc0fb0e221c3c7d440fb8bfe1c444d786f10876007c21e8025076224c42fa8701123a10143d789051106112407d85230c1e54d449c44498de217fc1d889af12621c0448e84050f5e241444185f50e224c04495843b003e005c21c843f0b62132c26686b501561aac25e43b18bfe1c444d786f1087610f42998701140e10143d78903120a241c41c880910ca4d0c22486130a46037c4e983b114a1274e29989af0e02281c37885ff080a1ebc482880926861124309892b0e22102c0ed843b003e005c21c870d05c2133c26581a1015524ae49585330a6a29a24e6c5331f51270e21c843f295126be21e84390a861c24281499f87f250824bdd27912ef15b4934496987ee10724a0d18910f9244e21f843924dd23e6a919053254914e629c843b08723e1c7c8847f1f3d23a62fb88db87b250da46bc88b1159233e93c92690ada3ed2465c1410aed22d6858841a915f44a445448a58dc648fa451c403292d22362e185b512ed1ef631f864f0dcf448c3a744bfa4f21c643d2402980521a8425f80290f7a1ed43738a5e8f7b00a4012864b87e248fc9c482f78dca4c5a014c029097e0be431f864f087210fc3a794a880530bdc52f802913a612fc1bd82f912822a7c31f801f002e193c4bd80ab01161d3c1d5873b1d1500a601484be876b0dfc39d83d9076900a63258a9f05ee297c1ec87bd0052007c00b80250e760dfc8248a830bf20ed684791c911f20ed482d464b93e60bdc52f8a9f05ae250450890c104f62a7c17b8a5f07b210f421c885d10564c24543864b0192142438d85048c9709ec21e8439288e1b0ca3f42f7a246223451683e30c9618fc014801f002e193c01282d905be10b421182e112820a2c4f9821113a607d46d783d105ee40144bd80ab011639b2446d123145a18fc00b82df05c227cc108908713a521ae372925a903b419c95247dd87e21d3a3dec11f087e10e42bb863f0c9e448c3b8d2690e9d1c9621c843f0ae51c761f881c88e2710e421f874b0aed1b9e30986e707f226ba373c60f15220f54a3094628db70f6491146ab8c22534a350c78d20d91a4e742823b1edd1a2e7d88f7706063d4233cc1430ea216aa337d3af2aa919b629990c28c8f14cc30e462784be185a311c547099515f621e843924e113fe2a090da891704ec796448388163fd20f4c1e90c46120c2be84ff0b3e122a27fc1e90c4612242be84ff08721c747c54623887215f421d8f848afb07a423e8495091e10ec2cf8f9489ff07a421d84391f3611f47c7448b887610e4245902509364082245c489090640aa0f4c48b03d209cc7d584ff08fe10e47c444ff88763e4a245c43b1f2611e4323863f0d6e10e47d5847f1f1107a621c843b09fe07a4245871d1d2d122e81a848b0942125c81244ff83d215f438e84ff0c4515f621c843b1d2d13fe21d84390afa11f42448e9483d307a427f4623887610e4a7f45ad887610fc457457d9d1e125474e44ff887610e427f8e931d3611ec75044ff887610e427f84870926408a27fc43b087240a4240903289fb512486b4445aa5218721a5d157088a15243dc84fd0b5a0d2a27ec549088a13f421d843909961c2c2be434b89fa0d2c21d843d087e292488683fb0be6267c2fd860924a629bc27f89050eae20247d9945b1f3116b6378857d8c164ae2222c549085310ec21e85eb1ba61c3c290434b88520d2c21d8dbb08fe11ec2cf8dc486970d2c214843d087e11142be86250be515f621d857d0b3e01ea222c43d087e189c2f9434b885210ec7cd834b08fa11147da4429885210ec21c8db71f1e3e1424184fd1f11167e38f87211f5115f6247847b1f2514e621d84390a723e142428f8a8a7311ec2488f94869710ec21c8f8f08f63e6a0f4c1e9087610e41a58e8f09063a421a5c48f08fa3a620f4c4970695079e0f381e91075)) (q (ReplayFast.packedGroup 6 0x4d4a3bdc01729891d7e00b94b08e93005c9af416f802e05ba0aec01702b91d0e00b91e48e4b005c9eb46fb802e46ea36cc01725c51afe00b93be8d77005c9c5469b802e471a34cc017225903b600b80ec8137005c04d4691802e4c5233ec0172431194e00b86fa8c53005c94f4139802e04e2310c0170e91140600b8620879f005c36c4339802e1d0a197c01721510a0600b82808567005c86742ab802e194a015c01700550916341805b048a00c4155821f05660de404b42b38cba3b2c3ec42ab80b6197412280311036207c40787db040a0e1404b42678556446a0efc68304d906a626d90b68347011c03884ad08ee4b9c22c409d84aa3bfa032c265184900266e980090cfa0ce404e80650e460cc435380050be20f1c2f583cb079e06a40ef91c12a5a165c1ad869b0a4e237413b86910ad60c8c2b481a3182e0acc60e849f0ec238e20efc1a907960f3c1ac881703be15a41338e390922387a133c2670922561a133c5692b09077e0d483cb079e0d6440b956883530f3c19786a7119615a402383cb232e0d64ab4876b03be06a42e580b283bf47b43b540c38bee17fc97c861b075a53aa032c09d067219f435380091ba60014061827700ca06a6170876e80cb0cc400286291b7e36c46d78db30cba1dec6e785011b764b840328266818706a4004867d013a0cc42f583cb079e36c46d981dd03be2eb448284070c0e20240e881430185077e004867d013a0cc40d485eb079636c46d981dd0e4a4c0c5d641a9801219f404e8331067216c435380050f1a077c13b8c37035230d42fb8db11a6236bc6d9805b0cba1c94a9990f88353002433e809d06621a9c00281df04ee037c19c83cb1b6234c46d9872522ce373c5d681a916961e040c68dcb0ada35f2214c5f72a49077e0358339078e10a20d6c01703bd027635d800906720f2c1e7809d00121d7c35f8dd30cfa0ce434c81a3035a3fbcab441ad800a0f3c1e38323035a36645bb8d31030635f234cc005079e0f1c19186990d4e1e3c3c687230e9e15a43389151000a36ec6d78d311b6e36fc6e38031138d1e9e037825d23711d7e004867d067215b48b146bf8d76374c004867d06721a6435f8723065d1afe1e583cf013b01bc12e809d034202ca35dc00906721a6416282c3233d1a661e790630b2a0f2c351952d06ba429416b9178813b02741ae822c888f19743ee4331800a111c1988dd6888f001412382411ba90ce633e8009067110663c7878d0bde1d3c33b85728673370c3c28db28663091c11e8de6860b1c7c6e242b39a9200146998d3707960f3c69a835b04720cc210dc371287d068e00281a31bae37841828d7e8347364c18183071b05030e1ac8fda810f097479e40658d323722004cdd30e46374c002867d0012197432b81a2801300246e9884d088e19f404380651b62016c19580050186369c46188c1118e203c87287db085a0acc10d8de28567016c0028e310ed615ec8828dd9043700c410290b5012d030e426867d0012021c3ac8064810f001412182491ba90196004867d088e374c426870f000a021c6ef8df30d06016c0324087801219f42238dd3000a19fc061805b043e021c40c88c12582068e38c8ddc818721346d840878cfe019610f8819118209b2004c017018619f42238dd3109a1c3c1b280051a7a34d46a28d331a4e10b40f286830cba08f413692e11186230469d90a1101e20643ee8d2b00ee236406480bd034600240008065040a021c69783db2382352419c821b05661064158911f02e61c6423b8d430c924fc435f804d1a71106667087a70de610648c9885b0e56213a19cc3db0012079419c82e70ebe1aec35c8ffc83470014699823d0d0609b4461880f11b202f446288911182206469e821f065638c46a491651a5e10b42f5876f0c2a18b429b81a30b2e139c1d482dd275523660028d331a52080c38c8d42818719f42238dd3109a1c3c2f885eb0186149a3eec2b700c243e2061c005078e17ac1e5806b23c610b41378d9903b636c46d780650186197411e82b121f119f63ee8dc4888f1f746e28dd30cfa10b4223467da2ee19f42b486918d22127c2488d388d23361c69e467d865e19f424f8690909b374c387884c9197560446c484d84b654244268f40911b00146d7436186c21aba3f6d201240e230a3eec71f1ba51ef631c87668e4b0f2c1e7875106b6438a389c11920e61aae1e081c48d430df447c46798aa6171c2b8464f839215cc2ba804d0cee13ec22c4647a182414c9a1463f88de47622fdc1f5052d167e2cf8b4906fe2d122cfc385071630622becd0919ae54ec68f443f87aa54f221ec3951e6910ee2da92f887630e24aa541e98b0a3e4a07dc1e30cd200fc3704017a246005c31f864f08421f744e140178762005c2d8944d002e16c407d81410e4903ee00b86150c7e193c446874f0d561a842fd861103d203ea21cc85b254903ee07d80170b6210ec4ad894d07aa4a9433c885a81f7246400bc43d0f7a005c07d843d14ca17dc48988a920aa423c50d8439087e232a21ec01701f617fc21e861b0c3e17d4296857d14a110f607d89030d4103eeaa4891d0c8e26041c5950d01f610ec21e852d0a6a29dc290859f0c1e26d41438a988c8f1a8438986ab2a16187c296861321260324350891d01f610ec307852501be1fb4299857d0c8d2476aa489470d42) (ReplayFast.packedGroup 6 0x26ec15081fb0e9e1cec7b58f17083e1c8c387871f10c23e941668fb90fd2037c082849f05e10a864dd89d50c8219440f5874f0e763d620bcc015004607fc1f483f1037e0374320801d0ca207ac15081791cda22e4057874f267105e60f581ed1e8e090c0bc8f5285430054011803703fe0fa41f881bf01ba07b421382a104764ed2213c64103da007432881eb0d4e08f4aae88b903563d943a7877f1ed50a861d586490c82005400e86510e9e4ce405786b71cf507fe01b86490c8207b400e865103e207ac0e281ff05c6103404d8daf1b6208ec69881a5117107fe01b81df0052192432081ed03de19440f881eb137e26e4206809b0f1a36bc6d889d52566374c00488610e321c3c38f84790fd2371c1668dc50cc6037c1788104806f19040f6801503de007432881f103d600da0efc64103da00540f7801d0ca207c40f591b5006f10241f1839907220f44055878d1b5e36c4698874f0476372c4dd873b13a900a60ff802915320f8c171402983fe0a840e59471006e00a40648015003a077c76f94db01fa03947388427152202b20efc1ff0542077c01b4427819e14fc50241df839651c406481eb04de3ab438d8723084e077a150c0c912420a82213c0fd1d090a8601b80cf0192109c94b861320c20b8401b80cf01920a8426d81c3038e0f1c89b84398a864372213c1ed1342424c84b89b1038e26541e3917b25ce527c4d3875124cd07fe01b80cf0052109c064864903da194420690a708720b540ff89a1038e0f1c8bd92e70ece527a0ffd093088e2a2452681ff2565111e22381c7078e07c4986839b12c24b9c1438a54888f0f5c1fc841703ff216c20681fe887303240f681ef1306425c20389bf153e4c1a150c96b14f64c2c52641df9db60a447754103a6b2107a01bc029084e26dc01b8393072e27644f083d50206077c8538987087207fe0f681ef28bd077e0148427136e00dc1cb89e1072627641ea89d707ee105c42d905103be4a5ca9d89ea83bf275c9a189868207103c206898713ae0394aa540378052040c4eb8037081e261ca3880e51dbd00de0f680291ebe07ac7a48db3084e26dc32081f106560d6c1ac907f006e20344078819118646047b991c108f21ad40ef8f78806f00dc10181ff21c23dec17c866705423dfa081c42705ae26da07fc35b0c9219443b3402980520d9406481ed03e203fc97a898702060d6c204840d13c2275c323909313e9040e014836501fe192432887670ea207b40f892f5130e059c893940913ad03fe0148951019203fc1c289d907c2071a07fc95107162782014c365084e03240f681ef03e207ac067927317520d6c1ac80ff0052111c1488daf0205111e06481ef03e2371c081c3d10a16111a014c1eb0192005400e80ad238200a437782911cfa040c7d0872113811bbe0f58e6d02063d3c39094e10dde3d4a4e0d4e11f6e1bbe24689c0888f25ac1f483e314420df452640ffa4e6111c07f8015003a02b406490930a5a032432686411dfa1bba07fc42724e607b407f8447020603240f58e5f1cda39bc69887090e2a39fc73d865d25924b840e18e731cea159428e4bad87e241fa223c71b0e323ea207fc0c9002a00740f580df01fe03f45d686c3184a02b405584470e363d3a612c71b1d592eb600a801d03d62eb405595531cd92eb600a801d03d62eb41488e6d1e9e02b413984c723a52eb600a801d1cfa3e840568273098e3edc3c28fac97530f0454cc0c9038d111e0f684790d6a111c7b48fb71f4219743ee87111f7d111e38d87091ec63e7c2238fa2952307b40f881c3038e06741e08358884f03240f68015003a07ac11b842715224eba543c40907c641fa213c42703da07ac5438f4927ba0a4438a8f7a950f03248bd93a528162dda213c237002a0074543898715322d140558951011634c421393a516ed109e204842720fd2dde11b83aa968b07b40f783950732276417189e1081a0fe41ea8417153f517c42d4a99846e03240f68015003a07acaaa8a91a2f602aa543c23703da005400e81f103d6057caaa92f50155057e20792970c9207b432881f1150e057c3b38362950f08dc00a801d015625440458d3120fe109ca8c4a838046007400a81ef0ef529fe3ac8b0e94ef183c23292da94df4afc0e84a699f023ddc3bc8f7894cb4e5414c4a5f87f24d749b54a598b66294629a861e94931b3c4d24a2d90ca508250dc53325d1284629a9550940f14cc2fa943693f310444a641cd828607324f9c5b7029a101ca6b49e7a76e07224efc5b70c35276e104953e936b0f8c0e389b50389274e30989c783ba4f1c34849c38bb6074a4dad1a9126247da4d7c60126d526961ec921d083926661f890809303102ca39496f88ca547a4b2c3fb0f99256e0cd87ff08352536306912f002e076a4a3c38b07b223e249cc3fb25f119561a8933c814b00c411d805b259e087a04fc0a5013e00aa0d1cdaf0caa196c0d18f4a86af08dc1208356926302f4024801692570774490c3c1038d24763a594272709246630683f1038a071c950912f03b602f400b49139f4e3bc40808e828a0b181c481444f889e03642824903880e414447d92c30f5e037c378924a91bb18248f3469d8d3a0b1418d822e8133196c33f84f11e75005e00b809891b3005c9ab48cb802e539a462c01726e90a0e00b8282909b005ca744817802e))) (q (q (ReplayFast.packedGroup 6 0x475a0d1c64903da19443b3835e833b005401180dd03d61a2c27f819d037e11342b885ef20fe103c0d1419d8046005498e80dc82bf3acc1818eb681ff007401b81ed03e2026c00a80ad25ea01ec0af9197033a059c0ef840d01fd077e0f587330d16190400a947103be08fc072899b134e16cc0ff89aa847f190400a8a01141616cc50781ff8af213fc22c415f8136005400e80ad006e01ec0f681f106b20be4822815e83bf3b7c1818eda813701ec3998037005a07b40f881eb01360d64893835f081e544c3a8830503fe057e204815f0e760f6c0ef8a6083ff26341229166813707ac01681ed006e09dc03d823700520074195809b1d663ad475b8e5d0cce0c0c0188205101a205440c87db230208fc75d8ec7096a470475f84792569026e016803703d607b413b80150046037435a81eb03da09dc324801d03e21c8416b870d01360d6c207947109b64d52058c7771f05026e32686490c8219448e0838e80f700dc0168029065601ec04d840f081a02c20d1c949135502c6a3883c1046e005401181ff0ada15bc191847905e209cc16690bf01623b0406e854d06aa132a058c479059a01840d184cb0e220a8405842cd83da0b321aac56f0c8200543288023217e01840d18ec101ba448c3a786e32475068e32481eb0d06087c40c88c10d5e09b40d142f183da07ac17843238c82194419183050dcd0c8e00a801d084202b2182c1ed03d609dc180c7150e3e48fa178c6b504ed0b367af8f650f0a3d9a150c65d0fba3df43c28fae816307ac05841ff8c8219440f881eb06461dc204dc07b03da00dc0f8835b0c82194404d878d0dcd026e320801503de00740f880230ef60f441f8913480f7005401180291d8a03740ff8023002a00dc00e80291d8a232c6e58a871efe01ec04d840d28e23bbc122837f299e2652122c98d01ca27ea04dc07b0046005400e88cb1b962a1c0f58f591efe07b40f781f106b20f440a181bf1e260c044ec8a17145e26341fc942127ea216c2ed920280f7008c00a801d1196372c54381eb1eb23dfc0f681ef03e2103c97a83d1037e3c4c1808a170716255a01bc02d046e00a432081ed002a1944011832b07260e6c01b80dd013601ec3a78f6b04e209bc7dc8e810d06016c10f8819118208dc0f68f6b0d0607ac7ac865d0a861abc24f8fa480f70054011832b005200b41c98397073600dc06e878d048a0a849738543003a192423b836504e201ec4f28a1f148a29ac1ed905c854349a42b681fe848b005401180dd03fe005401192690ada037429f8271089a007445c84d281370054011832b005200b41c9839b006e0374399809b03ff0fc4a024179823e06fc0cd823520fe217c1f98416813700b41c9839b01361ccc00a8023065600a41cb803701ba0d9411b81ef02be05e450b8a2f083e217c43182351106091408f81bf26ca287c22682a1059a174c2e48a2903fe2892166cdc304e244ac83c8fb2854316c42de85710aa62892122c733002a00740f58245143e02342e29503015a39b4730803b259a044440981258fe20492122c44d253a15e451285d3145207fe2fb953482f30e4c1cd809b0e660e5c1b2823703d60cac1ed873b14c205e413881df03fe41fc0df8245229e3c247a981830ee63c941aa8f5a848b139c0f681f9060e39847858f1100b602343418a73043e113440d92df1e1d07fe6988dc5011a1dfc82e8a731b86172454a41df881e10344d893df142505e61cd801d117100de849803682bf276439d89f4806f1904328874f1d8a026c0af8037011209bc72e415f83da3ad40f58eb3046e0c1c757827104de3b0472e86830efe016c046821f1d7e206c2b58f191d71026e4ab873b12f900de0f68eb503d63acc11b827104de3b0472e865d0d06016c82f402d805200b404d8365136e00540f7801d004600dc0af82e3130e10345a289510156022c5bb8d310ef5026e4db81ed002a00740f5802302f2037404d93dd2aaa1c84150409b936e07b400e81eb275e09143f089e120ca0dec4ec402d805207bc0f881df0136354401689bf08120f441f283e103fd00b6014802d01363adc0ef841505c610346a8801503de0074011877b13760df48bd894e8137077c01686490c8207b400a81ef003a19440f881eb00460b346d98f49150e0b8c206809b06b61dec0df83f113763c3418391351efd0b360ef802d048a26fc00e82e3059a1f8483282f0859b07c40f6840d06b6449c16683e905e30dfc4dd42cd8ea2103483f878d13aa499c6e9800913921c8c38f85990b461342122c1ed002a07c40f5840907c610bc90a835920fe19cc6d78db1001234c423c82450609077e016802903da00540f881eb02f2077c20483e3242a0d6483f8673275e36ca0efc015004603740f6801d03e207ac171840d224e0d6c0ef8f49275e0d5c0578f530a9a0a8643b87152475077e00a864103da00740f581df275e08e412387e10ce606847b3906524d23d9438f91350f063f2a0efc1ed03d64f7438f8f8282f307b40f58eb31d6a08e475b402d805207b400a801d03d605e47598eb503be08f411d8ec11cba12e443b87210e2a3aec75c8ebd005a3b0a0efc1792126077c4dc840d005205e46a88a83005205e40ffc9bb13aa1904328874f0e763b120bcc1df06ca00a432081ed03de19440f5803703fe0f040df83f107d205e44df89b913aa) (ReplayFast.packedGroup 6 0x474412d8f31035e2d2c7a08059094e0b0c4898fe889671a0c33f8f6d1f8a01f412d9110895b1e042598fba82433c547d9803b1d061e047dd84a100ba04847c0824b10e63682090c7811f763c547d9803b1d0604841a8cf5b00a63fb43e4412186ca0174340845b031e12840178dcd0cba092404b87d90fae3f3440790e5085a081495b863505f204ec3cf8f6d04b60d441d1403b9f661e047dd8f150fe63d6c4e084ad1f321e147c08fcd04de2684216887510f221f43f787f7104200ec798819f239a0ea47b6832b047a460201dc03b0222019c0c3857f236e0cac1d182f9024126863c08fbb0d02011c31a8ed11e6112b67d987811f76011c25689a09383011c3c08fbb08f212247cc89a180e2272405747f38f023eec7d989c1016a1f263bf8fc88f7f4b9c831409381263f123c0c71f1f991cd62b48f15259a3f22353c5690f023f2229ec51f1de1110e28a8fa6863f14547e243118f7e3e3211fc67f046e124490088c32142196c11f8fe300663d6c1328e8283cb08dc22181e51f921b7c863831f06223e04a0b845d84963a0a0f2c67f0cb610c439a888503ca354c7b644439fe2402c7e483190f023e021e6c4eb0cfe124432d84430d7221a443690e511a22334448845d0dee1b4429b84050bee10ea01ed20d1f8a3e0412e82471eb601141a18fc1096613042638f8d1f4e13ac3c08fc91fe23cdc18f83111e2a505c01e828d079a42744d044b38f0a3eca18bc06f008a095a0a9cf8d0cb610c47d982370d4e11e46e787850efe3f347c08fc9016a3d6c0f1803f047a3db44f58ef113ca12cc84f91ab1fae3e9c798832b062e017c0c081a51e2a1efc478811110d221b443885b50f921fcc44881530a79279635389e493d743f435189e58e46132a4ebc7231f99272613789c18f0a3e02408c9311e291b562aa85288cc717dc39d90eb211d13be1f887a4840713bc331820310221b524ddc37f08251636301858c8d430f54350409d800a02724d8c5ff2459112e01e844a9357092c8b949a18cae0d224c6c36b2a9d24663008f428ce7010c33948dd8b8e2372165c1a31231098613082ca899312142644987800a376a4b7c0051bc925ae1ed947492a30db4a28494f87fa3fca4a4d34127551bee30786fa92430fdc95e42838db20a0a17dc3af05f5232e1ef9308916b001479f486b819e4a2212bc00504ad0ffe1ff93a8903b154c2e4896e9037183ca1d47f1a2d61f46453877b91f654da3b8d27f0ddf00249734413916a186a0bfc5c3085105464fe898b003a009c0bf8a0b02a23cca17bd0930192068c3e886ef0826296c17b840f081a26544ff802920921dec52642f78dde1f4420983f12246285c17b88030fe2204c3b847f19466296c4ca860121a210844b042f790820bdc39984130fa228cc1739269023e1dc482489e107b60db4185477185f21f4451986ef14b60fc40f68023149a4d2429982d30dca0b744ff923f0e4626fc1d1836d20190bde1f880230f4a501417b4413a4d2047c0d183f30fa21bbc209912314520f5420e885d108212fc39986d3147e103c2068771141d1b4e1b382e72921104e1f880230826072c40d934905a61b4ca38853305ba13443f889c4903749a41f885798dc650142a1938e882715e4369853308260fc40d1864903da19440f58023269226848bf840f0ed228e438f82dd0eb23eec4e28815a0ee3db2369c3f10f2607b40f5802308264d24146917f0dca1e94889871f0e1e1c8c16e8f87269e3e8c7a78fa10cc24b644dc86f30da5104e0d1904900521f4420988138c264a322bcc1a307e60b4c208840d130e26442bc94208fe307ac0f687dda69a1c7c77947d180461ed4aa183e510d64d223bdc5330d151dc65148a5b13560f549ef471187ae297a25fc3f1097d1bbe01183f123d61ecc9c493168dcf1734aa646b788463b7a345c9af01ca1f42333c0e5020517be1c4905c8b330d941ad4579a44e216a2b8c38b06e62572285c54923d9134650289a101ca24b225cc5d509fd12d643288ee888f106c42d88fb21ee257447c8990884f1d5c93343e18baa0e562a4910c871f1d448af4359a8364f0442d435783da07c40f5839527960f049b343558bee0c9e1ec837f103a423a191d09b2a690c1630085c305e317dc30d42cd8bee4fd2150c5f7053509de2a6933a848b1d64521423f89223cea0ffca370a6a28fa0efc9430e76247a0cec1ed003a009c0f88177282605ea0afc3ed01b903feaae942b1ece08ec7a9409b83da07ac7ae8f6f047a01ee3908fbc806f419c3e6402d907649da014c015003a008c01b807b0e66232c0f6803703e2057c1ac80ff01360204016802913b2067494b92f512ae077c0ff89fb020a1fa443082e1142e0f5c1fb838b082d07fe016803701fe057c014809b01022764853819c83bf007401380df211506760f8898d261a26340f889fb048a09ec2018105283e1f920afc0ff0136020403d8733006e00a40f5840f081a544c4c6824513f6501c9a140ff80f61ccc01b8029002a07ac01180ff02be0374a1681eb005200dc03d815f013600b407f87330339068e3c68bac833b02a400e802703be06740e581770345077e011801501ba14fc054864d0c9219040f6801d004e19440f884c1096e48ec0ef81c507820d6416b8709064e422a0efc023002a037429f84c1247612dc0d190010e12)) (q (ReplayFast.packedGroup 6 0x3ecc24c8e83002606840d38f311e2a436440688191e7202147b6401380223e040078479005e3e343c08fbb09223e9c23f8f99013212647418071092a3ecc0428f6d235e02b478a801321b2203440c8f391e62165c28b908a80231e047dd802f1f1a003c24c8e83092a04847d9400f805e3e343c08fbb00223a0c01e8fa7001e1f6485090af0139003e0228f810f0200bc0088039007a133c7d38f8d1d0600cc0078fbb0cb60ab44d58ef11e62014c02d8f6d03da1a8c1618231007609547e28f5b0cfe08fc27686af1d8e230c498880f21b23c52029c781007200bc008803d099e134c74180451f023e347dd89ab1e62165c019800f1f4e0ab477880971b3606040c68ec7033a2042022c781007200bc008803d099e3e9c7c68e830066003c7dd805300b2011446188c721421f6c96b90af157e02542738fc11d8e01e448940458f0200bc0298f8d001e48047dd403d80223a0c0178f8d0f023eec7f380111d06003c01c87811f7600bc7c6803d095e145c23284691f663bc402b88a11cce3c540c0818b23623cc201ec02f1f1a004474187811f763e6402e91cb1fa621d201dc0570a790046007802f1f1a1e047dd865b00223f044eb8fa709d60d843c08fbb0d0619fc01d8f6c802300443848fc4802300bc7c683431eb6003c3c08fbb0cb619fc3f6400f801e3f0400880451d05004601e8f6d046e1e047dd8dcf049609247c080111eb501160078fc1007a3db401c82370f023eec0178f8d00de01147ad82471f02054c25b84c703563e647d388b91d8e2e5408788691de2439416191cb0caa019c7984045801e02da01ec7811f76090c11e8e8306863d6a007c237007200bc7c687811f76196c0078f6d048608f41208e831eb63e040a98045035612dc26388b11f323e9c77884eb0992043c43a8ec721420a948a6844b06323c52007c039005e3e343c08fbb001e3d6c1248e8302a6483425b84c71f8a3e641e68fa6801f00e401e8237005e3e343c08fbb0cb6003c8888fc50cfe1ae418b82571d06012c763819109e221a4436886f21ca234446683490da20a340f28086807b1e047dd8f81007a1172007c2370f023eec0178f8d1b9e0064007807500de01f47788e831f32092c7c08f5502320a9414e8ec70d3a024c0c841199eaa0824106830f0c7218ec15f822f05160c6a008c675054e49341058011001e0c5418788e5057e190c145831b045901e60178f8d0f023eec133804924123c5201cc0391d0600bc7c687811f763f4c03c40998f023eec33f831e80f300e474187811f7600bc7c6887511a601e411b824b048609243548f811eda3d6c0438dcf1e823f5c15882c505460c547e292490dee1ae47e0405980b601647b691d11e61021e9418f9880a71e040298fba80f3230c3ec802f1f1a1e047dd865b0d5e1a0433f8f991f8a00bc7c680391d0600cc3c08fbb0a3e3bc415684428073021c3c08fbb00f23db40178f8d241a486c7e28ec70072026404ecfc10e323f32043c7811f7608dc04e8f5b048e3e040438c0f1f65021e03c8f6d0f023eec04e8f5b048e3e041308f15010e3e64340802f1f1a219c43490e50c6a3cc40cf87c2813b01e412c8f6c810f01e47b690630af61a8c9c6806f03da00bc7c687811f76196c12e921b21fa46ac7a08ef10656493c0428fb3013a3c5443388710f96021c0228f5b21b23e0484f8f3100be23c2043c06f03da021c0158167016b0bcc92f409d80863a7c01581190b51021690d825d1e82493c16091ab06561a8c87e8ef120c615ec03781ed0f023eec3d385971e2a3cc4088805f22ee3e048bc818505e6055401587f5008a203c86c8f5a80f302147ad87811f7602741208f81016a3f248bb8078816f0d0c7e0409d810a3d6c04e8f9904ca536204ec02f1f1a1e048ff8fba810b1e047dd8683005e3e3411e808511864802049c0b71f890216850802f062100ee9068fc4805f00bc3c08fba805f00bc2b78fc9007601e63bf8fb2807715ac017c03b005e3e043c086a71f7500be3c08fbb005e014e34084b31f3100be01d87811f763c546e780851eda096c1078e83031e00bc7ad80530cf63d5404e82571da608347cc807500f23b1c14e848d1de23cc434e80fd0306024a0c7c0851eda08743c08fbb0076096c1078e8304923c540c781a90fe908760428f6d04b600ec1078e830f023eec1248f1504da230c0d4c80f0351083e02384c103563cf20c7c47904b612347cc91d12356418c8cc8f30810b02147ad87811f7608f40c7865d1e2a083c7e492cd101e230c357420f8ad200ea0c7c0851eb600ec0c78e83024309bc090418f8f023eec11e821300b6123424f8f991f4e1454107880d1032063c10e420f8e6a00ea0d4d2cd0ad23f220c7c5170b59021601d87811f76373c131808508f215740908e83091a127c7cc81a90a263e9a090c479181d021601d87811f7602141218120810b014c33d8263041a083c45a84231da63b1c7f68fc900761e047dd8f15010a048674184c122ed021632c812111920212090c18103060ea41a68f3080771e047dd8fb3095a3e041a887811f7604847cc84ad1f0212cc7d9803b1d063c540178dcd0cba09240c78f6d00b61c143cf87d90fae050c4078819035e081410f82f906560e942168fcc831f1e047dd803b1d06092432e81211f3212b47c084b31e2a3ecc0c784a1005e) (q (ReplayFast.packedGroup 6 0x285a02dc3fd24c229341ef827b1ba637442fb81eb05ce0efc4278ffd101223b436189af0f32265439986130a8648ec26d91371e2d014e1ef81eb1eba374476481c705220fa43cd90ed142d004602e807900ea00e400882dd05a607ac7ae81ed1ede374c1ec85f7002a007482483ed20fe0fcc20e89a510c21b0c3f480530192016c1a2809b047600c40558fa9020a14cc06f8a39252a134202dc9c50a66543a018c1ed1ede085404d89cd1409004603c805d07b217dc03a8011007200a4018806507ea10744d2885b10ba23ec02d406583d63d740f68015003a26f44ee81f5068a285483280aa80b71b0c0f68f6f07b200540f5802300fa0374032805b066a545a032c029136e026c0328fa880fb07ac7ae81ed002a00747648291136e0dbc1a28f83015606940e1403185ae00e4014807503d601e402e8f5d03da3dbc6e98dd107b217dc03e808500620d9404989fb142a0fdc13d90c1065a43ba049c01503de00740f881eb00460fa440b832507e65302018c237083e3e0c431826f04e2220c7428fbd00621a0c32e8205101e230c13680878a6a5512042d12313b101f616b8039005201d40f5807900ba3d742fb807d2462107a03ec367060653544fe407980ea004401c8a5b00f227bc8918029145228fc1fa836705ce4c1c42e807d139e0b5c5078dd128f501f60f5949480f3004403a82dd139e07b400a801d03d60d1485680aa80eb004400987ba80cb14d4994800903fe43dc9738a6a80bb00e40098011153601e402e807d1f5214cc29a8065151229cc3808a7700ea4a5ca38407d8072004c04d89d505ba00a403a40799536298438f87190e4601e454a807d0a6614d4544932914e501f62da81ed03d654e49a78f9d06ca0dcc1bf838b13aa53845218a2f12fa06841ab40798e461c64387871f03da07ac1fd80651ec63e847a78fa3269e275416b82dd142627d415b82910fd65082032c5330a6a2a249e88a728023004c00880650b8e017203ac6490ca21da4122800e80bb1924328805c80cb455c32486510e4618b4304805d952a1d9c013c757001d00468f9807507b2019400880270b8e017420789730c9207b432881f10ece166482e405d92e60f644ae90a721ee255448385710969009e2e3806500ea16c4008930b007219240f6865103e2455c1fd8767001e1d6403c8a3b22460234207835b23c20172008c06500ea004489185c712ae54ec4b9401180ca005400e80110ba602b2008c065007216c403a83d90022009c03e83f900bb0f641c5895b1ce2047c3f1805d263e00a41d2407d8b8e269a013cd31003a009c2bd81771cca053c0a6899100520e2c824904702f20172008c3d90116023403e898313360b5c16e838b0aa200444c58029134e0fdc223407d87b24d6c03cc5d30b8e29aa03ac06512c200e403a80790aa200448868a55050e265203cc961002a00740568a45011a171473c407592c200e43248015003a174c2e380ad148a11dc0468e7522ae152438f8e77090a39ea032c5d500c9019e88e953680cb13fc09b805d802a008c0e2815f0385016e6e88f5d051e3f0a02cc143282901166b4907e807300e416f891705c224541f19123123e07d40228423085a25bc83f404580720b7c48b82e1122a0b6448d9123123e07d41f181ed008a248c5438409066210bc38f8986808b07b40f5821506d23f3a01cc0130072246c16982d7122a245c89186410ca207ac48f874f03be07d47ac4039924e0ac401c82e300722454022890f0026250c1fb81ed07da016c49a92971246085402c405b87b2518420e403985ba0fdc009894300b61b0c891803880b7004c4a183f707b2107442e9055122e48f4496854309b609dc281800925ce24d4301892d0a86136c009894307b20fdc20e885b11f601144878649003a1ebc37891d700b624f488684a900123c6c23b405b8026250c1ec841d10b623ec3d6885d20aa532c02bc7752a9101161fb801312860f64484801503c2008c0dc80450192015c48b80dd04f61074490885b10ba1b1c82888fb109e20ac82a86cb0526181c92987ad0dea1414a2083370e5624f4089863729960bfc3ef40578ca2190432682b10c92072ca5081ed03d60b7448a87dd05ba24541f681ed00ae0adc02cd3b303da005400e81eb00b1015e48a81ed002a00740f5805700b303fc21080aa80af1c3438f8fc6808b0fdc022892d0bf2015c48b80530d86269202bc6cf228200e2029c1ef03d60fb4157404587ee071c1f493fd007341a448f40338bee2692009d23305ee00cc16b891b05c2249c16e89170072248c022890f07ee07b4a10885b20a223eca20930302861d441af839b0025011617b8927123600e4491840f034500e61eb82f706e61d64477885b11f6545c01c403da4424c0a01dc5530b8e16a201cd233127900ce17b891503da005400e81eb208a02ac07f871f0689004e1b2801305ee249c49e890f12160b741fc86010b86245c1eb935b082624d42fa860f251a24b2009c2dd0026448c1d2402f87b217dc2e1914a80270e4c014891f1286249c49e8355121d00462e6915c801f00bc7c687811f76003c23c847f0922126424a8f991f4e3a0c7d98011010a019440a40118f023eec0178f8d001e126474184911f4e11fc7cc801100ca3d6a008c0111f02003c23c802f1f1a1e047dd84911f4e11fc7cc8099092a) (ReplayFast.packedGroup 6 0x51da048c4310866024435684a5063e1e2a164d0970f6e3ffc4bd82c9205d109601b842b06ae09b492c9123088e12a42dc843708661d5c2128587080e224c4a5898f11be0e1492a44a9933a0a1c4b34447a12e09b421884470f6e3ffc1648f8e888f29d44d98407084910ae0d680378a1600dc13684370866291c52b85b90c061d5c2c3889311be10ac4cb91231432111c1f98401059628d453191710e76258c22ec3850f0d111e01b850b14ae09b42128a468857142c01b8a570c0610dc219826d148e16e43ab858721320d96480930286af142c3018607035a26a21a4c437086610d43018757112d0d0e3a8803a863f21644734269886e10cc18f4037806e0d0c1c5837f2246256201bc269006e09b41fd85d5084a436c2a78a7d22b247148bd867711750d0e1348037068625b42a783fb23da10944ba4343869209a401b826d068647b42e3854f06ae24ba1a1c34322ae448c13485c5082a09b4513873b0856047c0e283c3078224dc1ab834511c618940a1875106ca076c1ae836324f61172215c34307f609a42e283d908ee24da1a4c34904d2153c22387b307f610aa23bc08d12b5111e2a782690c6218244528477152d0d2601b9233151509a6136803714ce0d244ce860d24ba16c41988268869309b422383490baa259a223c26d006e111a23bc5b9066100ee304803a88bb26a43238a0c88a31604981420989b6182c18980f924960824381951d0b3a112e00485f2888f13fc533435783020d5a221c4590cf10d5e2e28356806f152401b90da885747b454b84258b720cb2211c5b90b8a25d21e7c3ed208e034c0e280d703c10d5e2188433011a39e47c483571f250efe3d9862e86d3050c08f86ab03b50d8639d837f0bf21b6a130c60710a100de2d88261077e171c1b0835b006e103c1b4403786860fec1659123152e289c2fc8037211d0f361958038877f16c42e783610c1a41841b4c76b001e0d96198875914790d8619889a884c3181c2d885d50b8e0d6c130838b06be48cc54b435f837210dc21a85f924da0aca1adc33112e90d5e023835180e202b21a6c6c30e6613ba1a4c5b104da0984134c5c714d90986302826104d2548a1a2c38b25fe1ffc9e4415d824e05721a1c5bd06610ce6228929c866b09c413784d286630fec19640398ed600e2196c43708660cb2197d42523d10cb63ab91e90c06509218fc241112a162218cd23d0d9e0c5e47a888b09f10c563619322862318348a1430f8c1a18c2181c6c309dd0bde21b84330ec2163a176c465231a4ef2162c14120ad0b0e1c79302855f10cc2de8267055d0b0606a80d900e200aa159c3d925490abe0dc8437086a18142de883f112a0982156c6c326750aae828880910b62414952877d24550a9e2c09266854706e421b843510a220fc47688ff27321dd4981429d886e10d42f2886525650a3e0fa824c85070f649cc8777254909b62e9954c84cf08fc84c89012a6d0996282885a84c310dc219814d0b11096630891bc84af022c1c0819a84ab0e2c0cb90090f0d029619d80a484973b9c85d800e8493170ca864247a70a1d2c9a8402d87f609ec1eb802c848b531c69142438bf21682120c435086e20fa11fc5dd0bb61d5c2c34065889a175c09b926f00ca48442ab8555012a035404f86b109a508f61b9837906da2dd211dc07711f908e697384c2846318340b781da845f0fec1ec95490bee106c3be8783223a545a00bc61309b6043c11683cb078e076c00b81c4845b1c4c2f9421d87c62602107c5f50b4108361f894f4841717dc176861a841315048a24205a24633420ffc02b01a6071a0f8c0b3273907be305854123a907b60348941220d07ae33886bd00e9004600889d283cb0044498409f8022027a0f0c01113f1077e008894c836b00444e341ad802226d200bc011002d06a600881ac834f004446c41a3802223120d0c01105050676008884c832300443af418f80221d220b7c01102dd0576008815c82f300443a1415f80221c920aac0110df5054e00886d882a3004435f413980221aea090c01127210466008869a821f004434c40ed802203b205bc0110d2102be0088652813b0044314409b802204e204cc0110c41025e0088500812b00441e7409380220ce2042c011065d01f6008867c80f30044159407580220aaa015c0110055019613b85ed286101760fa924480a70f54a8740458b7e552201ec405036900e63ad800e8063170c85e4029a1a2414c820402387be48f4367916e803b180452f40158e764fd2009c8fb20a2181c01e81d08023008c00882df002610ac212871920fe17c400482772691004e01c801105be00a400980530ca2190432682d90c92528402e82e103da0f8c0229157002a03949e78990802b1944320864d0c9252840f68015003a07ac4fe8a0f02a20d140188a77015d01160f681eb1dba3b6c02282390d6d017616f82e105b227544dc8983037226dc13d83df01ca00a46b489bd07c641fc2119343129e3b7a029c01105be0b8401c86490ca200a402989bd0ed2016e3ac800e80a70044170840b03da00541f193db20fe17ac4468db103b608ec7688d308023004403c8075007207b400e81eb1ede3d7402989bf068a026c11e8fa91f7a14cc38a887724762932029c0750022017403c85f700720b5c16e89ff13c200a413d8a3307fa014c064805b2246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f42ff834d14c625fc2798a8b0bea13ea279c3fb09e6047c0a08a310f9a0df442d885f10c623ec11a88832a2e065c30f875102861dc44d989451dea14d42e48a7489e74d8c377434d895a03f4934834d28020fec2ff8431086e10d428f85290bea185c45388a910a2222427986c309de15bc2b68e128a5325b430f88b309da21943e68a228a3f0fec08f878d0a3e25b42a984ed14460df43e6885b10be23ec11a9517032e1d440a1860f1e3616bc27184710109147e2fa8533121a17fc27dc38b03690d362569269023e03f42ff896309f6293c1a684ed14320ef61c2830a869b14cc494430b8bea10c421b84350c2e229c4548851108222241d983bd09e60d3418544fba4d20fc42188425280912b6256813724d2485453144ad882a06a4256813724d200dc2e593b8895b411454b40fd835203f21b2c26d13590ace1ff884906c903f601b8a8f01fa0acc2568979070a147a256c0fd006e496427684ad14b90ace01b8a9d006e2a3c07e82b324b225e41c682e113a10ace01b8a8f01fa297415989ad0c2213ec28fd123145513ee01b837d06ce25e48308a4085670f641fd82b301be4d7496142b3806e2a3c159835f90b64aca159c60703720fec21b843511f621443d79419066103f601b84fb135a181c07e8a5d0a3e2a7415983d906be216ca178a8520a21bc496180df26e5147e25f84310a2f49a4212c56d084903f601b80fd24b225e228ac76500f103f690a803709f626b408f8515127e06e4303824110064b0c21a843710a21fe40cd8887006e10c428980fd020213d45424515806e047c27d89ad0c0e05045159037148210c4219851306622a743c6860f1e36138c042817508e246f42b58f848a274b9c26d85430f1e002413b80950b92113494344fb806e184428a84fb21260fec20a8513023e184401b8a9d07b2106c42d885d10be23ec82a8235028204dc5158979032e050c28b90cd0ea251943d64517806e2a74218856d0ad61eec39d903089f710542898431252e13ec28b8141026e15ac1d28f708a2f00dc20a93b889f700dc2899297148210c421985171f263e243c68037252e29043088759001e166c2b785a309f613bc0ec86e50419145e2b5843108663e142ca805a834f184421884330906102cab080bd03b6069c0268f890b2e3e12289c611006e144c28ac32d14b9144e20a803724d21eec28a851312f114562e58fb48a2710540c09333252e1f8c1d2450da08a25e2280c5c922bd13f638e942709dd13b60a0891d0e3913ae09b871c89a31844241840b212649a4267c1e503b5111e2e485748847448c5134317886e10d40dc860104650b26a4c923c84db184419641318ab605ac09841c18a6a128c30f887f115506a60d482c9208a0704198813724b20c5c2fe8447084624449f5826d1249111e2fe8331086210d42238a4f0a66185c86488a913c622241f6926509e9111e2fe843708660bc40da88a71152224c82a94b50eee532a18bd259026e07041988037127e2a1401b8a5d088e0c5c36790ad13e112b61bf8a2a862f10c421a8317290d111e01b80c9019e07241f689f084db180c21b843304d907064a28a8b026e00dc54e85f50bfa14cc2188435088e1864454888909ea033c4fb83ed0381111e01b8a9d0bea17f42998431086a03242564331806e17dc2fc8a84863310c421a89890632268a164c1a9088e133c2fe82c9066206e421a84370bee08ca198d2590662298a164c2c9136604e6210948d078204e2164c4cf0bee0b22267c03724b20cc452e44c9a706075a25ac41101da075a1add26921264a841ad4447a08a06a21adc0d502b906a60d4803712f20b242fa896d0bee25fc223878d0af60d6c10e8962888f252c164843304cd108e21b8435037208ca0dac437086a186c22388a7076621420d4c423029e05340da81a90662050c4cb8a350967103c88b43238bee0c8c847442b885614a2223c437086a104c1dc823283530f8c0e2813f023e050c0a683e3082a053c2fe81a9231e24444c991232232425c4c780c90966268c06a802b096a186c2fb8447136512d621b8433114e22ac4498235296a095c3a88985072e49f2259c431086a17d429984ad8c36235c27a41a9835201dc21884331f0a15ac7c944258ade3e22211c1b5084610cc21b85fd0b124264455861b0bee109425689b30692298a256c433086e17f42c490991156186c2fa844707e217f421984370b124264455861b0bea224c46f84a5149e448c50c940509531ccc22ec75708b912961f88340888f268caa189968857155c0874425836a17f421984370b12426445592290c35108e21984370bfa162444d880b28810bde04281c284d3047c09f812f032e050c0a841b58c0600dc21981b5135a06e40a6826704d106d601b912314560bdc52081b5153a0d5e1f88011881e004217bc60308021d840a782f706d60b9c42541b5806e448c515834914ba2634520840f06fa0fec0da904913e2180c21b8433260e216c44994330b110d261f18341881600420dac037150a06d449f432fa0ea48f20dac613006e448c515832d14ba4cbc4c689f114820fb420781b4865b0f8c20581b4863f08541a042c986920ee4196426d88021d8419740918a1a158201bc50b04da10c401b835707c610945369259224625d42118a27070a0b2454b873b09fa28f404889cb0f72) (ReplayFast.packedGroup 6 0x1d447ec822b04520674049818f0d860ca40f9944a85eb1edc18e42afa0ca2acc3038407055e2c5c95983d90436216c42e8b0d20a223ec82a840d05de51043d681430ea20d8c11491412a0e06a4592923d05870b4c57142af82824852155c2ef1ff50a9e1538b2d0f1a101c16c8b170556107ca10837315c60b1c58642ab87d2216c47d9225161a0b5c17791410282091a153c0070bee0ac4303840712660b6458b89a527ea4acc32f885b11f61eb43d78727237d098608d84072536535c97c826116190a8e1ce839115664aec586407b96020e1439d879311fe200c42e88a926065104a3483050ea2050c58b8b2b0812485403d842d06ba3dfc17a856d0cd629a203dcfcb0ada3ed4319877900f50a7640188ff26065104130c75103d7050c29141e58b620a720e0c751053906461f28190837f154ca4740fd8eea1e6201bc46509b614fc9dd4007800e00dc07e85b1086609840df89ad03821e341f89279247e227c2108741145625e41c285bd0b8a2a3c53885530c2213442f981eb08d609648098173074907060038037153a06fc4d680fd0b62070454787570b7a180c4bc842124b204dc1e183c107da0fa48bd8a5d26de27c4515922b03ca1cec47f8a8520aa1e720e0c007006e06fc4d6826101fa16c4308834d065a2974a4d89790b8a0e2c538949b0c220cb42a9912303824a5c2238573074a44cc80f41bf800e00dc07e8607080e06fc4bc82af153a496452e82a307b20cc415581d1054e01943778a8e855f001c01b850d037f0984003803701fa16c42de8a8f0aa606fc52e82af153a227c5159469291e216a157c007006e06fc52e80fd0b8a29c4303826108620a8c99f8330837f00dc003818107c60abc0df8a9c855f00dc003826101fa227c51592790e8248fc2de8a8f0aa6171453885b1013251e4520876522bd0986003803704c20b0c5474261806e001c1b289ad04c22a74157850c858700dc0038261153a13b4515855306ca26b41f8878d01fa16c49509119084225e42e28a71058624044248f1b0c1e1194271915f237a00ac3a8817507fe2902161c007006e03f41308a9d07e210844bc85c514e2154c1b289ad0b620b0a1b2c037000e098454e83f101fa16c421089790b7a1714547824114e10d36003803701fa16c43a887591dea05cc5204261800e00dc07e87930f7649644bc85bd151e0d9401b87930f7649641f181bf806e001c07e89790866448c0e381c5145606fc1a6833104c2477a1a6c037000e03f44bc85c514e216f453b8a8e84c306e421b843504c10cce2058611099e120a0f2d48d01aa06a40bc84c8837f06fc0f280b700ee01ac794818b1ce90c660df813f036a079405b807704b10c5e83786d28617154c53b84db28620794869429d8bd23f420d4c0d501b200aa0d3c4712a3d001e00380fd0b6217fc0d381a90b7e170c53a897f026e4d8c54585f524b2298c8ac91c50aa610dc21a9123215a28c4899915306fe456c4d981b924da4a920d4d04501fa170c2df8007034e16c44b381a9129609060e09268835303f42df85c312ce154c2ff85b10372101ca00896d0bea090447f81a8834f069c2e185b5208a25d20d3c5b5152d048e0b8809d010a0ce2003c0fd034e16d400340658a9a0192005c7750f59001e2ff85f7086e10d400389a903722144453861d00160c2c53e400b8bfe17dc21a8437000e26a40dc8851107e23fc98188ed209227b43ba829a800f001c52b83e30816002c8408613002e0772005c00714ae24dc2ff85f7086e10d453e8243114e214418b83bc800f24dc1fd829d062e25d42188db50016001c89190ad026e289c4f691391af636b416681f502450c5e2188db5086636e42e08a6d094e11346de853314f90a762ff85f70539069e0d385ff0bee10dc21a8421215a45ec8ac83c107a60f1c064873325221e64476885103724b9c18c41a781fa170c0d342ed8f5a1ebc3a886f105d907063088553025e04fc0da92a3013a00ac2368258836b18442a981d903ba24ac04e83cb238506a61c787ac834f24342ff85f7086e10d40d3896d0a66090c45388511ba21c8c6de41a7834e4a5c4af85ff0bee1114296853512ce136c53b844f002f03bc00b41a78bfe17dc21b8435129606e4428883f114e23fc40182430c3a494c961896d0a5a1bc406f8ece81fb06a407e81c10bee0d340d383b3036a0c5c4a541b5876617dc308929712be06d41968962836b10042ff8437086610d411992f9036a37046dc83330b2e365a1d9c5ff0bee10dc21a82330b9637020d3c34d0bee17fc21b8435062e0ee411985f70766186c45490550f321ccc4568881086210cc25681a71222128c4ce84478aa6111a256c4311b6a15ac6e043b98bee0d342ff8437086a08cc1dc92f90ea255242fb89290c3622b44408553086210cc2518501148d0d362fb85ff0699108e457861a877b49644ba434d8c3622a482a908f084507060d484ad038225d454b80fd126e0d3453e84310866550c3718a57270a0fec51387cd07aa2184a9e88810a5a128c9938a6c869b17fc1859269023e05041de8a26861714cc49b41c1895a03f42ff834d09f613440e0894b09da263c1c2940113460c2c2998910861749a408f830a83835004279896d125e10c4219927f0382299a27dc34d01fa09b44d984fb0ee22a2a27dc0fd09e717d418b434d895a)) (q (ReplayFast.packedGroup 6 0x41441308d06853b17dc5f783d907f62694a8786c30a5a14cc29a829d17f900ce02b81fb0bfe0b2c18a83df00662e3400e8b6c80670ab45048ca50066448c64842ad880e0f7c2fb8a5f135e039448c88031002341c82a85c109b6150c3cd82ad1a010c56626864718dd0b2e02b81fb0bee2fbc1ec83fb134a543c36184ab0a5a14d414ec4db26762fda0fdc5ff180a343c65d8a5f135e0f5c8288c85114e41241078d2081a3034469282d900ae32e46018ba103f60b2c64141fb800e4d0c40388390fd2200c415840301ca448c66d83dd03722a3413d947b11960af417586f50de6425c0648109020a0a4c04681fb0a6e22444294261914e090a068c2d900ae0a741308ba316da4d0c82888a704862e6c82480d116bd0ad62fb83051152415489182b484c3015c14e826100ae0a7465d93431006414441588a7041e3484824909709b6448c64280c919ba09ec1ed868b053214d436182771a350a7659e82df05390bf68478c1c82170394201810a8597448c66d8c032686200c82a908f0bf2412468f426185960bf4828826085fb4d0c9d18c9c859717dc18288a71152414447d905526865104981908f02861d442918c908417101c0dc934301ca09ec8b3875127fd03462ff83df0bee229c476820f0416186c150879b1736151c2d880d0853b17fc6028bbf053a170c2fb861b253622a45f2905507220bbc890873305410ad68478c9085471d645f2429d980a2f642e185f7084509864538304846318341df87b312f501260e381c5009202f209ec3e9038e1f8c09e80bd268e25248f840bd881e08c405e912e8453034c0ae41fd81921c72074d47d21a1015e0fe85ff165603a45968057158e0b2c207822881d307f41308b170bb64acc42e9055211e03a20fec1fd165648cc5968057158e07f459581ad162e0a8c57183ed208e071406b80d303be103c14e42a380ae2b1c0fe8b2b035a2c5c596860d214e2bcc86082a710ba2c3482a840f247a07740ed93c7164a03bc0b481a905ed0a761538b0c84930e2c124421d88161e34309821d041a07720fec29d00ae2b1c1518b170c260ad40fe8ab302360bd6980932511650ad62fa928d16490a8e02b8ac708161ed408b9467242a49e418e8ad31fe22b8ca4a8b00853b2cb41308b1700ae2b1c1539549161a4fac08d426180ae0d2456341fda7d608a20c7c6e50c261e3483d84db0a864a2a089c8b310ca51a2074d1231601039e42d88a711da106c178878329950346399831480f71bb483d84db01b64c7c2b7850880af015c30380d1165a47ac3728b2b00f62c5c82484ef164a17d40738b0107aa0dfc8a5950f2a9650bc2df852d01be1bc458f87470e824f4c0d040e781a22cb4a7e805681a3001c02b818f15e6181c20381b9126601ec58b92b326220f6442d885d20a223eca2092c30f5a1ebc34282b50de60ca441d81130e56412459285f9290e4e6432f8637211e1f7a03dc2df00af001c0c78af30c0e101c0dc893315c609ec03d8b1707ae508442d885d20a223ec42783291056510496187ad0f5e044c06f80e901ce1a1439586f10de6015c59683f103fa098459587b324961e8c59286c312420a5406881fb0dc109860c78af315c609ec03d8b1707ae101c0dc942110b6213c194885d10564144a208113258603a4073860711f61ebc3d686850e561bcc06f86f100ae2cb40fe8861104e0adc1f8837f10820abc5698143161a098459285f5229616c408d85bf026e0e6c41e8b1e84c31e3426d85430dc65014a14923b0a4a09dc39980c90ade15a458f87bf248a16fc17e8f2083fb001c49981bd0f8a1f1c42a81fd052a0a4c36680c928522c9202bd42110ba415491e8b2524962cac02b82a080f701ec596818f15e62b8c13d8607037245d4595826116020f6c17a8ae300f62cb40c78af322ea2cac1308b0107b61ed491f86c304f60a74414829503ea0b84569429d80f62cb41f287b524f2063c5799175165609842048ae316020f6c91f86d70f1a09ec20381b9109e0b949bd83d1072e0e6436f80eb15a6046c38e81f50ada401a130d543164a17d4832826080f72b8c0c78af3080e06e414e8b0100f62c34173947b10064e8c151407b853a2c048ba8b2b0bee423c82a807b05450a7614e832516190ca620381b920a223ec19b884e864b4aec151d25915650a761518ae322ea2cac2fb83e307be181c1778409053a4dec82a88a7247a0a6c3cd861d164a1ccc361852d064a48ec1708ed485eb215c58642c385de0e4c98642a787b2435c825941a831f181c203818f16020b6458b83d5083a216c42e886120a223ec4158841104e510496187ad0f5e050c06f87510de20a9c59683f105862cac1bf8759161a515c7ec8ad304260abc8f58ae28587063c16c8b17054e2cb4303840716020f5420e885b11f61ebc37890512586037ca2081430f5a2184413885d108220ac1f8875106fe489458682d71fb22b4c10982c3055f07d4127877324a250d492242a792660ac45808b1700662cac20383d5083a216c42e90550a0a500c5924033800e181c20383d5083a216c47d87af0f5a1a1416680330e721cfc4754229961a07ce3b5805a831f181c20383e9054e2cac8328ab3055e2cb43c692bb161a103417782c7230e0f445718279050a0bd458b92ff07160f5c42d885d2a9650bc53788fb1056037c37881430f5a) (ReplayFast.packedGroup 6 0x31f44f48bbf0bf2494c98189a527ea1ae434287270d92099637b88d505f906561ec8195265e33cc10d8bfc832b319c10d8bbe82f715448a1411582f6252408a81c282231e3c862410d85a6003202dd0a7001b034400e805b001a04341168bcb066e0f64132841c821b08b42a790c110b6081c08684db1dfa032449086c304ed043613d805721822174415885b106623ec26d860b07ee153c1ec810d01924bac49082930de21b1c36581e3057a0aec0728bf70f5e1eac97e868d011a17141a2838b0bb6178c3a9819512b6044401680150f89043613d90c110ba0fdc1ec92ed22821b0c4d2810d0bb6297c5ec43058d862482116c4db0a9e0c3c085844f002e1c3c925410b89b61834004810b045a07140e181a901ea44c2006d04900b5001e003800c85fb001c42942a7800e221214bc007232506560038854827b001c3e3412d800e1f0202dc01d01a2016c02b812d060a17e419b8415134a4cbc18a84aa825b1524305805b00ae0f640968cb307ee0e2c88685b12286344c1a2836908ed04b602b85f9265e31341fb8015027a316a02dc00700b6015c1ec812d19662f2c2fc838b254a216c42e886120a223ec82a8827290e4e6436286c905ba304c04592c32882494c98180e30d0a1dcc8ce8250825b016c19b8057052e015c2fc8647002a448c5ec405b80ae016c0ca83ed025a01242ed82a719e506560ca805b87da01243b5805b193906562fc8057025b430442f823510c21fa442e90550a920fb48869047038a16c406480d7023e0654045838b032e050c0af812d05ba0bf20cac105032a037c0a191f0866f0fe41fb8bca86630fb4024430599660a5e3238bfc81a303445c6827da2ea0072103c505177d080613d88ca835b06b41698ca4835b4d0c5f74149811a5202068c01d22ea0342083d215020e0466004810b8c16136c2b084fe820f182c2a540fb811a03949618e89020d034600e80fb01a2182c2a5860b28761c0407b84db0a9e00242f98557006a06a422a90aa81a3007407d80d1194a4124637827b00ae0f7c26d860b17de03942a786070a0a00f447686f125d64bb48a086c30f2e332207dc0d1003a042c003805717de15243038d070bf206e4305870105a631bc91e86cf019e23b447a905111f620bc44594412586494c98181450292037c07086850a4e135427c8851052e22fc394827d01f5042e00e80d11a0e152402b8ca517de03942fc860b0c0e4d0c95d91671006202467287530eaa4154482908f24a61bcc085853122863402085c00719920bbc9308c6f0bf2294c0858c2f0726081c7f08f4f0e661e543648200806b00d42ab811881a3429c00e81ad00ae32940d6860d01a231bc9308d070a9e497426d9143001215840e181c501b2005c89840f987d20122068c1ad07da41240e280491a0e047c67285f906f2448c9098cc8803b015c00e80d101f20c146868d2526ee0b4c194cd1f265e320a182c0f91a4a034402b8cb9003a184c68683d917420fdc8918cdb06fa105c42e830519064cbc13d8d1f0a86136c08686c325da4cec91d80d90012114c86586d50856054c01a410da0aa521c08690e8860b34348918cdb07ee41241b08d1e821b177c4b540f981a2007402b830501f22e341948b6d26ee0b4c08643298bee0fdc86093f510b623ec005c5ff00165522086cb5f265e2e6a07cc305003a015c08682430a5a14cc29a83290bee184c07c93770e0200d42928d130a4e11a427194ed2a921ccc2d880850ae90ca602b85350a5a17dc19884db2566217482a94870d860ca499d8cac865317dc1ec83288663015c29983d90bee32cc194c3f70bfe00c2121c3d90bee543a086c057060a17dc068801d021a4ddc1698d0718de14cc91e86cf019e23d447b888b1106141c27b410d81a2329400e83050c26015c2ff8405021a0f7c9308d07048614d468093290d8605fa121c5f70c3a1ff445488ad0de241543f4834f0f36037c3619337021104362fb8c6f2092341c12188a920aa04348478cc8821b31bc8248d07048614cc45687e906524e94086432981160b74617432581da3d5a182c01d00ae034418240c789c6031a06dc0db26610c166878ba307f617fc3098305190a508442d886311f6220c3d7820f0de234841a780f501de005c06c82f6860b41240198d20851f17fc147429d870a198a130c53326ee3482068c349003900be0f98cfa803b015c068801d1742300c686912319b60df469283d907f2181c10d8647285e29bc3e68cf919721bc40a1885b10c2414447d882725864c0c06f875105ae3f6461e8213011609340fa82d319050076182826101a2007414e82b1005e25c419282d316bd0c9600385f707f24acc4d293f510b6197c36388fb2a2e494c3938685116d00be13080d1053a00bc182c0d1003a098414e82b1060a0b4c6374305971a294c2fb82cb860a0ab600383df114e22a447d9055055a494a15ac00707be101c2fb861d0ffa229c45488fb20aa0ab6981829b0f361c9c342865f0d8e22da14ec5ff0bee2fbc59e83d9051f0fec0184261980a034402b801d04c20b4c64242619a1e0fe45d183d70436508467d885b10c2414447d882728824b0ca8b92530286037c3a886f105ae3f648918c3f042633740458387051d00ce2998248803b015c0fd829d003a0984019401d971a2db41ec801c84c3412415a89af0c8e))) (q (q (ReplayFast.packedGroup 6 0xf54415885d082e0dec092c2d71879042605d8c8307f2448c66d80e506fe514c9834103a72a4d0a05dd12319b60f543038a5f05a632e2016d0a7000a0fec30983f11a3e015c8918cdb07aa2a3465c81251906040c067827b17420df4983885b10ba218441587e924820a4c0a486c303f207d468c87a50a8e0cf408484e90e8e1d040a9802d0176037c0ae40bb9066041415e82b90176020c37a821f027a207a016c1bb05d200b2084c5470212037c3a3874102a605769e9852709c201e2092ccb907f6184c8918cdb07aa10741bf885b024a035c069833d19f2103c0b793c723350496849800480b7016c00286e30a8648ec002805b0dc613bc086c56f24d1016e02d8103a08a0012078c0cf060a48fa02dc12501e20fec2ff800500ae0654107815d173631f429685350b860e2c6899301260e177c42d885f11f608d4a8b805b021a06f45fe92690206047c080819a837b0c4c16b8143261e30e2086c3fb00ae31f41c5930710be1f3c11a885d1056216c82883d70b8600141f8878d1966043413d802d0c26448c20782e519aa09a41e8871d017e032406e829f01d60a4c0de804d09de138417f81f50abe095419a8c38832b0fec45988652842107c1c58b5e824b00142ff80f100ae049484980c905a606542998b9b19662ff40d6c38b0ccd06561248b3d0d162db2092c6e509de1ccc1f781250a662e6c2e1838b11c6004402d4125824a0576107861f0b862e6a092c8b310ca092420f838905ba2d3a078c15d000a015c0ca86e300f60494452854325da48ec06c80f10a6a06b2078d38501e104961ad81250a5a14d491d81ad889a34020cac00507e2015c683819518de083c45388a9115a414447d882b1082209c0d68bef12324b0ca2092532606329406f81430de21d443ac8ce505ae10f47ec8c2f1992084c1c182ae835b015c6838005032a083c45388fb07e24d1c94a922519c9065610788a720a204cc0d6415d800a0fc40ae9405171a170c37185432476110428b415d80ae341c2998b8d03de31bc10788ad0fd21bfc61782d700ae14cc5c681ef18de083c45687e91152222406785f5000a32940ae8149021210143098d0101be1ff42a386f10a4e4f4c26a84e1032a13da0f7c00500f60b4c02b8d07041e229c8288005171a170c2fa929b19ca0fbc652934300222fba0dec82b07aa0fdc13d945928f5068e06b802a826749a409982292125049609280c909d5065603c830282bb015c0029493024b32943458bee8053049c0e24005832a0012003c6070e2100160029259000e34940148c85000a015c68785ff07f6508442d886320a223ec441922b0f5e083c3a886f11a4204940ae8c0520864b0c0a180df0a8614949128cfb1fb20194831415d87f650844318883041e3484130861f00ca3c7a092c13903f501f64d79051114e180450d4019824a0fb403e81c500320572003c007032b00140a2c60b0a92462a003c00500ae068c1588007028a2a340ca8c0307f2448c66d8607006a4acc68f885b10c2414447d882728824b0c3d687af0286037c3a886f10a8614941698065190634648318fd919f20b5c982833b187a07d441841a380ae001c0a28cb9032a300c8918cdb07ee0f6452f85db002906560a28007000a015c09c90ad06510516003800b87f6002a092c3ed294904365fe89af1965002e1ec841d10b623ec00582cc81e3332463782d70e46276c61740e38352425a014d0ad0009001e014800681c304f41534007800e001402b8d0d01c631bc0788bef0c0203846838a53056201946808535056903c607093771a0d038e169800681c314cc1698c6f01a218048538bee81a317dc30e909b2479001e0029259000e001402b8d0d194a17dc0688bef0806039440085bf00ca3402068c0070272001202fc7592b31016e3ac8cf280534964002400d8c021f544d74007800a015c92c8ca51a0e49848568c6e800b001413e8d0f003a2e8c0068029000e30141fc86071206216ca10841f190a0e1c1678c3e805f502c082400d800a32ec02b8007180a0394017800d174500be002827d1a1d00a6002827d1a1e001c60283f903722e8c02b8d21152600740178607005233ec20682d3190a0f5c067942110b6218482888fb0fd2209c961944124a64c0c0a480df01c603840a181450de21d4468d8fd928ae15141098c3f2a42022c1c3824d03ea07dc66e813d07d20bbc1e8875304f206f4427402f980a32ec072800d8716552a003c00500ae00745d1827d1a1e18342a4802f081e076c0a183452286346a002c00500ae00740688007173600345b690a7167a14141af400d800e2e6c323822d1679001e0038b3d12e2003401ac60707f217e41ec89a527ea107436486c510b623ec91592530d0a1c9c132400d800e191c59e4007a65e2d7c1f6804903e62e0a002c01d0c160344006810d000e016c02f83fb2842217482a885b20a250ec38080df006a1b0ca4389c3000900d60f784db0a824bcc99d80d9001200d428e400583de03c407b854121d241a43998bd9250a068c01a80050a39017e959820710b5001e02b80d1021a0034853819507f60ac41ec841d10b6218442f905111f6209c11a870104ee4cbc53c8bfd25864c0ca2080df00be03843a88143028a0b5c7ec8c390426022c1c38251049a1de40fa81f727f60494003427787f60f6420e885b11f6) (ReplayFast.packedGroup 6 0x17fc1fb8336866b2aac1ae8aa483ff184419a8aed024205cc90b80ef01ea07fa19ad297066907fe3c68553010a0ae40ff851509f90cd60908b07162a0ff419a43638b860e2ca5c435f9636034456e435d86e64894825835b87ae23ba164c3d905910d4e5ef82898b8617fc29c424ba54206d2090c321033a0d4c090828904950cee3ac8b7e8497092c2fa833b0eb24bda090c35319c604845c54353833a0c841218289913e081a13ad22516b1090e13a951104860a221a8c24915610d365c58b6724c22e421a2cc47019e328a19dcc6119d2338c9308c96866f430c30e83d711664c9455243358eb217d497b42758bee17d413a428984922d8a13ac249173d089e2728288809f089c1a8404b8422013c025871c844f0104113419d8642067430a820d0f75067638787230a4a11bc307852709c21c6430a8275033a1eea13ac70f0e461494852938100ee0e9413a8f5f1eea3df415b8cab29a10ca62e490cc86430b7c00f40a5aa0a49fc052431595962adc95d8b10860b1d4497b42ff8de24e0215ec5ed03fd0ae63c89334821304247a2416782ce207215ac78d1e350abe31e908c81f7446407d42a78aa64ab4056806d00e246f2151c60f2a3e16a4237876303410a7e5e79263178905b69818b32816b05b405a428180da01c4a8f427d8bee17d45cf42798be24ef400442778bee17d465b427580ee0e9476f426b8942125474842698c2a14ccaa4824484cb16c417642618bfe530a12fc5cb037d08f626d85430a4101ce039913c844b16fc5894207874a01dc7c141efa4fe2fb20e7c0ef2a2907261fb83ba836714d4349417587f20eea0b5c3a500ee3dda0aec3ed038904a630092ee818701dc1d28f7480ef00cc11e8076816305d40b6802a80ef0e2c1bf8b72806708f45bf8385197d007e00f878d0066154c98993e300ee16c478d84e109c601e4237951f0226056c04e80a58b862a8204fc5c3156101de00f84ed0aa601dc3c6904900664f8c0ae860f1e36138403c846f013e17d456289770225027e1fd9301040e22cc0a1886529ae51a455e40778066007c2768afb20921e341f693e30e6601dc560809f0b7e49fc589409f80660fb4824801f0f1a13b457d93e30e6601dc5608b150bea17fc30d88a7038a15b40df40778aa62c542fa85ff0c22108455685c3070a186c94d88ab160e1f3c90b817303de1e1a00fd049003e4c4c03b807f839e471203bc01f0c2a1eec019904929be0fb4146950500ee3ed48919119038a411c06180fb0ada15ac0ba8fcb1f1e3ccc33280b10eaa1dcc1d58fbd044a09ac13a8f6f1eba02947424077aa0a537c03b401f803e0fb498985c904be471409b91590cee0724069815b00fe44cc397937f24be03ea03fd31307da04dc0e480d302b645642e4812902d61d1404f846d26fe01fc1a981b284bf172430a87bb00664124a6f83ed1f6a448c0e2811f0b862aa455683b5156d05ae1f68135025205aa03bc5ff0c3622cc432929b160e08bc588401f803e01dc1f680b6845b4a748998446839f483c8ac401f845a16c406f80332092537c2a99123208e030c0e78751003d030e49c8b1b01862bea116c3ed045a01cc05b422d8aa6547a0e7c033028608b40e78ac12a922b2a12ac9392a662bb2128c7650ec64422125c4052a5d08b6069822c81871cec061422d81ae0272114c53529b9089e021871c842711d411386a4840f547c2d785b10ea224e20ffc51d0b5d07ee2fa85f709da30020fbc5b1082507761ea946e834722cc43283ba82b705940ad416b839203ee06981a2806700cc07d912320920fb430a816b0bee17d482381c501a6154c93f808508e2044c2d8856d27c6091421f8cd881f742b40199123209218540b585f5208e331c5c580c90b860e140ee83ab24fe0b3c67f8ca30a6a03ea0b5c40707da154c88c931303fe183c23881130b624be4a6b875102860aa2089c60f2a3e45842d2403382ba42b4891816b20920fb40e2811f022607dc0198bd683ef170c1c583fb0bfe0f543e6953d08ee216c296853311f62fd40f9c5c905d907761f681c51f063ddc3dd856d27c5044e59d8b350bea044c2d0416ba24641245f685f50b4222ac11a88a920aa2cdc2e1929b17be15ec5e98385211e2fcc9349093023e034c9fd936517562fac04285c908da08947c983211ec903b6308841103ba076c0b580ec83df1474a0a41bd86ee468a0adc15b005506ee23684cc832b056c09381b082bb05741f6815f81ea02da0aed313036904f62a382ec818f04c49e2815f021e05c404e8281018d049694883c902c24dbc0af4121a44a097caa840bb805a496405d8005005a0f943c68057212e49a416c95430f6a519c325820d24b649e405f927502421024a3b842f02fa15b438a912b063603fc1258baf01ca304a090c005005a519c93487b524f202ecaa1925b041a0b6402b856d0e2a1dac007824b0546039402f410983063c8a05dc005094a00b202dc6131fba0482016c00524660014016805b00ae343405d8c030dc64bb4064912319b613bc82481090e66320c65c837f28d2217409e8841248a07d409240bb805a204c002402d80b6343402b912319b60f5400283f1005a300c1fc80bb1906042465c87010c0e04f41bf94692a9629bc42d885d10c2037c0a188fb1082209c91587510eb233e416b8fd9187a084c157413d87f2)) (q (ReplayFast.packedGroup 6 0x4f643d1927909a2027c57f86d70e662b1495d838503222c2c3b2860f033a49fc02282a9163a1fe445388df0286066430f849f0f150726029832103922ac400f860f03fa16fc5c9927f065a2cea0fecb5d297a09a459d821d173d07262e1801f00a607f42ff81c9064254cca5e861b0ea222ac11a82a1043a4a5c94d8cf68543300412ac60f0aa64f640ce8bd70b4a16bc1c285c90286540c5fa41fd8bfe007c02981c9013e2ca430d84d1114e07f456241c9839209542e182698bfe183c30d88a71152414482a936b05421ccc196929b24c62f8c25e8bd684ab17fc04f861b29e622a482a82a124c61ccc25e8afe839317fc19082ff0b864a6c30d8c65114e41449b59297177905fe0ce8cb6829349fc68b4053857a0524299805303922bdc0bf8aa683930af40a485330a5e14b402985f5080a0bd455b8b230c1e10142e181c92a66095494d86f10ea22b2c1348b1085eb17fc1ef923d0d9e23b421488fb0b6204f4a8242bd829214cc297852d0bea0c8456b8adf154a101430783210b860724a99825525361bc43a88ab915b609a613c9381277a05cc15e42298bea0da20f5c5c3168105260a4832100a617d400f85ff0c3a229c4549055045207ac06885c316e108a647d922518a23114931840918860e44177937b252e2eca0a4c01f04da05220f5c2690451052613485f502920294006855302a2457c2028304829309a419080530bea187c45388a9115a23ec82a87e903d600342ff84052a6604f417a9261019e2d040a48bfa85eb1d445e19263176a154c8a0814122be1d320f5c61f11524154453832100a617d400f85ff2a661d443ac82f503d643240df8aca83d72b9c55c926329c607ac56c42f5862a48f456d4269803e0f8c19082658c1e17240e293490012138c2b042299f3a1c8c7da41ff88ca01120a8c5bf0b862ce205ac173016a05420fec19d008907ce2b681fc833b1e3478d84e3057211bc238807903fd01662a381f280a70c8400f83e506f1011647d90510c1e4a04a2093030bda016200fc01f033a0cd41cc8053008a170c13494df05e901165cf80451725007e00f8399033a0cd42ff927f0451007e0ce833507f60e640298365003e170c13495491651007e0298335033a0e641fd8365003e0d4419a819d07320f241fd80530a5a0e2c20d82650bee09dc67b835d19010996431888310b623ec2ff826526010f261eb83d919010d962968b9f15620f642ff954901ce16c41b294f083df1be40f7430b8b920c2a120c5c90481091e1f58246878f17b4327433589ce0cd207dc3ed01f507b634781ec877f15ec1e643bd8f1e1b521dcc32101750ece03587e0873b0fe453741558e821d1c0aa4335866a06742e185f505e90cd602985330a5e0cd4557436591f60bb219ac0530a660cd493f8aa0866b014c299852f155e014c299819d154e0c841a8833486071ccc181896a85ff0c84570422996762f24a668c0107ee08a2018c3d7006108a61ec803083cb180447f880311524c0c92994412586186c3a886f10286037c0f2419d80a606741148b1500a60674114852f162506760ce94c906ca0bfc2a985c922be1d4493f8627178d0d960ce94c900a60c841b2839d0b864a6c1a88ce2873b14cc58d8add02ff0f7c367817e86cb2e2c2998aac86bf101c1b2419d80a60e740ce8229162907be37e835e833b06740f7839d80a614b429785330c1e0c84589846507e24d1ca8a934886cb1194307905111f6074c0e880df02864e048d286f10f6216ba17fd27f166d095640084b101be0bfa0cec25500a614b41908b150452067491f820d0e124e020cec255162a014c114819d06a305cc40e425580a614b42978533155a17d43088aed162610142e1929b08ca072412a8b070de21d440b984de8393170c258409387d6024c3d04121a4fe33fa029c1c906a2014c0908277073a0ecc300861d116621941fc801f045e0d9462843b397922f3c2ff80d1003e2eca1cecb7111b62cca029c05304920d42029c35103922dac2fa805309da2d921a8c1c90bfe328c1a88ca901a2007c62343518f1a07240908bc7080e17fc65185f50c3a229c82881d102864bdc3a887fd0de204a406f91d90c7e11c478d82b900f2138c0ffc08509f907260e48249039204840ff85f517da170c30f88a720a24d0c58a41ff8bfe0d440068399064207fa1ccc321071f0fc41bcd09326920dde06082b486bf01e438384ee82ab054c0aa4351824217fc0e48bed080a0d445f980d1003e2ee21a8c60f02421ff43788bed0bfe187445687e9003e2ee41f88ac12692083406784e3029214ac2328bea83930d7c1fb812106ee07242fa827d09da2de41a883ba839304841af8377001a23a455b835f02420ddc0e486010c3a229c459886529ee23ec006922506f20e3c55441c98c021874459886503910e3e300861d11662194a7b82ef29fa4de45a1839328390de600f8b5886ef2cec2fa85ff0c3a22cc43294f7003e2cc21afc12117162cdc2fa800d15590d46300885b10c6414444181d10c3e050c2df881d172507fe1af8b148243048419081ff06a2537ca5b950e86d3034491e86cf0bc2416219bcb8b172203445ad4289856e3d8a090c1ff29924a5c0908b0705122ab20ffc33703fe0c841fd835115ae2a9c1b2c3d706c50d4694b8120866f07fc94b832102420cdc2fa8350866f) (q (ReplayFast.packedGroup 6 0x31c01641fb8c0e23ec1af91e9017507ae0a183430059078e0ce88dc839340ac81c84971d4506ce1d581fb0751066e8918b5682ff448c5b24147a2462aa20a0c3f7149103f6989808501cf47bc01540d1906e212401e408981ce034400f808901764c2c89180bf0b6e00cc6638757070a066c3ab85dd0bb6237c47d8893275a07242c540d181ce022400f8033017616dc0688141028e03f41439229029e2f8a0a3c2872a762f5a0a0c28717d9039e00f8033011217dc69080e71a1654ec8918cd881cf02242fb80330bba039c1a48c0081cf007c0198d210b6e053420387571db102260a3814101ce051c04481410066007c14783d729fa31f2044c1410066007c073808919a90506019801f02fe02ec0a088a711f643dc0d980bf01fa338a0e4d46b194506ce0a088a711f627cc5f693ad05b22f220bfc033003e05fc05d814111561f3c019801f017616dc05f8cc70eae0e140cdc78703231ccc25f40bf8f6a519c05f417f87e202ec2db89f302822fb45eb88ab0f6a1f3c25487a0828f051c019801f01ce02946904147a246007c01981470282229c47d817f198e4eb416c8c8e82ff00cc00f81470282229c47d8323275a342c16c8cb6828f17fc6908cd5022f170c21140bf87e21e3420593db022e0c74106934921260e9c8c780bf068d05062fe89de825b0fdc3e640fd85de05048a0941d0726091a019c033082a17d400f80fd0066007c02b85f501cd03f6299802d0eae0982073c5b70eae24e2044c3d5051d00ce891803280e70beca3d4033803e01cc016817f041e22b43f485330066039c07e808918aa1bfc16b8c1881130fc410788ab0f9e08d44548889114e23ec29985b70bea1d5c3d483850f0e1e24399873d0e6e19fc27787a10dba1c5c0258f4f03c60c1c12b93650336065c35780890106051c46190a1101e0a5c0968aeb21c2135c06584f481fb083c45388fb0322083c45587cf115220ac45388fb0b6e1d5c9d691e9070a0d1462383b7075a1e1c39984ef0d860a62073c5330b6e18543dd80fc80230fb40084033a246007c039802d02fe083c45587cf0b6e06cc9f1873301ce1d5c019878681cf007c2fa820f114e23ec1ab80e6836701cc0bf86150f76007c01685b70a66185407e4191a75a322a073c02d05a6039a0bfc5f5003e01cc016817f22462bea0bfc75713e62b042db898d053a2c1c1ab8b1a81fb3ed47d485d9095e12ec26384c508f23e6c7c78e851f7a1a04045920b15d5016e3c692a100b649a2039c01f017601cc2db80d18f6a233a039c3e30682007c05d80fd05be0b642fa89f30bfe16dc30d88a711f643dc29980d111524154039839105c20aaa07ec01f017617d42ff85b70c3622a482a89f305be52ec85388a920aa229c47d80fd247a4eb456b40fda75a2bda073c9f3275a2f1a013c76b004d01ce9d6829e80631d5ca99401f8062007c073832116ba07ac5c583d707f610741f8885b11f6545c3a885ff17160fec3d786f100e5039e018801f173e09f40f58b8b014b0f641fd85ff2a9208bc073885d11f6415407e9516803f07ac00f832100620e3c052411187ae0f5462c40a5864218541e487bb07f6170caa483631f6a2ca42e48244803f007c85381eb00622fb4088861503d64e5c0188bed162a0c84636801f056205fc1f8909305ae4d240648c2d050a07ec052417f9496342ca6482ca82234aec6714031803e429c018811103d62cdc2fa832115422cc40a4c5332a2104a61eb8a06822300c40f581490642007c088852f0a6649fc5574111880e18042fa861d0ffa4bdc09488a70de21d4406f90512882050c08888a720a251040a188b310ca23ec3a8817f133e0cea088c3f126920a142068fd9022208ac25f8099044e01e20bfc27516b6515c9bc8b4282930c842fa840702fe14cc0a48aa482ff101c300861d25ee0cdc45488b320aa2194141899f16c5052629982f5156d02961d5808b029239c40be8eb68063029419085f5003e22a445688b320aa1fa4432817f03d606441f89093269202fc01885330c2a4e5c2fa81b304920d4a0d9c53303f606cc37f82d704922eaa0d9c1c9177100c656085ff15720fec0184191a97606cc2ff8533048606420bfc321071e05fa0fdc40d220505fe30a81eb0f764e5c453905111f6007ca2092c324a64c0c0a180df0de21d440bf9123040d05fea2b8fd902fe0fa417782be814b17fc2fa861b0c3a14cc05241eb85b2007a068cbb701a22fa20e4c965176906ce0f5923d2a5506465f990c9177105fe1d58f8302ab167c0a4c381228d044e26a82b4813f135478d40738c1e154c13280590b5216949a39349001242e436040538a5e14cc56f403d86ea0c7a00fc01f00a600f45b58af100e609dc1368bc90b86067493f804519561a4a039c5ff00a60c8401e8c4b14062dac2e1861b2536229c64d929717920ab40bf8044807b014c00f81c900e609f455884d10aa62cec0ce803d0b62044a039c01f0c1e0cb42e1801f00a60c840e4809f036609ec1f184050bbe176c01e94cd03f60ad415c878d0f6a2f5c271819107b6215c1458be308121d941e8825505ca51ec3fd403d803e014c19081c9036609ec2fb85db268603948289167007a229c3a886f10c3e14b429a81490f6a49e4307819d02aa01cc15441b38bee32040ce84d1177a49fc02281b318e9027ea6f83e50f6a) (ReplayFast.packedGroup 6 0x333205fd123003a04c40c69543017d063613a8b7482630074891813107c6063c05d818d051d0a662fb8276851f2df42da87570bee54ca0c6c01d224604c40c4c28b011104c65ba8ccd080a02242fb82770c2604c46644109821206340c48f068517184c1f19081002e4fba0c2ce6b1d1a061473142778eae10ea138c54301b608f20c7d2150666071a0a0c5f109b904ce29f830b103904c62a192e701b609e2018c5b50061017e3b5805f001d036e37e84db077a054c04a84530a05007609880db003a0fec099942100f7310c1dc85b50eae24e42fa807b191d04ce06d801d15d2105442d886311f6220c4d89517244a00b43a88c890c2205cc77a83290b622944646413181b600740058c94803b036c00e926b02620ee42da8321031e02240a08b6b0bea24e2098d26b026604c45aa4133882a0feca10885b11f647a4276802c82631054276930b0059007606d801d077216d41fd875725f24c8413b401da0ca007462885f7026500761fd83d7003a04c42fb800526162dc2099c0a518a1036e138912301b60a2c09993eb15b20d7457c428b84e2448c06d8aa904eb204c0444271a246036c20a8271077201ec099808916f214cca9c835700ed09c606d83f10842448c06d83f7082a09c401685fd04ea02245ab828b16f109d640980da84e31e3413a40dba246036c0058b0481b7448c13883b907da108406d88b310ca430420f838b16f909c6891828f082a45544b488631106002c138428fa2460a3a06dc5fd0b6a54d48b582f10bea14b45be80db19b10a3e20a915512d20a64044828f0bee218c441854301b50a660058b7c852f229c47d89b085170f5c2fa866c803b185420e813110c600744419534850b1eeca214131803e4a14098801f09b6043c53b80091e350a0e2da954884eb4b9c00f4271841e04e466c40db89b6284466993312676036c06486c31242317a135c2e707fa51ec3b642698e761e1c46f88e111264154a1c421da29a0872127c2970433086415d867f049d099689f829484ab098412a411d87860472130c26104d60722130c48f0936127474a425784e20eaa12acea51d4108ae5e0822b17b507f617381fc84931bac3a384ee832f1dd40cb412b85e604ac78041bd9076211c0de4247983e0b9c61342458372181c42b424392a21eb2118c5bd03f508ae0fa8bb0843b44e49248508840f0fec103421387f2081ea309420837f0dfc0df41fd86fa41c43e6404b87e2490c02541fb8eae43fc9d641f38ed64f3400741bf8712307a0cdc73b07ba019a0bfc44923d1040e367923d265623d2003c10322ea001a0a0c75716d900563ab8ba2800f001c16980148187030c1b790b281872d1c1bd8b72802b040c003801523d62e7c5b5854904562e2a00ac103000e00540a08549166e2ab40bf83ed171201242988b7f03fa030a0bfc311166d05065568b6708060394303934322ce20243ab8905005a15240bf8b890a620b740a08b4882ff17341764015820600540034141811e228a00ad1eb05ba00545b885f9028100560cd91eb02fe17e4860885b11f60feca768733002a47a401681bf0b8e0e520dfc2c51669066e8f5817f16822d4c1c483ed009215241d48b8723fa4da20bfc17f12a600d45b8417f82fe0f643238aa326f20e2442d905d01e200b20bfcab716a603941d8414187da071408f83b502fd03c62e381be800f040c00380f105ae2d345c58b5d07ae0e2482e8b9b0c122e2c5a6937910b6171c2a99319072a2cea078c0f116b62ab4067923317220f7c367923d0a9223b447a87e9105e050414c416d878a0a149a4414191f62ab41db91e9005a0b5c5a4886b171207ec8fa8b3681e348cc0788b630bf20fec00a819a81e348cc1fd80f123d200b41fd82d72842217443090550fd248f455b8b5310d61b9c5cc40f1945a241a003c103000e2e2c1fd9233173e4acc42d88fb0a920872003c00716ce2d54553932f16e21ecc2a4830f16662d9c1fd899f10b6414447d944102da47a40f54007800e2d6c55692330699001e0038141154a191c5988549040e024a003c00701e208c45b140f1a9ee216c2a488fb275a024e8f6802c800f001c5b187b3247e1b5c2a4860b16622a949a18809120a414442d80e50f6651a49d6937922ce494c5ab802d16861d44378809308de1acc109913c800f07cc1eb8243000e03c2121c7b327be2d020f9cab70f6648fc93c86c30c16152431581f3124103c65a080f1154108ae1fd90c110b623ec10ed1e923da2e6a103d53b077e2d5c07c8b588207087416f821d05b2090c0818b3f16c208745ce822b174a2dbc39d879d11da23ec13682068457040c59f80bf043908069a193950401040e5b78b61173a040c5d2822b0487448c5bd422b96c21cec3ce88f5105e080455a4103843a040c9ec8b7a82072dbc1ed87b504f60b845a881f5247e1b0c55a8103052905062fc8140843b2e3c5ce8ab5043a08ac5d2932f05a62d82115c21d171e448c5bd837f04560feca9d94691742216c4229489170a0b9c3ac833e845708741158b8e845f487ca34422b967e0b4c1fc878d22462dec1bf8b61260e216c47d83f121264d2406095371e362e8210ed12316f62e3c1ea8b6f07ee0dfc20b885b043a0cf45c2421d971e2ad48918b7b07aa2dbc1fb837f082e216c8289343167e23ec9d6939e840f4eb45d041fd877e))))) (q (q (q (ReplayFast.packedGroup 6 0x3692c800c813f172c0db409b915e1872043c383297d004e0fa83831fd500360139123010e00340098c6d177231542fa860115ba14cc30e88a9111241549318c73013604dc38e80c90bea4714220811309e9026e009800d004e2ee40438c6d0bea09d2009d123026e004c2d8809b0c02028c2fa80b9019e14cc30e88a9111216d404f802c81730034009809b044a16d493f802c8147026c009800d010e16d42df81210059026e0098137001a021c0138bed1582033c29985b50b7e08a40168beb17e60ce43c681890e39004e09b9123002617d404d80cf0a66187c45488890146172c04fd159238a1064220809f09e9028e009809b014614cc30f81a3114d028e013800d0026026c0678533045241145f9409b802617d400680271582180430d88a711f654dc12f802c8027021c8918027001a4114009405387060172009d4c917da331c68586010845003604391230172026c00681110249003604d8601017217d40068013005a0474051861d0a66014c0b38ada823b0f542fa83f90c020d9c0fb812880270f542fa811c801b17d404d83f90c0202e48918ad90a66003430e807b114e22cc47d886526f230249128c530736088c00941118136180405c80872246044462c837f073a050ca9d802d0b96154c0ce951e825317d41fc860106ce07741ce885b10c6050c828888303a6187406f852d2742014a092cc5906aa320204dc0b9010e009c5de85f505e602e40138087177a17d43c68125005a026c2df813717761c7419c81888137448c04d8bb4824b448ca9d8bb4817304ac300818f0bea02e4891812907ae04940ba88631106187429683f910b641440e980df2086050c47d85b106fe50bca8b86f1038104a609485f50c02267c42d886320a2220c821861d028614bc40e8afc8257063c2fa80b9004e448c09e812b03ca0a5a09ec18f0172009c891814907e21e34a34885b11f6183c2ff81370b9645648e2856307f604f41e341e5819e14cca34885d10c62224441861d0bc213d422091c4829317d40a48abc831f02e40438027224641140c7860107f245648e2873322660b341eb8cd906fe45b41ce418fa99a172c1fd94210bfe544442d82fb11f60a820abc31728dd04ae5ee932f157904762da811c824b0f5c08ec3f9024902e6103802c810f063c05c88a7023a021c56e8a5900ca31aa05cc11d004e021c5dc840715ba17fc82888fb26d6074c62380df10360a0a043c5132246009c08e80b9010e04ac0168a5900ca34142fb82f08257229c47d812b0a260a0a095c8a920aa2f4c9318bf2810f448c013811d0172021c095851307e2501401695350eae45ac2da826722ce14b429a845b01be039403286e90e8232840578524825704ac043d123004e047405c815700ca021c5f54157823a009c1f8940502ae0c120acc38326d9055e45388fb11561f3c8918bd30e6616d43ab93ad0f0e2f1c1c182d7175502e62ff8ac102b22c6c2fb80b911da23dc82a905111f6220c30e861b0a5a055c0f2802c81732c6c2fb8afb07b6139c14d80650e662c4c8ac80b90059056656088a502b20194112861b0c3e14b428981ef005a1d5c133916708b64df20accac10257101c453905111f64b0c92991e901be1bc49b9802c823b04ac183811d00ca0564891808718ad047609580272246229c459886505da144c08e43078256448c0ac8ad8860b5004016411d805a0fe447d912307760472176d46917690a0ea9b802c8257144c09583f907ae3fe409581a38ef600b2095c0272246068c2898297005a04ac29a828305d904ae1eb954702550a5e0058aca8347009c89181a309b60ad40b041a383460a5c29a806517a90a5e289802d052e45aa0d1cabd02b3144c0b0412b80ca0fec5ea9541083900ae0158159025505e676d8003020239b20b0d53b005902e62d980b882af1144a2041258c0226ea051c3f90345026e1ea85ff07f626ea013d259004e00b42e5855302c2069c891929301de026c94b81af0362049405183a2824f2bfca9d8b14823b26c462a40278af6009a014d48d0052055c19281788053104425a81db024e00a42f3811c85ff43dc82581dc85fb4a5c01642fb8a6a14bc56240b988521b2c05c42f581ca4f52179c0a517850bc6a9a80ba84eb09d463742ef8e361c8c91f42ed80ca2fea119c04d241d079e3d087170f4902e60dc861b114e4144454840709624be4961944103ce1ae4342875d0b060bf411980b909b100de380803685970a1c162c513017506162898004821304240c242bf80de02aa15ec6610d724a9c36842bb80be2e2a156d4ef2a450aae82a81e48553025497642a1827a2fd214fc08917350036299800c853b09ec923428f81122cf20c7c5130059062606e80c11e3501ee0c78189031e2ba41478c43077216d403d9549192901ee0c78ae900f60a3e0c7828f0313322c92c8188851f00740c78bc5133e0f5c42d8a0711f6323c28989b1192109d63e89534831f41940c4418daa8602220c4d12316ca00745e282871922448c5b2801d178a1dc404440bf8a661fc202fc5f504ed007605f801d03124194645931b27d6017a0c4c0bf031a448c0c48b64831b02fc00e9123191504c6322944e817f04c41dc80bf0642009e9f58026826304c405f9123003a496457d41318262496405f4131817e448c00e8c5504f604e466388bf208a) (ReplayFast.packedGroup 6 0x51400a402ba91a03541cd81630055005692c8014803b002c9e640158016329c5f88403037200541ee873b23d2019c47f85f91a1245ec8568065019231c468185b9003a07ea00ad53b002900ce3028a5e802b496400a401d905601ca00ac00b208a0514688400d88ba237c47088fb108248dc3d6400b812a00540059123030200cc044801d05a600342e1805f17a655240938bdc80bf00540059123001a17fc0928bdd0bee186c45687e9003a02241698bb507be10a4361807b0a864ca48ee82d517aa03245d385352531003600e800b0112017c00585c30016060404d801d01120054891803305a61c0428980bb044a0fc437194050096003204dc01d0016022402f800b0b8600540059123030200cc044801d01360494289828719b9026e1698ccd07e21b8ca02804b0e02003202fc5f713e6017a03dc0150016448c04482cb1579005600580890a260054a9d80ba80bf017c05d401581b2005202fc70100f500de0458e86803f4d8c16d942c802b005408b800a802b0074005808926ee002c00a80890312144c6874015803a002c04482d32246060401983f10dc6501402586e90e8202bc2e1800da4d215b42128f511f5a0a5c7d7400b8292448c02f800b16fa17dc06c80a516e9002e05f801f00160fec02f85ff02922d8ca10885b10c623ec441922b00be0524006820f173e061402f81490af6005200fc05f0bfe052407b85f70222001400f803704da498c47b88830c36054402f8111000a03dc04d852d0bee0aac93140378292003402f8111000a007c00e811b0a6a00dc5c4411b81ee026e2fb85ff0135044619180f780be052400e82d9172102fe169801c80bf007407b82d3017e0524891805f10b623ec28989b10175017e1fd942100be107207bc0bf0292079405d83fb224654ec13b85f516f102fe05f8513017e448c00e82d30f2602ec2da812a817f02fc06cc2d9003902fe00681491716083c454882b03ca02ec8918b75003a0aec1db83ad05a62d6c06780bf169207d414940bf85ae007204ad0a70039017e1ea8b56801b00340a4912303820a3a006c00d0292051a006c01d042202ec169800d00be429caa180951541017e00e821105a6003402f80ba812b101c13a407b8c1e4dcc07b80be80bf54ec5564031870a4d9200ec0310c260074044854301b60ef403d401d8062081c309805f003a0cb4108815880bf017c0448031051600c4309805f011202541de8513005a16dc30f852d01b601ea04ac05f0112229c47d811080f70d3c11e807b012a119c004812901b2115486e407ba4764ca422a807a8223144c9d6802c817f08f42a184db04f2508c23785f303521564154407d870a08c203dc0090251017e018805f04da02ec2058405040e0a2c02d811104ed017e02f82c500f600c4191801c80f7017c162805f00620074a9d820710262e4202fc031040e00740f2802d080a54ec15d4031806201f402f8bcf00f602fc08b8b32817f01f4018805f179e01ec0ee800c80bf01f401885ff157601ec02f800d17662ccc1ed8089006604943718bc707f650841be885b10ba217c43184ef24d2424c47d882b10821f3c4418733023e03243d68a110b86014c186878b0eaa10940fc94f880bf01f4018807b077254eca338bc6806301f405f8121023600c402f81670589045e2fb85ff022d059e20282990061017e0448b3b24c207b2018c07d0242017c162807d017e048402f811b2246059caa18b4117ba2f0c13d84050062177c9d6838511fe2414118888312d62844361932917f5059e03e812100be046c89185b502562d049858bf28257139c093c3f10dc62294a02804b0505017e20280890256017c59d411b880a0ee414c904901122d04a33811a824301f400683b903ee496408d94cd0061046e1dc840529fa046c02f8bd6823700c42fa953b17d902fe03e811b15420224162807d22462af40db807d02362a848918abd080a02fc13e8ab8823701f4202800d017f0ee413b85f520922b1203ec07d023602fc090857b00f60a1c0b3411b8242046c006912304c201f414381c0823701f482482610806537c13b407d80fa02fc08d8121842202ea08dc40702360494aa1805f16d5046e2bd807b050e056205fc07b001a07dc92c83b9023654ec05f8ca2823754ec576407d823601f4093825f0176144c0904297807e0af212fc2610235049e4d78809120a097a08dc403024e448c08d828f80ae084628981e482370fc43c9857b023609d427386e3114a2664a0286e920920844141d2690ada10947d68f51007e0af40f78fae84eb022402f8ab0824f00340fb9259077253f413a85f5024d09d6201827484fb09ec2db8405275a0e1413b88ff03f6177c1814275801a09dc1dc4261935e2024482840323d1097e00693ad077108a678d80ba844b0fe462f82ad16f9088e06c8016840f006400641f7a09200320a8c13302a107b60068b3083cb007c190800c83bb0c8c1dc41d3a5ce02ea0e0caa906462ada0dbc3231595068e0a581ec831f01b40bb418da29a402c0e14189aa760a1c5f9416796da0c8c5b8415996da54ec5b34149a15a003209ec1f502b1036e2a180da8257007c14741298c2610aa092c1810319048600f829e823b0ff414e41138b62098205ac40f0169044613e8006817301ec649403389ce00ca044c1810111028e356838320d5)) (q (ReplayFast.packedGroup 6 0x138c325402b8aa6526c28980070692448c068812309c600ac2388519010a485c09683a503ae1eec08483c113cd00ae1a487bb0692448ca4d85530056034409180750a22485c1d2850f0a26001c15086110af6404c80d8f050d0e018c231887d104202d4098872d0b4a407c2b480b7202211fc3909018816b406c80e8171011a3a340598237239e097480740758692154c01580d10246138c2f882b92936144c00391230c2204b42d787bb02e6485c3b1876501ea146c03a808527d202d422b90a282e71eec15083a5055e40548099135203a05c4046848508f63a3480c8239202105c607f873b022504b61a49123293605cc1d282a12879048e308844a81a31844232881d0a8e073c09140b78eb208aa015c2b3224606fca4d812901a2097c05b812706fa17e48539297005502de1f8812d02e202dc125412d8692097c89181bf07aa526c094831304fa4a5c141806710b604b2068c40b293618440948483214e4a5c0ed80df04fa0a0c0a1829d01a20b7c0ca40d181a20476170813681a3034408e42bb87ae0cba159c513047900f601e8156855b030c8a48b7484f31054057426b91321632134d115075e4172122ce0904d5068e17c807e82fb0e1430187570b7a09a2075c5cf24b902561a4814680830b64020407ba14e07a2020d259069209dc13e82df04f2502c1f182e102a209d40459123017252ac0fa83811d663d2473687e1016601047688eb100e211e47928f4703463d3200ad23324d2550c1f187b50f4215bc00a87a30dae012c3c6909301d605f41d3856d06360c0438d84d300f500563da80152126025405d404380860b6413e4043837e010c0ca827b07b60d240f482450505010e0df8283069207a48568129053a0aca020c0430082558203ec129037e09f4093873b00f90aae89181f285430aac15082ad06fe448c0db42ada24600ca155c2a1015e0792154d3eb03c90a861c58385053f448c0d842478172046c13a86a104ed05ae94b85c702d5002e0058246800f002c00342058016081214ec00b14fd0a6e005857c8533002c9a54297801633e2149c00b167d0a3e0058b608517002c49d428380162c3a13ec00b15e909e60058c4e84ef002c5e6427580162dba136c00b197909860058d2284bf002c58c425580162a0211ec00b164d08ce0058c9e845f002c661422d801633d2115c00b19dd08960058ce68427002c67e421180163462107c00b1805081e0058d2483f7002c5fc41f980162ffa0fbc00b17cd07ce0058bda83db002c5f841e980162b220f2c00b171d077e0058d1083bb002c68441c98016340a0e0c00b19ad06fe0058b02836f002c5bd41b18016332a0d7c00b19bd06ae0058b84834b002c5d2419f80162e5a0cac00b15c906260058c68830b002c643416780162f020b2c00b18fd058e0058c7082b7002c5a84159801630f20abc00b183d05460058c148293002c606414780162ec20a2c00b184d04f60058c308277002c6204139801630ea09bc00b15a904d60058c348257002c29d412980162ad2093c00b165d04960058cb48243002c65c411b8016329a08bc00b180d044e0058d1c8223002c68a410380162c8207fc00b19a103de0058cae81b3002c63c40bf802a02ea057d06500fd02a6306912f2546077a010c0f501de043c05b82f707da0082052c78f0f2201d204fc00b03e5026e09d81e9001d01ee03d809a80ff0514019c01501764114019807f013e067c0d581a522b2154c210917b238a4ab41e186772266116492f82c10b55027e03f8015017604dc8ac917b0b964714119948d035e070c06a815a80ff411400a80bb0ba204dc2a9822d22bd00ce00a80bb013e00cc09b855322f6172c956807f032a06c40b281a88067027c05480331f0641143dd409f802a02ec09b809e8137002c07f8c34812b0ddc3254089801633445fc822f19dd01ee12a811300f60724249902c80f7127ca804065801631c4a4e8cca80bf002c115405d801621044158b0315ca017456a405b8016522a019c00b037e332c1c18c308057002c5818af5165e5214587401987aa055a00ad123028a002c00c801505b2332c0058019002a429c5ed802b04263172015c2d30029006692c801880531d5c20390fa803354ec0058b19003200543ab82d318e200ac684802917e24c0c480882500ca340c09e82d7186100ae00585f903364f8200cd045001654ec6884015a4b2005400c802b20ca322c5749045192a42b4621932f0972323a015d25900320f8483280150056022402d83d900be00cc1ac8bd080bf419400a835915f1016e0448019002a016a015c01920ca0054044802b00b642b425c807a80b741945e98403215a31540bf805e80571e4c00c9065002a2bec02d83d915fe17bc566917b0baa00aa044c08920ca005417a904517b902268328015208a2c1203dc3d900662f5c9308bb480bf12e4663405ba0ca005458290ad15b249cc0814019802a006489180b88033448c005807b00b60054581801918ba498409c8cd680b7005403d805f0816016c09a921480b7002c02d8cde80bf002c2bd801500f64fac3b5801d00be02249358cfd0f760dcc80f8019073d0226005904519bd01ee00a912300162c0c17a8bda80bf002c688926b1995005600a83e100bd01ce8f881db07824d1a033c36d0679017e00580150af64fac0f94015aa76) (q (ReplayFast.packedGroup 6 0x448c57e403b8076033c02984e70f72496400390d5050e00148f5814e8077033c273813101d61d6495d904f2606001c01689050baa18242a988092882050c01d85a7055e1a7c39680508263033c02980f111da216c098815f28d231ac8f594031a09057e078885b02be2b7c57e8b1326f2495c568415f81ca459c3ab850b005904c6067805301e2216c0988ca1189205d49bc8c8d24ae3042098c0cf00a603c442d80090262057c66282c718d5057e004937902a20b0c1638c0a8263033c078885b026251a45894131819e014c078885b28d231ac06780f10012139c057800710b651a413f82cf18560fb41c181b303e103c6303840720a223eca2087ad2a6e07aa067c0530c0e03641028103019e07241ea8a5f05a603da067c103040a181ca3381130bf2423c476905126d60b4407b40538c0e014c401885d019e0814081946926d601040e440cf80a6200ca20814310ba23fc2738607080e03c40af80ce81e305fc3d683430175014e203828d09ce415491e805320a2216c06780f1040a51a40e492590262067a0b1c13f0f1a08a40ce860f09c602c49c94131840a0e141f8878d09ce49a48499349023e0304a56822881e3014c828885b09ce415491e80cf1012241430384072a6e1eb405d875103c5033e1468113080e448c66994691a0a0f8c84b921524b24d2408f800701820e14a568d1b0c12154c225405380a6415491e8607019e2c8c9b58cb105b2341409881752a76216c0788d1a819f044ca59820480a7210441584e70c0e0fc40af820502064dac06780f705ae04d42fd945d00a5057ea208143208a001c1a580bb0c12171c0ce91bc82a3323460d82cf18ad053e1438c768263448c669412d86ea32fa090c121070e0e040d84121827a0df40ab40eb81d633848ba822a81d708ac09680eb07f232641048be081d704b40908cf100120f6420a80eb17c202bc5c0935b25ce33b2075c12119e204b4115860d07b2105407586950836216c47d91e919da171c92e40eb8c1a03ac079412d824233c45848ceb265e318c1fd812d07120b74611412d8bf20f6420d885d224641548478cc0824308ac3d98121045648d407941218a9208aa079c76b001e1d5c8c840878ede3832018c087006203ca043c031023654ec015812080630b841a4827724b209d414381210c0e101c39d8151006204b447688f320a21f3c0e8818703fe021c07b4031869209dc92c827504fa0a1c090812d050e048447688f3046a00c40ff80f681e709dc17c811b0262091c09080f3064d04c617c8032825b423c079c5f90a26049205bc3e527e5004e14681bf026e0e0ca57801280b74eb409840458056001200fc01f008a016c00cd123000e550c0f281b703561b8c2778733281e006202dd045008b007c0d280450346448c0d7404585c2448c00f81a5015e0b7c10981af0eb2100417380af027606141ed804504da09ec0de81b902dd011616c80ae807b4174016401f807a01140af801f03d2097c14183f506e2019414e805b24561ccc48393e310ca4c1c0ca40658c0604c202dd0fb0b7a171402b82410205007e0af8045007a06240b8801f053e0be4025822506d607b40b183f103020e9402d811b05ae0604032813d1dee022c07993c31d0d016e112875903020be41d2836b005600b43b5814f0489007e0d3801f032205ca00fc37d2246016c0c083a5025a007c1068ede803f0b9c1fd87cd10c21fa442e884110b621141be83f1280a1ccc00c811f0e3a0324082808d0306227400e801f016d04b61be912300b6417409641a7a246073a0b8d3e30e6605c40f681f7053249a4891811f03e61b4c83787cc8313057c022803d03961b942778189034e0aaa0c4c6e509de037c17c873324d2062408f81ed003207da0e5c15f008a00f40e541cf82e207ca0e5c4bf0e6605cc0d3c0df22460626150926903020e94125802d003a1dac2b685bd202d05ce0b381ed03ee0a641eb92692246047c0fe81f282e300ac04f415f808a00f408b821303be0dc40158269040d011601e80450f6a084c08b9123035e26340af4045807a01140b7c349022d057e0158206808b4f6402241318056015a022d467008904b6015829681d30d240b34089869207ca03bc0cf069207e2022c03d0692010caa182d902ce07cc0fb81f904ee09ec06783db247e49e493482e706d61b0c399811f247100f60228077025a4f6416c86072a860224a33925b0d8600f41168233045e06249a1827b019e0f6c532403d85c200f2044c283037e0a74074403d8c0e43444028849029651e43ac803d017101de95d8045044a0604891822f06fa528a022c1cb030204c495d82250506084c14c912300ee0e94117809f0f9a216c02281ff011202340278e7082631ed4096d2bb04250316062856081cf1cec7bb856d1efd029e05080a7010a05bc07341238c7a1ef2087c1312365042608483850706056a084c157071a06da07fc1f3028e0e0414940a38e76028c3cc405180a2110a07ac689239d034601580d10a921492068c0d103aa09642e3802a80a319e4028905681a30344a84802b0a8a0022068c02b23da00ac89785111e3502d60cf80ff06fa072203ac611027e04bc0878319125500ae2a9802b07e20ad40ce84e300ea02d4068813f010a02740d3856d03de079c29240d1a4d200aa05ac02b07e2057a03ac02b056a) (ReplayFast.packedGroup 6 0x1049f287e480eb06048ba912300820d2416f82e101d2019c03b809501fe022402f81f701160f6c10a8074819b496400340cba2ea4964003811d05be0b840b2813904aa09ec0458405069207e40dc80e52686448c4018807038220aca3d87e9104e20e41c081f507b60a5417482eb020a0864129824d2276195c06680cb042e038208ed175008104660ac88f9028d038637980e081fb19bc34b915081a3182c00940b181a23e547d580b11f15008601080ed01fa3e72010cf8900423e1a068c11901a203f47c241199f2602d47c44113827a4a5c0b0411182463c0a085c4790d5d041e23c8460820711e422f4035893200d207ec4950069023e047803481ef14c401a40f58b8a00d2079c493006903b6248803481d716ec01a40d9891a00d2068c4890069031e24380348187121401a40b7890200d205ac47f006902c623e8034815311ec01a40a3893e00d2010c49b0069005e00b8020813704fc05440698d1e01a2046c18102a9018603080f480d301a4958822080fb0e1c1be8371182d01ee06182ad1691010e2e2804280cb39ec7cf81011dd1017604d848a80b7023401a4059820e001a021c6e7006900c6018826c80771d5c02b401d803a0a1200ac79306ae007a009d123002a00ec09380130bf2412411e4013802a00ec0938043037e1cec989801304be4e6447688fb00b60fec8f4827d01da00b2021c01304be06fc0f49049064e17e411e403b802a0fb4009825f037e01fc094837d07aa1e3401d81e90d424a940e2885b10ba217c08f8845108208d402180930505010e1be814b07fe065c369403b802a004c12f807f025206fc1ea804305064f8c14e80650e6600ea021c0150026097c0df807f02520df494b805707f64f8c39980238c061d5c2de90fa802b004c12f81bf00fe04a41be83d5002a008c02b88f900f5008e015801304be06fc03f812906fa0f541fd80150046106c42d88fb20a2012c1f8878d032a07a4981925304364b0ca2087510de20a0c06f814328ae144c09b816d03ea39a47a44023824e004c12f83fb032a06fc03f812906fa0aec1594015832a004c12f81bf00fe04a41be827d06b6216c47d8015003e049c02d953b03d200b40b19268802b004c12f81bf00fe04a41be827d0f260b2411e851300fa015a009c2e100860b6413e8059032a06fc00981270e7609ec1ed834903d2100c0dc840907c60a2c09b838303ea0c24011826505ca0bac11e86c30d961b1c0a0854323ba08747a780c9025601744478823106a093a009c059032a0b643da927905c21ccc00a801280b30b640df925928ce049c03e80bb00b2423c2fc82b280b3047416c827d11da23eca33925900fa02ec0df812707ba04a41a481e90c0e100c2898059047a00d42fc85c50145014e204805280531814014409384924c4c05d82290aa6067415c860f09c602c42d7825101f901d612693f91056208a033d12305c201040b382b103e6102402f8053022e0f6c0f4940b27f220a447d827b117e10140fc91e90a26083a029c015016d01460358ede80771004121400d870a16f43ab8603001900d601a8051242a046401d4051806a014c01a805100760d24102954302260f7408181fb00ce03dc03a80eb08120e5c105904901b101d601a8349257607ea033c03505aa014601a92590076040c09a819f011602cc89182052092063473681f501b100d601a81c9007600240858beb09b602bc5c48287045100ee0338075006a00ec84880af000e33fc04980bb00a234140bf828718d62fac19880f280a3152401a87b3061e0142049c50b007501d68538067006a014467f4067a2ea00ea029d259033d00ee01a81c9069207ec01d811080a300ec5f54035882a014c01a8549084e024a01ac13100a232c401a8c7b07f6107442d88fb00ce4c0c8538bfa80cf04c40288cb100a610541fd803518f6107442d88fb23d200b43ac80eb291203c45fd4051882a0fec0988b23006a31ec20e885b11f647a4016905126862fec0288759252e03aa028c131006a2c8c63d83fb083a216c828934317f6105447d91e9005a1eac02886f101a10146098841507f62c8c01a8c7b083a216c47d91e9005a41449a18bfb00a615248868595001d00d601a8131029e04c401a90ad1732019c5fd8607035a0142033c067026200d466983e700a6012406380f2806b41240298415215a0fb41ec806700a2001c03a80b32246287460d8ccf070e022c05a8bd50c0e297c01a40b580920e847384075846e448c02990ad000e0fb41ec8067016a03ac10d8bd5038a03cc2e38074816b019c028828d00a60cc40a8864717a9019e20a80af00ce0f540288131016a2fec3038a5f029f0b4c65840b587f60f5403380b50f9a217482a814f2092500c5fa414f87aa053c02940b580a22ce4169860714be2da2033c41502c20024029860d0aa617cc2e383ed26260f1c05a81b480a304c41fd805316460f6402890ad155e1f3442d83ed029e2b0c02483cf01d6019c577414f87f61f3442d88fb06fa105430386a1260607ac1ce4131a466014a05ac60d0aa6171c054925d06320f04823934680a7081405a953b00a502d610284150206448c03f819f07f61f3442d88fb20a202d40fd934328824b0c9299303274603dc0a180df0de21d440759457026a02cc04583ab1ce1033e2ec92e51eed014e015821080a3)))) (q (q (ReplayFast.packedGroup 6 0x4ab405593f7057e01c40368edf1ebe3dcc79380e5029601a200bc0af001a448c00c82a1002e0eac0138e710a8e022c7ba8157027a051c08083d507f24a9408c885b0b9241440e68036802f08dc057912300320074041805b0d6a007c00b83a504b6098c1958f5d1ede3ef432e86830085007e00682dd00421eea00ec01f001a02bc00e82d7046e448c1508e711cee095c12d82631cf639bc736865d1d0a1c3c38c8e7f1cfa4b841018e7525e2397200fc0af0032151c391805e803b0074057800d22460064150808300b6151c35a806505ae0b740108031003e00940808f751f46096c1444025846e3b7c7728eed074a096c13180250cfe0cac76e865d0085007e3878ef3015e006402d8547273500760069123054239c472f825b05ae0b74737802100620adc73f870f1d09003605791230542003400f83a50f2600ac00e4023831e0534793401980b2008c149800d003206ac0f29123036e0bfc022402380b2008c0d281e50c8e09d489187bb002e0b5c1d540238c0e001caa193870542079402b8667005a09d404b82d70756009a010d26907e215e41f8911921264d24a2280c10f26007c3c6912300fe008478d81768043008c93483f10af2424c1f8878d0026448c003820d269251142718f1b04520a6c01487a1247e25ec88987470e820bbc04c81530a4a4f4c02788fd0042016c73d4029a246012c0f787190f1a138c78d926907e213bc11391130ada01e417793d3005e03dc01f4023a12649a41f8878d27c6444c3a3856d0e82159c07d809303420a8c239805d23f6188c058401785423e0a00ac3850e7616f40688029004605f40298ac0801b0d2400a807300fa003407a912303621eec0ef873b252e00b405b8757207e043c81e400d801a448c0d88017002a1eec0ef873b0092029c754802b021e3aac0164049802e01cc15080ef242e00b403a82d702350036891801500e606c40ef80490e7600ac016817d0306003203ec07326160bf2039c2a922464a5c01693eb00af54ec0db40558c060fec826922a80a70fcc9d340338ed600ec0074017a246005a013c0130166014c73840178692005c01382a107560054a1e4027869200ca00bc01720920d2401381c52102071c06a81e105c5009e00b913104460f0400b81c300ae42aa00bc0272246005a024c3d507ba077a00bc007002e0274039804900b618340bd4049809218341a480c900aa103c89781db072a037c0a185b1020a1f9c11a808d033101561d08e7100fa0152039c349002e0274003812100e60e8404d808b1ce20ecc3f0806d03b2184404f409b80e6055c09c8349027a05141fa8361003d01ce00383490242005c04e8073013639c4045811302ad026e1d9928f0fc101ce1a483aa802f027400b80d70135005e0098049013a0d2405e83a1002e5114039911b036a045200bc013002e0f3c15280fc813b411c04dc3492a3102361a4808c80e7183403940578aca026a024c04900da19cc3f081c2809318348f881db00d60f049e14017a09242b400383ed00922b3c82380d301ae02fc02b809d002e47c205fc98d22462b3205cc071235900fe003805b01d640ec8148ea1007e520c76b40b7817e176201fc4f1052200fa04ac0951f0d02d62c99204812b39dc05b8f90811339cc0638f84807f00fc63640819ce603b473d407b81e63e2a03bc0d91ced00d601a8e7680cf019c03b8f8b01523e5203bc0ed01863e1203ac73b0461019e7c88f87016a3e7a02cc0590006004a021c043043d017e02d8e8480ab01ec02a8c2106d6306202ad149025900d67cf80351f0d01460288e731cf602d473a4031806202e2028c0511f1602dc7ca405181b200d47c240439032230408540019fee000408140418d02196c43d88c70215004601f8041002208b4891837307ea0f640e0873b0836217442083ed232a1b4a008c03f0082004c16981250022191c0fc4041807e007c20a91230382004c14d946910b6414494b81f926860b4c092403f807e09e497f8006807f059420a885b11f648bc63e803f000e03c45de9123008605aa01fc8fb245e31f40b28415293603c45de40379ce23ddc0c58f268017002c8ba8012805f05e47a740259cda040476d400ba2ea000e92c921505be00bc1708025023e000c0ad828f03ea01041ee909701924fe4416873b1085000e08f82df07c600bc17c800b05c252ac1a48041027e04bc03a8109007e000c01b8403026652b405d4037828e017c01b400380ea0b8401782f90016153416f83e329560d2416c93b100a2017c099800280a30b848d3811f027e04bc03a803f005e0be4084804101ca014201fc2e1005e0be40058109089a0b7c1f194ab069201041d3909701c6019c02a840301ca01dc04083b31d6201c40c98ee11db63b74771814d0cd200fc7fb868f10d243940834077889a1534a5680bb0b9206ea03ac07505c2014c059811f05be00bc17c800b069201040848e8d074e019c20180e50326053469881d280eb0b8402980b3005e0be421681091ce1014e047805b02b500be891925900820b840ab81b7011602240729343100e1fa4017402585be002caa182e124b2061409d8041034a022c1a4811701ca448c0d781f507b6502c08287d327f1002e06691752246010406582df05b20b8403a80e500ee00bc045814902ae09ec1ed80250402002c029813a80ef) (ReplayFast.packedGroup 5 0x740159297000a103c0ed8143001a005c01185b1000209ac917401f803a00840158011001a2c441708b1b002e16c400f8acb081e4a5c0ed8005028648bc4808023213200042c6401f805600340188ab700220b8400f4021865600ac02080390009007e14380270059004600e800d0022005a007c1c32196010a000c0bb08b6003c000800d00ce00c4010400f88b6000401484c30062003402384590246003c2c280ad00da007a014c00108b60034018801d228a01acaac804700510006000845b001a00f2012c031004a001a020c00d004d000638f8000807b010401e403f807e0252020c041018e028c7ca4035806a0114040403d9f2201dc7cf403b80e200a69db8438804309cc059401f9e523cbc0618f2a8023007c001801100520084007803b00b6023c3ab8b4e804300a4010801f002202cc00181230222014434f80a523661d9c3988577007a011601a80a300f500f600e80210022007c059809100a100a600e801f002202cc0108e73005239ec076800d006900a600f8011016600a40068e76805314b438f8018803739cc00f80030022006c73b803f01da39ec11d8029016a036a010c011000200242ae8045004200f2022c00100220024010856b0aba010e0e1815d0be60134a08403d8ad641f422a803c808339ec0618e74807f022405480f31ce900f60ae81c32196037200acb1b002a2bea01bc1c3018a0bda018d259015d00068ab8000805f03e4000402ba4660002014d24b0001009e8f68000804b152c0004023a2860002010c6250001007e2ea8000803b182c000401b8a82000200cc6310001005e316800080271d5c02a40118ba60002006c5490001000e2e380018026000c00d801704de006c00b82a1010e004405080010af608a4271943d010a49a2000c01b002e00440508001015e003400c82a1005a0534793912524d250f2008c0af00320a840678017015e004430782a680230a840438017015e003489185b1003a3dd407b92e703ba0704008828d0042520c13080e7038500761508087003608dc00b80af003d00061508087003608dc00b80af0032000407a8f770bb200747ba801f8af608a42c884e30a1e14447b98f7d1dbe1a1c031846310fa20840308f5f00de4edc17b401d801a03dc97381f88003006c11b8017015e006415086b51ef2007401685bd1eee12dc2608f731ee21a04020865b02164254000401d80361ad42a391230542172445e8a69103a168c265810d2265006e00b80af22460a841d580270036154c2e492ad050202aa00dc00d054202bc00c801722460eac013801b03da07cc1ea803c8037006c00e8023005900762bd85530b92)) (q (ReplayFast.packedGroup 3 0x4400680230026003e02d801d001a008c00b80030002002400c8031001e005400d813f003e019c73a870b2ab2149200fc01d001a006401880b9001a1c7c01a401b801a00c40ae81c3288a520c01f88fd0069003e00e855d0ad6003a009c01d001a005c001802b000a00c400391232092454c0094015802a00c401d801a802b00741384011803a00440068017000600ca008c01d00220b84015800d0062005c00f8aad0006448c00a8004803f0074018802b003e009c006801707f616c4020800523d223fc48090552132008c8918001047e423c55489471579009e015801105c24a5c0028031004e2ab40178014804f) (q (ReplayFast.packedGroup 1 0x94004800b002600c40158b9100422dfc00380170b62000c8918015000a00045ba8b3704ce066a00ac01d081e4f1c259908902d206a401b4013803a) (ReplayFast.packedGroup 0 0x3a003400880010046003a000c01d001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32332 : (runProg 6 (evenMask 217) (s32332,get4 s32332 0) p32332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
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
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h60 h63 h64 h72 h78 h80 h88 h103 h106 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s32332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,Z7548,(R u1 Z3 1)⟩,⟨Z905,Z4382,Z905,Z905⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5283,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2386 45),Z6508,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z141,Z3656,Z141,Z141⟩,⟨(R u93 Z1076 93),Z4601,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z5479,Z1822,Z1822⟩,⟨(R u49 Z2578 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z360,Z3883,Z360,Z360⟩,⟨Z1321,(R Z4832 u72 72),Z1321,Z1321⟩,⟨Z1969,Z5711,Z1969,Z1969⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7092,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z565,Z4116,Z565,Z565⟩,⟨Z1427,Z4992,Z1427,Z1427⟩,⟨Z2199,Z6184,Z2199,Z2199⟩,⟨(R u60 Z3067 60),(R (R Z7442 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,Z7733,(R u65 Z28 65)⟩,⟨Z962,Z4434,Z962,Z962⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5352,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6568 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3737,Z177,Z177⟩,⟨Z1131,(R Z4734 u72 72),Z1131,Z1131⟩,⟨Z1838,Z5532,Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z6856,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4000 u72 72),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1353,(R Z4863 u72 72),Z1353,Z1353⟩,⟨(R u103 Z2024 103),Z5805,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7220,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z600,Z4218,Z600,Z600⟩,⟨Z1460,Z5042,Z1460,Z1460⟩,⟨Z2234,Z6260,Z2234,Z2234⟩,⟨(R Z3207 u110 110),(R (R Z7463 u16 16) u80 80),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z998,Z4495,Z998,Z998⟩,⟨Z1712,Z5410,Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6648,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1179 88),(R Z4773 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1859,Z5588,Z1859,Z1859⟩,⟨Z2731,(R (R Z6940 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4032 u72 72),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1384,Z4935,Z1384,Z1384⟩,⟨(R u103 Z2058 103),Z6008,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u106 Z2978 106),Z7318,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4274,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1484 93),Z5217,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2260,(R (R Z6321 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3319,(R (R Z7481 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3617,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1023,Z4546,Z1023,Z1023⟩,⟨Z1789,Z5443,Z1789,Z1789⟩,⟨(R u49 Z2528 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z302,Z3859,Z302,Z302⟩,⟨(R u120 (R u88 Z1245 88) 120),(R Z4804 u72 72),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5653,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2773 120),(R (R Z7072 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z545,Z4078,Z545,Z545⟩,⟨Z1411,Z4961,Z1411,Z1411⟩,⟨(R u106 Z2166 106),Z6092,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u63 Z3018 63),(R (R Z7414 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z830,Z4326,Z830,Z830⟩,⟨(R u93 Z1527 93),Z5248,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2303 45),Z6392,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3382,Z7516,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3465,Z7554,(R u1 Z11 1)⟩,⟨Z930,Z4397,Z930,Z930⟩,⟨(R u93 Z1580 93),Z5314,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2409 109),Z6525,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z152,Z3672,Z152,Z152⟩,⟨(R u93 Z1088 93),Z4614,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1826,Z5509,Z1826,Z1826⟩,⟨(R u49 Z2588 49),Z6809,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z3895 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1329,(R Z4839 u72 72),Z1329,Z1329⟩,⟨(R Z1975 u110 110),Z5720,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R Z7188 u16 16) u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z573,Z4195,Z573,Z573⟩,⟨(R u60 Z1431 60),Z5002,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2211,Z6204,Z2211,Z2211⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7446 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3527,Z7741,(R u65 Z32 65)⟩,⟨Z979,Z4450,Z979,Z979⟩,⟨Z1645,Z5361,Z1645,Z1645⟩,⟨Z2478,Z6584,Z2478,Z2478⟩⟩,⟨⟨Z187,Z3759,Z187,Z187⟩,⟨(R u88 Z1135 88),(R Z4738 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1846,Z5540,Z1846,Z1846⟩,⟨(R u60 Z2637 60),(R Z6882 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z488,(R Z4007 u72 72),Z488,Z488⟩,⟨Z1358,(R Z4874 u72 72),Z1358,Z1358⟩,⟨(R u103 Z2028 103),Z5956,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u49 Z2907 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z607,Z4231,Z607,Z607⟩,⟨(R Z1464 u124 124),Z5196,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2238,Z6284,Z2238,Z2238⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,Z4516,Z1005,Z1005⟩,⟨(R Z1736 u42 42),Z5421,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2514 113),Z6664,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3800,Z247,Z247⟩,⟨Z1192,(R Z4779 u72 72),Z1192,Z1192⟩,⟨Z1864,Z5602,Z1864,Z1864⟩,⟨Z2751,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2751,Z2751⟩⟩,⟨⟨Z517,Z4054,Z517,Z517⟩,⟨Z1390,Z4941,Z1390,Z1390⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6024,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2990,(R (R Z7400 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4290,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 Z1489 93),Z5226,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u106 Z2270 106),(R (R Z6336 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3327,(R (R Z7486 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1029,Z4556,Z1029,Z1029⟩,⟨(R u103 Z1798 103),Z5449,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2532 49),Z6770,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z317,Z3866,Z317,Z317⟩,⟨(R u29 Z1260 29),(R Z4813 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1927,Z5661,Z1927,Z1927⟩,⟨Z2777,(R (R Z7076 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z550,Z4084,Z550,Z550⟩,⟨Z1415,Z4969,Z1415,Z1415⟩,⟨(R u106 Z2176 106),(R (R Z6112 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7418 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4345,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5256,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2319 109),Z6412,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3395,Z7520,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R Z7696 u64 64),(R u65 Z20 65)⟩,⟨Z934,Z4404,Z934,Z934⟩,⟨(R u93 Z1593 93),Z5330,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),Z6540,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z161,Z3691,Z161,Z161⟩,⟨Z1114,Z4676,Z1114,Z1114⟩,⟨Z1830,Z5515,Z1830,Z1830⟩,⟨(R u113 Z2602 113),Z6840,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3983 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1342,(R Z4847 u72 72),Z1342,Z1342⟩,⟨(R u103 Z2007 103),Z5745,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z7196 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z585,Z4206,Z585,Z585⟩,⟨Z1440,Z5010,Z1440,Z1440⟩,⟨Z2217,Z6220,Z2217,Z2217⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7453 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3533,(R Z7767 u64 64),(R u1 Z38 1)⟩,⟨Z985,Z4463,Z985,Z985⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5368,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6600 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨Z191,Z3763,Z191,Z191⟩,⟨Z1148,(R Z4742 u72 72),Z1148,Z1148⟩,⟨Z1850,Z5549,Z1850,Z1850⟩,⟨(R u120 Z2660 120),Z6903,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4016 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1369,Z4922,Z1369,Z1369⟩,⟨Z2043,(R (R Z5972 u16 16) u80 80),Z2043,Z2043⟩,⟨(R u113 Z2933 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4246,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1470 29),Z5203,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2242,(R (R Z6300 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7471 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1014 u24 24),Z4520,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u106 Z1753 106),Z5429,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2519 113),Z6680,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z266,Z3818,Z266,Z266⟩,⟨(R u88 Z1229 88),(R Z4789 u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1869,Z5612,Z1869,Z1869⟩,⟨(R Z2755 u56 56),Z6950,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z531,Z4062,Z531,Z531⟩,⟨Z1394,Z4947,Z1394,Z1394⟩,⟨(R u120 Z2073 120),(R (R Z6044 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2999,(R (R Z7404 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z747 u16 16),Z4295,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5235,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2277,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2277,Z2277⟩,⟨Z3335,Z7491,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1033 88),Z4571,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u103 Z1809 103),Z5459,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3875,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1286 93),(R Z4817 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1943,Z5670,Z1943,Z1943⟩,⟨Z2787,(R (R Z7080 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z556,Z4097,Z556,Z556⟩,⟨Z1419,Z4977,Z1419,Z1419⟩,⟨(R (R u106 Z2183 106) u110 110),Z6136,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3051 u127 127),(R (R Z7434 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4351,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5263,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2325 109),Z6432,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3417,Z7529,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R Z7722 u64 64),(R u65 Z24 65)⟩,⟨Z943,Z4427,Z943,Z943⟩,⟨(R (R Z1628 u24 24) u64 64),Z5341,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2457 u16 16),Z6552,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z166,Z3722,Z166,Z166⟩,⟨(R Z1119 u24 24),Z4688,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1834,Z5522,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6848,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3992 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,(R Z4854 u72 72),Z1347,Z1347⟩,⟨(R u103 Z2016 103),Z5774,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7205,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R Z590 u16 16),Z4212,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1445,Z5019,Z1445,Z1445⟩,⟨Z2225,(R (R Z6236 u16 16) u80 80),Z2225,Z2225⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7459 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,Z7797,(R u1 Z42 1)⟩,⟨Z991,Z4478,Z991,Z991⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5384,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z6624,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3769,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1169 u24 24),(R Z4769 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1854,Z5572,Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4028 u72 72),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1378,Z4927,Z1378,Z1378⟩,⟨(R (R Z2053 u39 39) u56 56),Z5992,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2953,Z7310,Z2953,Z2953⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4258,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1475 29),Z5211,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 Z2250 60),(R (R Z6313 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u120 Z3310 120),(R (R Z7476 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3613,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1018,Z4532,Z1018,Z1018⟩,⟨Z1761,Z5434,Z1761,Z1761⟩,⟨(R u49 Z2524 49),(R Z6708 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3825,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z4800 u72 72),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R Z1894 u39 39),Z5623,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 Z2763 120),(R (R Z7053 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z541,Z4071,Z541,Z541⟩,⟨Z1407,Z4954,Z1407,Z1407⟩,⟨(R u109 Z2121 109),Z6068,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7408 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4318,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1504 29),Z5241,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2293 u124 124),Z6368,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3352,Z7499,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,Z4597,Z1042,Z1042⟩,⟨Z1818,Z5468,Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3879,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1307,(R Z4826 u72 72),Z1307,Z1307⟩,⟨Z1949,Z5693,Z1949,Z1949⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7085,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z561,Z4103,Z561,Z561⟩,⟨(R u60 Z1423 60),Z4982,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z6168 u64 64),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u60 Z3060 60),(R (R Z7438 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z900,Z4364,Z900,Z900⟩,⟨(R u29 Z1556 29),Z5272,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2337 45),(R Z6448 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3432,Z7537,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,Z7549,(R u1 Z4 1)⟩,⟨Z906,Z4385,Z906,Z906⟩,⟨(R u29 Z1567 29),Z5298,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6512,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z146,Z3658,Z146,Z146⟩,⟨(R u93 Z1077 93),Z4602,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1823,Z5494,Z1823,Z1823⟩,⟨(R u49 Z2579 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z366,Z3884,Z366,Z366⟩,⟨Z1322,(R Z4833 u72 72),Z1322,Z1322⟩,⟨(R Z1971 u110 110),Z5712,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u103 Z2832 103),Z7093,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z567,Z4190,Z567,Z567⟩,⟨(R u60 Z1428 60),Z4996,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2205,Z6192,Z2205,Z2205⟩,⟨(R u60 Z3068 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3509,Z7734,(R u65 Z29 65)⟩,⟨Z967,Z4435,Z967,Z967⟩,⟨(R u88 Z1637 88),Z5353,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2466,Z6572,Z2466,Z2466⟩⟩,⟨⟨Z181,Z3741,Z181,Z181⟩,⟨(R u88 Z1132 88),(R Z4735 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1840,Z5533,Z1840,Z1840⟩,⟨(R u113 Z2617 113),Z6857,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4002 u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1354,(R Z4866 u72 72),Z1354,Z1354⟩,⟨(R u103 Z2025 103),Z5809,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 (R u88 Z2886 88) 120),(R Z7247 u64 64),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z601,Z4219,Z601,Z601⟩,⟨(R Z1461 u124 124),Z5045,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2235,Z6264,Z2235,Z2235⟩,⟨(R Z3208 u110 110),(R (R Z7464 u16 16) u80 80),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,Z4506,Z999,Z999⟩,⟨(R Z1733 u42 42),Z5418,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2511 113),(R Z6652 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1180 88),(R Z4774 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1860,Z5593,Z1860,Z1860⟩,⟨Z2734,(R (R Z6941 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z512,(R Z4042 u72 72),Z512,Z512⟩,⟨Z1385,Z4937,Z1385,Z1385⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6012,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨Z2979,Z7323,Z2979,Z2979⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4276,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1485 93),Z5220,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2261 60),(R (R Z6324 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3320,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1026 88),Z4547,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1791 u39 39),Z5444,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2529 49),(R Z6763 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z305,Z3860,Z305,Z305⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z4807 u72 72),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5654,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2774 120),(R (R Z7073 u16 16) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z546,Z4079,Z546,Z546⟩,⟨Z1412,Z4964,Z1412,Z1412⟩,⟨(R u106 Z2170 106),Z6096,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3041,(R (R Z7415 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4327,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5249,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2305 45),Z6396,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3385,Z7517,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3467,Z7555,(R u1 Z16 1)⟩,⟨Z931,Z4398,Z931,Z931⟩,⟨(R u93 Z1582 93),Z5317,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6528,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z158,Z3675,Z158,Z158⟩,⟨Z1091,Z4615,Z1091,Z1091⟩,⟨Z1827,Z5510,Z1827,Z1827⟩,⟨(R u49 Z2589 49),Z6836,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z3974 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1330,(R Z4840 u72 72),Z1330,Z1330⟩,⟨(R Z1976 u110 110),Z5723,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u120 Z2871 120),(R (R Z7189 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z574,Z4198,Z574,Z574⟩,⟨(R u60 Z1432 60),Z5003,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2212,Z6208,Z2212,Z2212⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7447 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,Z7742,(R u65 Z34 65)⟩,⟨Z980,Z4451,Z980,Z980⟩,⟨(R u88 Z1647 88),Z5363,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2482 u110 110),Z6588,(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨(R Z188 u72 72),Z3760,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1137 88),(R Z4739 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1847,Z5542,Z1847,Z1847⟩,⟨(R u60 Z2642 60),(R Z6883 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4012 u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1360,(R Z4889 u72 72),Z1360,Z1360⟩,⟨(R u103 Z2029 103),Z5960,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2908 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z611,Z4234,Z611,Z611⟩,⟨(R Z1465 u124 124),Z5197,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2239,Z6288,Z2239,Z2239⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7468 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,Z4517,Z1009,Z1009⟩,⟨(R Z1737 u42 42),Z5422,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2516 113),Z6668,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z250,Z3810,Z250,Z250⟩,⟨Z1193,(R Z4782 u72 72),Z1193,Z1193⟩,⟨Z1865,Z5603,Z1865,Z1865⟩,⟨Z2752,Z6946,Z2752,Z2752⟩⟩,⟨⟨Z518,Z4055,Z518,Z518⟩,⟨Z1391,Z4942,Z1391,Z1391⟩,⟨Z2067,(R Z6028 u64 64),Z2067,Z2067⟩,⟨(R u106 Z2991 106),(R (R Z7401 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z724,Z4291,Z724,Z724⟩,⟨(R u93 Z1492 93),Z5229,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u106 Z2272 106),(R (R Z6340 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3328,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1030,Z4566,Z1030,Z1030⟩,⟨Z1799,Z5454,Z1799,Z1799⟩,⟨(R u113 Z2550 113),(R Z6778 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3868,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u29 Z1261 29),(R Z4814 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1936,Z5663,Z1936,Z1936⟩,⟨Z2778,(R (R Z7077 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z551,Z4086,Z551,Z551⟩,⟨Z1416,Z4970,Z1416,Z1416⟩,⟨(R u106 Z2177 106),Z6120,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7420 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4346,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),Z5258,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2320 109),Z6416,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3397,(R Z7521 u64 64),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R Z7704 u64 64),(R u65 Z21 65)⟩,⟨Z936,Z4414,Z936,Z936⟩,⟨(R Z1604 u127 127),Z5334,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6541,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z163,Z3716,Z163,Z163⟩,⟨(R Z1116 u24 24),Z4685,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1831,Z5516,Z1831,Z1831⟩,⟨(R u113 Z2603 113),Z6841,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3984 u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1343,(R Z4849 u72 72),Z1343,Z1343⟩,⟨(R u103 Z2008 103),Z5755,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 Z2878 120),(R (R Z7199 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4207,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1441,Z5012,Z1441,Z1441⟩,⟨Z2220,Z6224,Z2220,Z2220⟩,⟨Z3158,(R (R Z7454 u16 16) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,Z7769,(R u1 Z39 1)⟩,⟨Z986,Z4470,Z986,Z986⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5373,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2487 u80 80) u110 110),Z6604,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨(R Z192 u72 72),Z3764,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1161,(R Z4745 u72 72),Z1161,Z1161⟩,⟨Z1851,Z5553,Z1851,Z1851⟩,⟨(R u120 Z2661 120),(R (R Z6932 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4025 u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1370,Z4923,Z1370,Z1370⟩,⟨Z2045,Z5976,Z2045,Z2045⟩,⟨Z2946,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z615,Z4247,Z615,Z615⟩,⟨(R u29 Z1471 29),Z5208,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2247,(R (R Z6308 u16 16) u80 80),Z2247,Z2247⟩,⟨(R u120 Z3304 120),(R (R Z7472 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1015 u24 24),Z4529,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u106 Z1755 106),Z5431,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2521 113),(R Z6688 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3820,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z4793 u72 72),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1870,Z5615,Z1870,Z1870⟩,⟨(R Z2756 u56 56),Z6952,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z533,Z4065,Z533,Z533⟩,⟨Z1395,Z4950,Z1395,Z1395⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6052,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7405 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z748 u16 16),Z4296,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1500,Z5236,Z1500,Z1500⟩,⟨(R u106 Z2279 106),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3337,Z7492,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1034 88),Z4582,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u103 Z1810 103),Z5462,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2554 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z343,Z3876,Z343,Z343⟩,⟨(R u93 Z1292 93),(R Z4820 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1945,Z5674,Z1945,Z1945⟩,⟨(R u63 Z2802 63),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z557,Z4098,Z557,Z557⟩,⟨(R u60 Z1420 60),Z4979,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R u106 Z2184 106) u110 110),Z6148,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u60 Z3054 60),(R (R Z7435 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z883,Z4352,Z883,Z883⟩,⟨Z1553,Z5266,Z1553,Z1553⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6436,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3422,Z7532,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R Z7729 u64 64),(R u65 Z25 65)⟩,⟨Z958,Z4428,Z958,Z958⟩,⟨(R (R Z1629 u16 16) u64 64),Z5342,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6556,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z167,Z3724,Z167,Z167⟩,⟨(R Z1121 u24 24),Z4702,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1835,Z5523,Z1835,Z1835⟩,⟨(R u113 Z2613 113),Z6849,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3994 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,(R Z4857 u72 72),Z1348,Z1348⟩,⟨(R u103 Z2019 103),Z5777,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7206,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R Z591 u16 16),Z4214,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1447,Z5023,Z1447,Z1447⟩,⟨Z2229,Z6244,Z2229,Z2229⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,Z7798,(R u1 Z43 1)⟩,⟨Z992,Z4490,Z992,Z992⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5385,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z6632,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z218,Z3771,Z218,Z218⟩,⟨(R Z1170 u24 24),(R Z4770 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1855,Z5575,Z1855,Z1855⟩,⟨(R u49 Z2694 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4029 u72 72),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1380,Z4928,Z1380,Z1380⟩,⟨(R (R Z2054 u39 39) u56 56),Z5996,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u60 Z2959 60),Z7311,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4262,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1477 29),Z5212,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2251,(R (R Z6316 u16 16) u80 80),Z2251,Z2251⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7477 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1020 88),Z4534,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1765,Z5437,Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R Z6712 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u78 Z293 78),Z3830,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u88 Z1238 88),(R Z4801 u72 72),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5638,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2764 120),(R (R Z7068 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z542,Z4072,Z542,Z542⟩,⟨Z1408,Z4955,Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z6076,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3009 60),(R (R Z7409 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4320,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),Z5242,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2297 45),Z6380,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3357,Z7512,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z4598,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z5471,Z1819,Z1819⟩,⟨(R u113 Z2558 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3880,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1309,(R Z4827 u72 72),Z1309,Z1309⟩,⟨Z1957,Z5696,Z1957,Z1957⟩,⟨(R u120 Z2817 120),Z7086,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z562,Z4104,Z562,Z562⟩,⟨Z1424,Z4986,Z1424,Z1424⟩,⟨Z2189,(R (R Z6173 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u60 Z3061 60),(R (R Z7439 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z901,Z4370,Z901,Z901⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5275,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2382,Z6496,Z2382,Z2382⟩,⟨Z3433,(R Z7538 u64 64),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,Z7550,(R u1 Z5 1)⟩,⟨Z907,Z4386,Z907,Z907⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5301,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2395 45),Z6516,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z147,Z3665,Z147,Z147⟩,⟨(R u93 Z1082 93),Z4603,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z5497,Z1824,Z1824⟩,⟨(R u49 Z2586 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3885,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1323,(R Z4836 u72 72),Z1323,Z1323⟩,⟨(R Z1972 u110 110),Z5715,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2867 120),(R Z7127 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z568,Z4191,Z568,Z568⟩,⟨(R u60 Z1429 60),Z4997,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2209,Z6196,Z2209,Z2209⟩,⟨(R u60 Z3072 60),(R (R Z7444 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3510,Z7735,(R u65 Z30 65)⟩,⟨Z970,Z4446,Z970,Z970⟩,⟨(R u88 Z1641 88),Z5357,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2467,Z6576,Z2467,Z2467⟩⟩,⟨⟨Z182,Z3756,Z182,Z182⟩,⟨(R u88 Z1133 88),(R Z4736 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1842,Z5536,Z1842,Z1842⟩,⟨Z2626,Z6863,Z2626,Z2626⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z4003 u72 72),(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1355,(R Z4870 u72 72),Z1355,Z1355⟩,⟨(R u103 Z2026 103),Z5855,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 Z2887 120),(R (R Z7293 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z605,Z4220,Z605,Z605⟩,⟨(R Z1462 u124 124),Z5049,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2236,Z6268,Z2236,Z2236⟩,⟨(R Z3209 u110 110),(R (R Z7465 u16 16) u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,Z4514,Z1003,Z1003⟩,⟨(R Z1734 u42 42),Z5419,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2512 113),Z6656,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3795,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1181 88),(R Z4775 u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1861,Z5598,Z1861,Z1861⟩,⟨Z2742,(R (R Z6943 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z513,(R Z4043 u72 72),Z513,Z513⟩,⟨Z1388,Z4939,Z1388,Z1388⟩,⟨(R u103 Z2061 103),Z6016,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u106 Z2982 106),(R Z7352 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4278,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1486 93),Z5222,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2262 60),(R (R Z6328 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3323,(R (R Z7484 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1027 88),Z4548,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u103 Z1796 103),Z5445,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2530 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z308,Z3861,Z308,Z308⟩,⟨Z1254,(R Z4808 u72 72),Z1254,Z1254⟩,⟨(R u109 Z1917 109),Z5657,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2775 120),(R (R Z7074 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z547,Z4080,Z547,Z547⟩,⟨Z1413,Z4966,Z1413,Z1413⟩,⟨(R u106 Z2171 106),(R Z6100 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3045,(R (R Z7416 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4330,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),Z5252,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6400 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3392,Z7518,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,Z7580,(R u1 Z18 1)⟩,⟨Z932,Z4399,Z932,Z932⟩,⟨(R u93 Z1590 93),Z5322,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),(R Z6532 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z159,Z3689,Z159,Z159⟩,⟨Z1095,Z4673,Z1095,Z1095⟩,⟨Z1828,Z5511,Z1828,Z1828⟩,⟨(R u49 Z2590 49),(R Z6838 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z3975 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1333,(R Z4843 u72 72),Z1333,Z1333⟩,⟨(R u103 Z2004 103),Z5738,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z7191 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z579,Z4202,Z579,Z579⟩,⟨(R u60 Z1433 60),Z5006,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2214,Z6212,Z2214,Z2214⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7451 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3530,Z7748,(R u1 Z36 1)⟩,⟨Z983,Z4452,Z983,Z983⟩,⟨(R u88 Z1650 88),Z5364,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6592,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R Z189 u72 72),Z3761,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1140,(R Z4740 u72 72),Z1140,Z1140⟩,⟨Z1848,Z5545,Z1848,Z1848⟩,⟨(R u60 Z2648 60),(R (R Z6886 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4014 u72 72),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1362,(R Z4892 u72 72),Z1362,Z1362⟩,⟨Z2030,Z5964,Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4235,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),Z5198,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2240,(R (R Z6293 u16 16) u80 80),Z2240,Z2240⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7469 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3585,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1010 u24 24),Z4518,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u106 Z1749 106),Z5425,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2517 113),(R Z6672 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z259,Z3813,Z259,Z259⟩,⟨Z1200,(R Z4786 u72 72),Z1200,Z1200⟩,⟨Z1866,Z5606,Z1866,Z1866⟩,⟨Z2753,Z6948,Z2753,Z2753⟩⟩,⟨⟨Z519,Z4056,Z519,Z519⟩,⟨Z1392,Z4943,Z1392,Z1392⟩,⟨(R u120 Z2068 120),Z6032,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u106 Z2992 106),(R (R Z7402 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z745 u16 16),Z4292,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1493 93),Z5230,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2273,(R (R Z6341 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3331,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,Z4567,Z1031,Z1031⟩,⟨Z1800,Z5455,Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z340,Z3873,Z340,Z340⟩,⟨Z1278,(R Z4815 u72 72),Z1278,Z1278⟩,⟨Z1937,Z5666,Z1937,Z1937⟩,⟨Z2780,(R (R Z7078 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z554,Z4087,Z554,Z554⟩,⟨(R u60 Z1417 60),Z4973,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2178 106),Z6128,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3049 u124 124),(R (R Z7421 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4347,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5259,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2322 109),Z6424,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3399,Z7522,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R Z7711 u64 64),(R u65 Z22 65)⟩,⟨Z941,Z4422,Z941,Z941⟩,⟨Z1606,Z5335,Z1606,Z1606⟩,⟨Z2435,Z6544,Z2435,Z2435⟩⟩,⟨⟨Z164,Z3718,Z164,Z164⟩,⟨(R Z1117 u24 24),Z4686,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1832,Z5519,Z1832,Z1832⟩,⟨(R u113 Z2604 113),Z6842,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3986 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,(R Z4850 u72 72),Z1344,Z1344⟩,⟨(R u103 Z2009 103),Z5756,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7200 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4210,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1442,Z5015,Z1442,Z1442⟩,⟨Z2223,Z6228,Z2223,Z2223⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7455 u16 16) u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3538,Z7776,(R u1 Z40 1)⟩,⟨Z988,Z4471,Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5377,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z6608,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3765,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1164,(R Z4746 u72 72),Z1164,Z1164⟩,⟨Z1852,Z5554,Z1852,Z1852⟩,⟨(R u120 Z2673 120),(R (R Z6933 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4026 u72 72),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1375,Z4924,Z1375,Z1375⟩,⟨Z2048,Z5980,Z2048,Z2048⟩,⟨(R u60 Z2947 60),Z7307,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z616 u80 80),Z4248,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1473 29),Z5209,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2248 60),(R (R Z6309 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u120 Z3305 120),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z88,Z88⟩,⟨(R u88 Z1016 88),Z4530,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u106 Z1756 106),Z5432,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2522,Z6692,Z2522,Z2522⟩⟩,⟨⟨(R u78 Z282 78),Z3821,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u88 Z1232 88),(R Z4794 u72 72),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1871,Z5619,Z1871,Z1871⟩,⟨(R Z2757 u56 56),Z6953,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z536,Z4066,Z536,Z536⟩,⟨Z1396,Z4952,Z1396,Z1396⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6060,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7406 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z767,Z4306,Z767,Z767⟩,⟨(R u29 Z1501 29),Z5237,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u106 Z2281 106),Z6352,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3339,Z7494,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1035,Z4583,Z1035,Z1035⟩,⟨Z1811,Z5464,Z1811,Z1811⟩,⟨(R u113 Z2555 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3877,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1293 93),(R Z4821 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1946,Z5675,Z1946,Z1946⟩,⟨(R u63 Z2805 63),Z7082,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z558,Z4099,Z558,Z558⟩,⟨Z1421,Z4980,Z1421,Z1421⟩,⟨(R (R u106 Z2185 106) u110 110),Z6152,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u60 Z3055 60),(R (R Z7436 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z894,Z4362,Z894,Z894⟩,⟨(R u29 Z1554 29),Z5268,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),Z6440,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3424,Z7533,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R Z7731 u64 64),(R u65 Z26 65)⟩,⟨Z959,Z4429,Z959,Z959⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5346,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6560,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z175,Z3733,Z175,Z175⟩,⟨(R u88 Z1122 88),Z4703,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1836,Z5526,Z1836,Z1836⟩,⟨(R u113 Z2614 113),Z6850,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z455 u77 77),(R Z3996 u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1349,(R Z4859 u72 72),Z1349,Z1349⟩,⟨(R u103 Z2021 103),Z5781,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2883 120),Z7208,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z593,Z4215,Z593,Z593⟩,⟨Z1451,Z5024,Z1451,Z1451⟩,⟨Z2230,Z6252,Z2230,Z2230⟩,⟨(R Z3183 u61 61),(R (R Z7461 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3560,(R Z7831 u64 64),(R u1 Z44 1)⟩,⟨Z993,Z4491,Z993,Z993⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5403,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z6636,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1172 u24 24),(R Z4771 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1856,Z5579,Z1856,Z1856⟩,⟨(R u113 Z2713 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z502 78),(R Z4030 u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1382,Z4931,Z1382,Z1382⟩,⟨(R (R Z2055 u39 39) u56 56),Z6000,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u60 Z2961 60),Z7313,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4266,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1478 29),Z5213,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u60 Z2252 60),(R (R Z6317 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3317,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1021 88),Z4535,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1786 u39 39),Z5438,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2526 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3854,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z4802 u72 72),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u109 Z1905 109),Z5641,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2771 120),(R (R Z7069 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z543,Z4074,Z543,Z543⟩,⟨Z1409,Z4957,Z1409,Z1409⟩,⟨(R u106 Z2164 106),Z6080,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 Z3011 63),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4322,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1507 29),Z5245,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2298 45),Z6384,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3359,Z7513,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1051 29),Z4599,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1820,Z5475,Z1820,Z1820⟩,⟨Z2575,(R (R Z6788 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z354,Z3881,Z354,Z354⟩,⟨Z1315,(R Z4828 u72 72),Z1315,Z1315⟩,⟨Z1962,Z5700,Z1962,Z1962⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7088,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z563,Z4114,Z563,Z563⟩,⟨Z1425,Z4989,Z1425,Z1425⟩,⟨Z2197,(R (R Z6176 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u60 Z3062 60),(R (R Z7440 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z902,Z4374,Z902,Z902⟩,⟨(R u29 Z1564 29),Z5279,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z6500,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3434,Z7546,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3464,(R Z7551 u64 64),(R u1 Z7 1)⟩,⟨Z920,Z4388,Z920,Z920⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5305,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6524,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z148,Z3671,Z148,Z148⟩,⟨(R u93 Z1083 93),Z4604,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z5501,Z1825,Z1825⟩,⟨(R u49 Z2587 49),Z6795,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3886,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1327,(R Z4838 u72 72),Z1327,Z1327⟩,⟨(R Z1974 u110 110),Z5719,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 Z2868 120),(R Z7187 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z569,Z4194,Z569,Z569⟩,⟨Z1430,Z5000,Z1430,Z1430⟩,⟨Z2210,Z6200,Z2210,Z2210⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7445 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3512,(R Z7740 u64 64),(R u65 Z31 65)⟩,⟨Z972,Z4447,Z972,Z972⟩,⟨(R u88 Z1643 88),Z5358,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2469,Z6580,Z2469,Z2469⟩⟩,⟨⟨Z183,Z3758,Z183,Z183⟩,⟨(R u88 Z1134 88),(R Z4737 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1845,Z5537,Z1845,Z1845⟩,⟨Z2628,(R Z6868 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u78 Z486 78),(R Z4006 u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1356,(R Z4871 u72 72),Z1356,Z1356⟩,⟨(R u103 Z2027 103),Z5874,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u49 Z2895 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z606,Z4230,Z606,Z606⟩,⟨(R Z1463 u124 124),Z5195,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2237,Z6272,Z2237,Z2237⟩,⟨(R u63 Z3229 63),(R (R Z7466 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,Z4515,Z1004,Z1004⟩,⟨Z1735,Z5420,Z1735,Z1735⟩,⟨(R u113 Z2513 113),Z6660,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3799,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1187,(R Z4778 u72 72),Z1187,Z1187⟩,⟨Z1862,Z5599,Z1862,Z1862⟩,⟨Z2743,(R (R Z6944 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z516,(R Z4044 u72 72),Z516,Z516⟩,⟨Z1389,Z4940,Z1389,Z1389⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6020,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u106 Z2989 106),(R (R Z7398 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4280,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u93 Z1488 93),Z5224,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u106 Z2269 106),(R (R Z6332 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3325,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3620,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1028 88),Z4555,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u103 Z1797 103),Z5448,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2531 49),Z6766,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z314,Z3863,Z314,Z314⟩,⟨(R u29 Z1255 29),(R Z4811 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1924,Z5658,Z1924,Z1924⟩,⟨(R u120 Z2776 120),(R (R Z7075 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z548,Z4083,Z548,Z548⟩,⟨Z1414,Z4968,Z1414,Z1414⟩,⟨(R u106 Z2172 106),Z6104,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7417 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4332,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),Z5253,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2318 109),Z6408,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3394,Z7519,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R Z7587 u64 64),(R u65 Z19 65)⟩,⟨Z933,Z4402,Z933,Z933⟩,⟨(R u93 Z1591 93),Z5328,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6536,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z160,Z3690,Z160,Z160⟩,⟨Z1102,Z4675,Z1102,Z1102⟩,⟨Z1829,Z5512,Z1829,Z1829⟩,⟨(R u49 Z2591 49),Z6839,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,(R Z3982 u72 72),Z406,Z406⟩,⟨Z1335,(R Z4844 u72 72),Z1335,Z1335⟩,⟨(R u103 Z2006 103),Z5741,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z7192 u16 16) u80 80),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z580,Z4203,Z580,Z580⟩,⟨Z1434,Z5007,Z1434,Z1434⟩,⟨Z2215,Z6216,Z2215,Z2215⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,(R Z7753 u64 64),(R u1 Z37 1)⟩,⟨Z984,Z4462,Z984,Z984⟩,⟨(R Z1655 u80 80),Z5367,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6596,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨(R Z190 u72 72),Z3762,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1146,(R Z4741 u72 72),Z1146,Z1146⟩,⟨Z1849,Z5546,Z1849,Z1849⟩,⟨(R Z2651 u56 56),(R (R Z6902 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4015 u72 72),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1368,(R Z4896 u72 72),Z1368,Z1368⟩,⟨Z2041,Z5968,Z2041,Z2041⟩,⟨(R u113 Z2928 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4236,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1469 29),Z5202,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,(R (R Z6296 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7470 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1011 u24 24),Z4519,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1751,Z5426,Z1751,Z1751⟩,⟨(R u113 Z2518 113),Z6676,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z263,Z3816,Z263,Z263⟩,⟨(R u88 Z1228 88),(R Z4787 u72 72),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1867,Z5608,Z1867,Z1867⟩,⟨Z2754,Z6949,Z2754,Z2754⟩⟩,⟨⟨Z522,Z4058,Z522,Z522⟩,⟨Z1393,Z4946,Z1393,Z1393⟩,⟨(R u120 Z2070 120),Z6036,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2994 u124 124),(R (R Z7403 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4294,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1495 93),Z5233,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2275,(R (R Z6344 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3333,Z7490,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1032 88),Z4568,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u103 Z1808 103),Z5458,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3874,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1281 93),(R Z4816 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1940,Z5667,Z1940,Z1940⟩,⟨Z2785,(R (R Z7079 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z555,Z4088,Z555,Z555⟩,⟨Z1418,Z4974,Z1418,Z1418⟩,⟨(R u106 Z2182 106),Z6132,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4350,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z5262,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2323 109),Z6428,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3413,Z7524,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,Z7716,(R u65 Z23 65)⟩,⟨Z942,Z4426,Z942,Z942⟩,⟨(R (R Z1627 u16 16) u24 24),Z5340,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2456 u64 64),Z6548,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z165,Z3719,Z165,Z165⟩,⟨(R Z1118 u24 24),Z4687,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1833,Z5521,Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R Z6847 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3990 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1346,(R Z4853 u72 72),Z1346,Z1346⟩,⟨(R u103 Z2010 103),Z5759,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2880 120),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z588 u16 16),Z4211,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1444,Z5016,Z1444,Z1444⟩,⟨Z2224,(R (R Z6233 u16 16) u80 80),Z2224,Z2224⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7456 u16 16) u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3539,(R Z7781 u64 64),(R u1 Z41 1)⟩,⟨Z989,Z4474,Z989,Z989⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5380,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6620,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,(R Z4749 u72 72),Z1167,Z1167⟩,⟨Z1853,Z5557,Z1853,Z1853⟩,⟨(R Z2678 u124 124),(R (R Z6935 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),(R Z4027 u72 72),(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1376,Z4926,Z1376,Z1376⟩,⟨(R (R Z2051 u39 39) u56 56),Z5988,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u60 Z2950 60),Z7309,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4254,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1474 29),Z5210,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2249,(R (R Z6312 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3306,(R (R Z7474 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1017,Z4531,Z1017,Z1017⟩,⟨(R u106 Z1758 106),Z5433,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2523 49),Z6704,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3823,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z4799 u72 72),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u45 Z1879 45),Z5620,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 Z2762 120),Z7009,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z539,Z4070,Z539,Z539⟩,⟨Z1406,Z4953,Z1406,Z1406⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6064,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7407 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4314,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1502 29),Z5238,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u106 Z2283 106),Z6360,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3351,Z7495,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1039,Z4584,Z1039,Z1039⟩,⟨Z1815,Z5467,Z1815,Z1815⟩,⟨(R u113 Z2556 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3878,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1304,(R Z4824 u72 72),Z1304,Z1304⟩,⟨Z1948,Z5678,Z1948,Z1948⟩,⟨(R (R Z2810 u39 39) u56 56),Z7084,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z560,Z4100,Z560,Z560⟩,⟨(R u60 Z1422 60),Z4981,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6160,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u60 Z3056 60),(R (R Z7437 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z895,Z4363,Z895,Z895⟩,⟨(R u29 Z1555 29),Z5271,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),Z6444,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3427,Z7536,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R Z7732 u64 64),(R u65 Z27 65)⟩,⟨Z960,Z4430,Z960,Z960⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5347,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6564,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z176,Z3735,Z176,Z176⟩,⟨(R u88 Z1124 88),Z4704,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1837,Z5527,Z1837,Z1837⟩,⟨(R u113 Z2615 113),(R Z6855 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,(R Z3998 u72 72),Z459,Z459⟩,⟨Z1351,(R Z4862 u72 72),Z1351,Z1351⟩,⟨(R u103 Z2022 103),Z5802,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7209,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z599,Z4216,Z599,Z599⟩,⟨Z1453,Z5027,Z1453,Z1453⟩,⟨Z2232,Z6256,Z2232,Z2232⟩,⟨Z3202,(R (R Z7462 u16 16) u80 80),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3561,(R Z7832 u64 64),(R u1 Z45 1)⟩,⟨Z997,Z4494,Z997,Z997⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5406,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z6644,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1175 88),(R Z4772 u72 72),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1857,Z5587,Z1857,Z1857⟩,⟨(R u113 Z2714 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),(R Z4031 u72 72),(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1383,Z4932,Z1383,Z1383⟩,⟨(R u103 Z2057 103),Z6004,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2964,Z7314,Z2964,Z2964⟩⟩,⟨⟨(R u78 Z714 78),Z4270,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5216,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 Z2259 60),(R (R Z6320 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3318,(R (R Z7479 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1022 88),Z4536,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1788 u39 39),Z5441,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2527 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z4803 u72 72),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u109 Z1906 109),Z5645,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2772 120),(R (R Z7071 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z544,Z4075,Z544,Z544⟩,⟨Z1410,Z4960,Z1410,Z1410⟩,⟨(R u106 Z2165 106),Z6084,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u63 Z3012 63),(R (R Z7412 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z776 u77 77),Z4324,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1509 29),Z5247,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2301 45),Z6388,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3361,Z7515,Z3361,Z3361⟩⟩⟩,⟨⟨⟨Z139,Z3654,Z139,Z139⟩,⟨(R u93 Z1070 93),Z4600,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,Z5476,Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z357,Z3882,Z357,Z357⟩,⟨Z1316,(R Z4829 u72 72),Z1316,Z1316⟩,⟨Z1963,Z5708,Z1963,Z1963⟩,⟨(R u120 Z2820 120),Z7089,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z564,Z4115,Z564,Z564⟩,⟨(R u60 Z1426 60),Z4991,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2198,Z6180,Z2198,Z2198⟩,⟨(R u60 Z3066 60),(R (R Z7441 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z904,Z4378,Z904,Z904⟩,⟨(R u29 Z1565 29),Z5280,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6504,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3437,Z7547,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32332 ok32332)
