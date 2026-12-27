import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s38293 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3195149) (lf 8707655914397899292686) (lf 90119)) (node (lf 10773348923201055662114) (lf 7527046280379342618640) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1466539) (lf 9298113863140357341214) (lf 1466539) (lf 1466539)) (node (lf 696345) (lf 1107970730014720014) (lf 696345) (lf 696345))) (node (node (lf 13758603405) (lf 3440955) (lf 1153055655092715542) (lf 13758603405)) (node (lf 97318390292645) (lf 6641539518842936737816) (lf 97318390292645) (lf 97318390292645)) (node (lf 97926681115943860034904130) (lf 7896026213243641315372) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 140752589652176) (lf 891809493645049904) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 46731190509587) (lf 3449251) (lf 7231916401692590342182) (lf 46731190509587)) (node (lf 91880723694654925561987088) (lf 10201186328) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5302231115) (lf 123157382692916) (lf 5302231115) (lf 5302231115)) (node (lf 15638233288) (lf 9002650693891923230728) (lf 15638233288) (lf 15638233288))) (node (node (lf 84122707067016) (lf 116553870327875) (lf 1153055657374416952) (lf 84122707067016)) (node (lf 101717107957911) (lf 9298059818845317169180) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 14362001486) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577650871) (lf 9076861008551869251592) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1613989) (lf 3293461) (lf 8560027921910960783380) (lf 1613989)) (node (lf 126456052433063) (lf 819734302253563920) (lf 126456052433063) (lf 126456052433063)) (node (lf 12953559213) (lf 900815587817930792) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 738672804676984854) (lf 1728667) (lf 1728667))) (node (node (lf 11678122127) (lf 3211591) (lf 7674638258362913259556) (lf 11678122127)) (node (lf 8707709976289488486540) (lf 954846689523728408) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 43435608825863) (lf 963864884029276204) (lf 43435608825863) (lf 43435608825863)) (node (lf 7315726437) (lf 891820488761327684) (lf 7315726437) (lf 7315726437))) (node (node (lf 14295474325) (lf 918813493921603600) (lf 8781587019075087368230) (lf 14295474325)) (node (lf 3691421747) (lf 7526983236581629083676) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939107644646129676) (lf 7896107289032050409536) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590605) (lf 8707601867903835865096) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 103914386137229) (lf 6715299469142098378768) (lf 1153035867104346182) (lf 103914386137229)) (node (lf 9076653869361651925142) (lf 138548935098396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852433477) (lf 130852286586990) (lf 7852433477) (lf 7852433477)) (node (lf 2072701) (lf 7305649320498383061004) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740205143287027277830) (lf 3309861) (lf 8560226080294565445652) (lf 9740205143287027277830)) (node (lf 57727649128485) (lf 918813494055895056) (lf 57727649128485) (lf 57727649128485)) (node (lf 4228243487) (lf 1135012667535654952) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 792723704772952100) (lf 16980386013) (lf 16980386013))) (node (node (lf 44531361882121) (lf 3424597) (lf 7305793448880598712356) (lf 44531361882121)) (node (lf 91277957880799342247591950) (lf 95667712540696) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5436416071) (lf 7822338317239982850094) (lf 5436416071) (lf 5436416071)) (node (lf 15906676901) (lf 1062963871671484496) (lf 15906676901) (lf 15906676901))) (node (node (lf 118209782161559) (lf 918820090991370268) (lf 8560181059691454447664) (lf 118209782161559)) (node (lf 93091568007182266614972436) (lf 1134992876326158364) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8117504253868195217548) (lf 8265105220901695832128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 8560081958509419560968) (lf 7986913395) (lf 7986913395))) (node (node (lf 999903581552459926) (lf 7379400270195359711248) (lf 1153056760375722092) (lf 999903581552459926)) (node (lf 4362543157) (lf 7822203200455068467230) (lf 4362543157) (lf 4362543157)) (node (lf 1098999269653250196) (lf 1107970729612066824) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248936127) (lf 7674674273965792755724) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 42334217674763) (lf 3211569) (lf 8560027923010472411158) (lf 42334217674763)) (node (lf 1417261) (lf 702645107438092312) (lf 1417261) (lf 1417261)) (node (lf 141300197744817) (lf 14362001448) (lf 141300197744817) (lf 141300197744817)) (node (lf 1843423) (lf 792724804284579878) (lf 1843423) (lf 1843423))) (node (node (lf 114910844559501) (lf 3342697) (lf 8781587017975575740452) (lf 114910844559501)) (node (lf 8781505959783715651750) (lf 7822284261949826400280) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912455614661) (lf 7527136372163099492404) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 140753461534830) (lf 16577798375) (lf 16577798375))) (node (node (lf 3825410071) (lf 105558351306816) (lf 7674737348549831868472) (lf 3825410071)) (node (lf 6936804533563976614036) (lf 9297969746852769595420) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 100948774286038799349235726) (lf 9298113886230101524552) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664576181) (lf 1153029265873731592) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 4362313745) (lf 774698303698042896) (lf 4362313745) (lf 4362313745)) (node (lf 105565532897432) (lf 864777995108745246) (lf 105565532897432) (lf 105565532897432)) (node (lf 1108003719927611542) (lf 1107970729880502284) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3318163) (lf 6051207674188580175886) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 1153035863346249742) (lf 286739)) (node (lf 15369412773) (lf 94567664025616) (lf 15369412773) (lf 15369412773)) (node (lf 1548349) (lf 9298167906335885885470) (lf 1548349) (lf 1548349)) (node (lf 12691792315561036808216) (lf 747682760227078164) (lf 12691792315561036808216) (lf 12691792315561036808216))) (node (node (lf 1171471) (lf 3375425) (lf 7231871364596804927524) (lf 1171471)) (node (lf 130303739125901) (lf 7526983234382605828120) (lf 130303739125901) (lf 130303739125901)) (node (lf 11953940565911115702338) (lf 105564659515436) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 827459) (lf 1071953478740197424) (lf 827459) (lf 827459))) (node (node (lf 46732801155093) (lf 3391869) (lf 9002803832771928522790) (lf 46732801155093)) (node (lf 11215908654132547092496) (lf 9298113859841822457880) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 44535388921925) (lf 105565330604086) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 6493920521460625080328) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269787) (lf 14227767363) (lf 9002902928456405270596) (lf 1269787)) (node (lf 135802505339063) (lf 8265060165114212745244) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159329734856) (lf 8265105231896812109908) (lf 123159329734856) (lf 123159329734856)) (node (lf 974965) (lf 8559928838321111941132) (lf 974965) (lf 974965)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 6494001592850987663380) (lf 2617319431)) (node (lf 26940786663461) (lf 7379562399781945344016) (lf 26940786663461) (lf 26940786663461)) (node (lf 12685058205) (lf 1008901980485435432) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 792718756635082774) (lf 6510321749) (lf 6510321749))) (node (node (lf 9346855575561) (lf 3342663) (lf 9002803831672416895012) (lf 9346855575561)) (node (lf 26941189349415) (lf 7084324427007554584600) (lf 26941189349415) (lf 26941189349415)) (node (lf 98531217821732469624815622) (lf 8265105209906579554348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 1071964473856475204) (lf 7852630117) (lf 7852630117))) (node (node (lf 1237015) (lf 9664225296) (lf 9003074048749571244070) (lf 1237015)) (node (lf 133053122248883) (lf 86871887822876) (lf 133053122248883) (lf 133053122248883)) (node (lf 114912724082829) (lf 918839882334961728) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413930598572) (lf 6494001586253917896712) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 990895282651873420) (lf 684626313432203280) (lf 8707908152260916215888) (lf 990895282651873420)) (node (lf 1515577) (lf 864777994169024542) (lf 1515577) (lf 1515577)) (node (lf 102762974726246480931749908) (lf 698140414741495816) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 114852565098911132447113276) (lf 8781388846397831544844) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9740205152083657228297) (lf 3227943) (lf 8707908119275567382548) (lf 9740205152083657228297)) (node (lf 31339370061833) (lf 963849490866487312) (lf 31339370061833) (lf 31339370061833)) (node (lf 1581247) (lf 1008916274136809512) (lf 1581247) (lf 1581247)) (node (lf 14832803997) (lf 891802890870751259) (lf 14832803997) (lf 14832803997))) (node (node (lf 3288473609) (lf 3391835) (lf 8781532974780047196196) (lf 3288473609)) (node (lf 97318524510351) (lf 7527082313574408159256) (lf 97318524510351) (lf 97318524510351)) (node (lf 4899528713) (lf 11677581358) (lf 4899528713) (lf 4899528713)) (node (lf 1892455) (lf 1071984265065775208) (lf 1892455) (lf 1892455))) (node (node (lf 117659959230615) (lf 810734798842003486) (lf 9076843016143592292400) (lf 117659959230615)) (node (lf 99517816152213) (lf 774704903049543708) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898083468) (lf 9298167925027583557696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662515) (lf 1153018270757289992) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080612369) (lf 85771570872336) (lf 2080612369) (lf 2080612369)) (node (lf 35737953443865) (lf 6715425577628246376478) (lf 35737953443865) (lf 35737953443865)) (node (lf 7986667591) (lf 698140415009931276) (lf 7986667591) (lf 7986667591)) (node (lf 140753462083774) (lf 9002839847275296391180) (lf 140753462083774) (lf 140753462083774)))) (node (node (node (lf 42334217805837) (lf 3375413) (lf 9076536757075279380502) (lf 42334217805837)) (node (lf 59926403964965) (lf 7084252369413516525592) (lf 59926403964965) (lf 59926403964965)) (node (lf 141300197695665) (lf 7084333445201925619756) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826975) (lf 891803996086911014) (lf 1826975) (lf 1826975))) (node (node (lf 7674638247921714299016) (lf 3309933) (lf 8707908128071660404772) (lf 7674638247921714299016)) (node (lf 8781505959233624260750) (lf 9298023787849274884120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912455614601) (lf 105565196386356) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 5239505895649074839560) (lf 16040911047) (lf 16040911047))) (node (node (lf 31337759285257) (lf 1135012667535679552) (lf 8781587028970692018232) (lf 31337759285257)) (node (lf 9002857884217955877012) (lf 7379562406379015110684) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 44535523156041) (lf 138551887888456) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135041812513980628) (lf 8781541966586139164680) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6509764625) (lf 900799095143464976) (lf 6509764625) (lf 6509764625)) (node (lf 1007677) (lf 9298023791147809767454) (lf 1007677) (lf 1007677)) (node (lf 5839167561) (lf 738675560569667598) (lf 5839167561) (lf 5839167561)) (node (lf 3449251) (lf 7231862345302922264590) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1220745) (lf 3260687) (lf 6051207677487115059220) (lf 1220745)) (node (lf 56628540153895) (lf 783705505234534416) (lf 56628540153895) (lf 56628540153895)) (node (lf 8389140541) (lf 864785690750451752) (lf 8389140541) (lf 8389140541)) (node (lf 1827037) (lf 882790749048438804) (lf 1827037) (lf 1827037))) (node (node (lf 43433863667727) (lf 3547567) (lf 8707610890496253411364) (lf 43433863667727)) (node (lf 103915728511117) (lf 8264852997332330070040) (lf 103915728511117) (lf 103915728511117)) (node (lf 15369576645) (lf 109962706092076) (lf 15369576645) (lf 15369576645)) (node (lf 1892581) (lf 882806692436803640) (lf 1892581) (lf 1892581))) (node (node (lf 10182981059645553180693) (lf 3506557) (lf 8707691956389057855526) (lf 10182981059645553180693)) (node (lf 106114751766673) (lf 123155503644696) (lf 106114751766673) (lf 106114751766673)) (node (lf 59928820162629) (lf 12214452278) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 8781316786604770230280) (lf 15772246187) (lf 15772246187))) (node (node (lf 1302683) (lf 15033172035) (lf 9076734940747651481668) (lf 1302683)) (node (lf 100617327796375) (lf 10469621788) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839167571) (lf 138552693194836) (lf 5839167571) (lf 5839167571)) (node (lf 958569) (lf 8559955859918876213260) (lf 958569) (lf 958569)))) (node (node (node (lf 4764852231) (lf 3440927) (lf 8560081965106489327636) (lf 4764852231)) (node (lf 31339370061863) (lf 8265006115321614434320) (lf 31339370061863) (lf 31339370061863)) (node (lf 16980091037) (lf 954862082686615592) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 1062934734277804054) (lf 6241820749) (lf 6241820749))) (node (node (lf 1140973577) (lf 3359055) (lf 7305739405685070168100) (lf 1140973577)) (node (lf 34637904994319) (lf 7895981166252251250712) (lf 34637904994319) (lf 34637904994319)) (node (lf 15436677319) (lf 98967723868206) (lf 15436677319) (lf 15436677319)) (node (lf 7852564517) (lf 936857584546742342) (lf 7852564517) (lf 7852564517))) (node (node (lf 47832447000599) (lf 864774695835664408) (lf 7305739412282139934768) (lf 47832447000599)) (node (lf 33538930286629) (lf 864776894657396764) (lf 33538930286629) (lf 33538930286629)) (node (lf 130306155323589) (lf 963875879145553984) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 8707610875103090622472) (lf 1957999) (lf 1957999))) (node (node (lf 4228112399) (lf 83572547584016) (lf 9076861048134287851600) (lf 4228112399)) (node (lf 3825655861) (lf 1134993975837786142) (lf 3825655861) (lf 3825655861)) (node (lf 121510330671253) (lf 828747552714588168) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304224653533) (lf 8560036924712169029644) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 110511187435657) (lf 3457321) (lf 1153051256911921172) (lf 110511187435657)) (node (lf 89464347826474012186542088) (lf 116557896908816) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12819226783) (lf 13690830888) (lf 12819226783) (lf 12819226783)) (node (lf 9298167940976408625308) (lf 936838892849070116) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 79724190736521) (lf 3539291) (lf 8560181053094384680996) (lf 79724190736521)) (node (lf 131403519221927) (lf 9297969744653746339864) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535120437257) (lf 116559910174766) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1071986464089030764) (lf 7047274535) (lf 7047274535))) (node (node (lf 1677910037) (lf 10603749406) (lf 1153051258790969392) (lf 1677910037)) (node (lf 103916265447573) (lf 7084333436405832597532) (lf 103916265447573) (lf 103916265447573)) (node (lf 61028331806791) (lf 7896125307828606435400) (lf 61028331806791) (lf 61028331806791)) (node (lf 1108019665060905138) (lf 8560117987306438590472) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 4362330137) (lf 6715326490739862650896) (lf 4362330137) (lf 4362330137)) (node (lf 94298575369917379513745432) (lf 7822230222052832739358) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 135804116164807) (lf 828747552983023628) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248821441) (lf 8560226075896518934540) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9887797121271134814221) (lf 3506485) (lf 1153022669743390742) (lf 9887797121271134814221)) (node (lf 59926672416781) (lf 7822122132363240767512) (lf 59926672416781) (lf 59926672416781)) (node (lf 1153027620231119024) (lf 95669054717996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 794705) (lf 1071947981182058534) (lf 794705) (lf 794705))) (node (node (lf 3422724115) (lf 3285391) (lf 1153049058962374692) (lf 3422724115)) (node (lf 26941189365777) (lf 109961363914776) (lf 26941189365777) (lf 26941189365777)) (node (lf 128106595131529) (lf 109963242962996) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 6789032397843495747592) (lf 15503777959) (lf 15503777959))) (node (node (lf 204809) (lf 1135017065582231619) (lf 8781695115361749106744) (lf 204809)) (node (lf 65424767508519) (lf 7896071240443822080028) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750395977) (lf 9298113888429124780108) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041811574325428) (lf 8781587002582412951560) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10625756948515482959888) (lf 963849490866176016) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 94905178124558540946620442) (lf 8265060166213724373022) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 794711) (lf 882790748645785614) (lf 794711) (lf 794711)) (node (lf 3383707) (lf 8707601871202370748430) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1351821) (lf 3522835) (lf 6789140490831622602772) (lf 1351821)) (node (lf 88859811120682653817520134) (lf 7822230214356251344912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4094009373) (lf 954857684640038952) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 1062934734143586324) (lf 1827027) (lf 1827027))) (node (node (lf 81605370723245044590043142) (lf 3260741) (lf 1153012775078117412) (lf 81605370723245044590043142)) (node (lf 130304812884109) (lf 783709901133512728) (lf 130304812884109) (lf 130304812884109)) (node (lf 1026937276964864197) (lf 7896125292435443646508) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1990887) (lf 1062950677531951160) (lf 1990887) (lf 1990887))) (node (node (lf 12147957909) (lf 711647910458277904) (lf 1153022670817132582) (lf 12147957909)) (node (lf 864788446912544912) (lf 6420178592157042720796) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100344827939109294114947140) (lf 123157516910646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 6493992579054663139336) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6241361933) (lf 684626310882066448) (lf 9003074065242245660740) (lf 6241361933)) (node (lf 135802505322663) (lf 8265105201110486532124) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 85221681618958) (lf 1744981) (lf 1744981)) (node (lf 1693418338862825528) (lf 6125057699778824273932) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1122313) (lf 3178789) (lf 8560172037099036901396) (lf 1122313)) (node (lf 57728185999399) (lf 900799095546380304) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592303) (lf 954868679756480552) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 140747891458070) (lf 6241755165) (lf 6241755165))) (node (node (lf 5435957263) (lf 3211601) (lf 8781478931584518651940) (lf 5435957263)) (node (lf 34637770711055) (lf 7084333434206809341976) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535120453701) (lf 105564793733166) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 1098987171132375110) (lf 15638241477) (lf 15638241477))) (node (node (lf 84023517546404981246148614) (lf 963853888912908312) (lf 9076626843361478115376) (lf 84023517546404981246148614)) (node (lf 64324987297813) (lf 954848888546983964) (lf 64324987297813) (lf 64324987297813)) (node (lf 121509793800333) (lf 7896161332227578953792) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943791) (lf 6789194527430081380360) (lf 16040943791) (lf 16040943791))) (node (node (lf 86441664369572064459407374) (lf 6346382602065745772560) (lf 9003083094431732973676) (lf 86441664369572064459407374)) (node (lf 3825655849) (lf 7895981169550786134046) (lf 3825655849) (lf 3825655849)) (node (lf 990909030104334484) (lf 1044920334828765192) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1139544861982818492) (lf 8707655913298387664908) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 5033287691) (lf 3457325) (lf 6789140491931134230550) (lf 5033287691)) (node (lf 11745468587) (lf 123154966773776) (lf 11745468587) (lf 11745468587)) (node (lf 4362543153) (lf 1008922871206674472) (lf 4362543153) (lf 4362543153)) (node (lf 6376054863) (lf 1071946881670430756) (lf 6376054863) (lf 6376054863))) (node (node (lf 114908697059465) (lf 3195235) (lf 9076689887159191650340) (lf 114908697059465)) (node (lf 131403384971407) (lf 100065759117336) (lf 131403384971407) (lf 131403384971407)) (node (lf 7047094345) (lf 138550143057966) (lf 7047094345) (lf 7047094345)) (node (lf 7986798663) (lf 1108015258960576620) (lf 7986798663) (lf 7986798663))) (node (node (lf 3825410071) (lf 954862082686738484) (lf 8560172056890246201400) (lf 3825410071)) (node (lf 134702591025301) (lf 7084360458003596869660) (lf 134702591025301) (lf 134702591025301)) (node (lf 61028197556295) (lf 13422411848) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389566549) (lf 7305793433487435923464) (lf 8389566549) (lf 8389566549))) (node (node (lf 6510092319) (lf 711647911196475408) (lf 6510092319) (lf 6510092319)) (node (lf 106115288703129) (lf 7822239229252087496734) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116066455) (lf 1044920335097200652) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 9003056020057410568204) (lf 3187075) (lf 3187075)))) (node (node (node (lf 95118293082253) (lf 3473719) (lf 1153035863883120662) (lf 95118293082253)) (node (lf 90673421184014633310388236) (lf 9297861658262689251352) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 614467) (lf 7527082324569524437036) (lf 614467) (lf 614467)) (node (lf 123709958095056) (lf 828759092217905179) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 82814444134824463330082835) (lf 3424627) (lf 1153051257985663012) (lf 82814444134824463330082835)) (node (lf 35737416605737) (lf 112160387203096) (lf 35737416605737) (lf 35737416605737)) (node (lf 8560226109437932765320) (lf 7896161325630509187124) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108541542600) (lf 8781280757807751200776) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 101715094462613) (lf 963882476215304259) (lf 9003074058645175894072) (lf 101715094462613)) (node (lf 93696104730989123407855638) (lf 900805692616146972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396576851988690042896) (lf 9298167931624653324364) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577880279) (lf 9003056017858387312648) (lf 16577880279) (lf 16577880279))) (node (node (lf 319523) (lf 6641602564839673528336) (lf 319523) (lf 319523)) (node (lf 1548443) (lf 10603839518) (lf 1548443) (lf 1548443)) (node (lf 6510256201) (lf 1062934733740933134) (lf 6510256201) (lf 6510256201)) (node (lf 3260681) (lf 1153011674090078222) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155655) (lf 3244301) (lf 9002803819577788989454) (lf 155655)) (node (lf 10773348927599102173218) (lf 774698305979777040) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1466523) (lf 117658348077086) (lf 1466523) (lf 1466523)) (node (lf 794697) (lf 140747891392526) (lf 794697) (lf 794697))) (node (node (lf 13758734477) (lf 3473723) (lf 1153056754604359702) (lf 13758734477)) (node (lf 97318390292621) (lf 6715326495137909162008) (lf 97318390292621) (lf 97318390292621)) (node (lf 11953868503918762827842) (lf 100067101294636) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 843877) (lf 936845489918836784) (lf 843877) (lf 843877))) (node (node (lf 46732801122323) (lf 3187075) (lf 7674638259462424887334) (lf 46732801122323)) (node (lf 11215841098488869093392) (lf 7896161310237346398232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15772262603) (lf 9298167918430513791028) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 1152999579059339272) (lf 1925227) (lf 1925227))) (node (node (lf 101165338640532) (lf 117653516173347) (lf 8560181070686570725444) (lf 101165338640532)) (node (lf 135802102669491) (lf 918820091125661724) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912724066449) (lf 15033172046) (lf 114912724066449) (lf 114912724066449)) (node (lf 135805189939383) (lf 6051171644292049518604) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 882795696851353736) (lf 3162391) (lf 8781388850795878055956) (lf 882795696851353736)) (node (lf 15436464295) (lf 7896026197850478526480) (lf 15436464295) (lf 15436464295)) (node (lf 12953559197) (lf 918829986595848232) (lf 12953559197) (lf 12953559197)) (node (lf 1663131) (lf 738675561106538518) (lf 1663131) (lf 1663131))) (node (node (lf 95668115996815) (lf 3227975) (lf 8560081973902582349860) (lf 95668115996815)) (node (lf 8707709974640019669132) (lf 963853888912687128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 98531217821735768226848834) (lf 11543363628) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 936856485035114564) (lf 7852597349) (lf 7852597349))) (node (node (lf 117110136348821) (lf 79170072240144) (lf 8707908129171172032550) (lf 117110136348821)) (node (lf 3557187603) (lf 711654508266242076) (lf 3557187603) (lf 3557187603)) (node (lf 100344827939109294114897932) (lf 8265042170506912530496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 8781388844198808289288) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 846763051944411276) (lf 7084234350616960499728) (lf 8707908146763358076998) (lf 846763051944411276)) (node (lf 9076626847213796245654) (lf 774706000279437342) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5704818709) (lf 698134917183275016) (lf 5704818709) (lf 5704818709)) (node (lf 14020088513050675347516) (lf 7674584201973245181964) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 9740205152083120300038) (lf 3326245) (lf 8707800032884510294036) (lf 9740205152083120300038)) (node (lf 31338833158153) (lf 7822338300747308433424) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575607) (lf 918844280247222312) (lf 12953575607) (lf 12953575607)) (node (lf 15101304989) (lf 792723702625468452) (lf 15101304989) (lf 15101304989))) (node (node (lf 3288473613) (lf 3211609) (lf 7674728330355460833316) (lf 3288473613)) (node (lf 91277957943850287122169870) (lf 6715425574329711493144) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729796874311) (lf 112161863598126) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 1071971070926241872) (lf 16443547845) (lf 16443547845))) (node (node (lf 118209782210711) (lf 85767142006812) (lf 8560226095687728234544) (lf 118209782210711)) (node (lf 93091568025198314593222676) (lf 6420241642551826022428) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707800064226900869260) (lf 117660629778496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 111830139851395719213236274) (lf 8707655911099364409352) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 999903581552459918) (lf 7526974222785304559632) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 31339638497305) (lf 7895990176750040891422) (lf 31339638497305) (lf 31339638497305)) (node (lf 1761367) (lf 140747891343368) (lf 1761367) (lf 1761367)) (node (lf 140753999085790) (lf 8560117989505461846028) (lf 140753999085790) (lf 140753999085790)))) (node (node (node (lf 24740957921293) (lf 3244337) (lf 8707601875600417259542) (lf 24740957921293)) (node (lf 26941055131685) (lf 6346382606463792283672) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115557171377) (lf 15033172008) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321375) (lf 828753594659684379) (lf 15101321375) (lf 15101321375))) (node (node (lf 114910844559497) (lf 3178861) (lf 9002947946860493013028) (lf 114910844559497)) (node (lf 8781442908838841073806) (lf 7896071238244798824472) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595147973) (lf 864790089736650804) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 1108019659154571380) (lf 15638257863) (lf 15638257863))) (node (node (lf 1677893641) (lf 954868679756505152) (lf 8560181064089500958776) (lf 1677893641)) (node (lf 9002857885867424759972) (lf 7896026204447548293148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 100949364581849158054887438) (lf 8265105225299742343240) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104664461493) (lf 7674737322161552801800) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6509797393) (lf 783705503087001616) (lf 6509797393) (lf 6509797393)) (node (lf 105565532881048) (lf 7822284265248361283614) (lf 105565532881048) (lf 105565532881048)) (node (lf 1108007568553853078) (lf 140747891376140) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326211) (lf 6125057700878335901710) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548883) (lf 3162383) (lf 1153049057485979662) (lf 548883)) (node (lf 125356406571173) (lf 9297933711458680799248) (lf 125356406571173) (lf 125356406571173)) (node (lf 4362575925) (lf 138549069316126) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 792718756500865044) (lf 761931) (lf 761931))) (node (node (lf 25840603766799) (lf 3408193) (lf 7305658340891777351716) (lf 25840603766799)) (node (lf 103915728511141) (lf 711652309242986520) (lf 103915728511141) (lf 103915728511141)) (node (lf 117111747322053) (lf 9298023798844391161900) (lf 117111747322053) (lf 117111747322053)) (node (lf 827427) (lf 1098975076504469552) (lf 827427) (lf 827427))) (node (node (lf 46732801187861) (lf 3416479) (lf 9076590809066900946982) (lf 46732801187861)) (node (lf 106114751783085) (lf 8265105198911463276568) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551710789) (lf 9298023804341949300790) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 6789068426640514777096) (lf 15906726059) (lf 15906726059))) (node (node (lf 237595) (lf 14362001475) (lf 1153030369411907652) (lf 237595)) (node (lf 101717107859607) (lf 112160655638556) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912656949392) (lf 117661971955796) (lf 114912656949392) (lf 114912656949392)) (node (lf 974953) (lf 8707502790911056789516) (lf 974953) (lf 974953)))) (node (node (node (lf 4764803079) (lf 3490077) (lf 8560036929110215540756) (lf 4764803079)) (node (lf 31338833174565) (lf 7527136352371890192400) (lf 31338833174565) (lf 31338833174565)) (node (lf 16980091061) (lf 11677319208) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 882790749182656534) (lf 6510321741) (lf 6510321741))) (node (node (lf 1140973581) (lf 3375437) (lf 9076590807967389319204) (lf 1140973581)) (node (lf 26941189349391) (lf 7379472332187444281368) (lf 26941189349391) (lf 26941189349391)) (node (lf 127008023060679) (lf 117659287601196) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 1098986071620747332) (lf 7315693637) (lf 7315693637))) (node (node (lf 17044108140563) (lf 1134986279256612880) (lf 9076861025044543668262) (lf 17044108140563)) (node (lf 1482805) (lf 9297870667660967264284) (lf 1482805) (lf 1482805)) (node (lf 130305886871749) (lf 7896125303430559924288) (lf 130305886871749) (lf 130305886871749)) (node (lf 1067481769849749676) (lf 6789149491433807593480) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 8117414155484147122316) (lf 7822104113566684741648) (lf 8781695128555888640080) (lf 8117414155484147122316)) (node (lf 35737953558581) (lf 954849988058611742) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470319301) (lf 738675560167014408) (lf 134704470319301) (lf 134704470319301)) (node (lf 141304224719085) (lf 9076536751577721241612) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10268844169) (lf 3309863) (lf 8781695095570539806740) (lf 10268844169)) (node (lf 57728186064937) (lf 1008885487811280912) (lf 57728186064937) (lf 57728186064937)) (node (lf 12819292335) (lf 13422362664) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 891802896575283236) (lf 16980353229) (lf 16980353229))) (node (node (lf 5435957257) (lf 3440987) (lf 9002893903664964468772) (lf 5435957257)) (node (lf 131403519221931) (lf 7822230218754297856024) (lf 131403519221931) (lf 131403519221931)) (node (lf 57729259986953) (lf 1135002771931119662) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 1099005862830047336) (lf 7449944167) (lf 7449944167))) (node (node (lf 963870386419859607) (lf 864777994370547742) (lf 1153049059767681072) (lf 963870386419859607)) (node (lf 134702322573477) (lf 7895981168451274506268) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523139655) (lf 138551351017536) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 7231952413996934955016) (lf 16577880275) (lf 16577880275))) (node (node (lf 4362330141) (lf 711647908646338576) (lf 4362330141) (lf 4362330141)) (node (lf 4362543145) (lf 7084360459103108497438) (lf 4362543145) (lf 4362543145)) (node (lf 5839052823) (lf 738675560435449868) (lf 5839052823) (lf 5839052823)) (node (lf 135255903944894) (lf 8560172032700990390284) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 9887652997286160605194) (lf 3391797) (lf 1153011674626949142) (lf 9887652997286160605194)) (node (lf 59926403964941) (lf 7379400274593406222360) (lf 59926403964941) (lf 59926403964941)) (node (lf 869299194305118384) (lf 7379481350381815316524) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843297) (lf 936839992360697894) (lf 1843297) (lf 1843297))) (node (node (lf 936845489248256136) (lf 3342701) (lf 8781695104366632828964) (lf 936845489248256136)) (node (lf 1450033) (lf 7527172385566955733016) (lf 1450033) (lf 1450033)) (node (lf 128106595147913) (lf 9298023803242437673012) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 5460866824533992112136) (lf 16040911015) (lf 16040911015))) (node (node (lf 1677893641) (lf 918844280247222307) (lf 9002947957855609290808) (lf 1677893641)) (node (lf 9002857885867424645268) (lf 7527136358968959959068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750412365) (lf 13690847308) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135041812513980596) (lf 1153030365385375752) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6510092313) (lf 918813493921382416) (lf 6510092313) (lf 6510092313)) (node (lf 516147) (lf 8265042151815214858270) (lf 516147) (lf 516147)) (node (lf 712789) (lf 747682759824424974) (lf 712789) (lf 712789)) (node (lf 3482023) (lf 7305649321597894688782) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1351817) (lf 3293455) (lf 1153003977911222292) (lf 1351817)) (node (lf 88858040197222780681601030) (lf 7822203192758487072784) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4094074925) (lf 900814488306286632) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 891797948303196180) (lf 1810643) (lf 1810643))) (node (node (lf 81604190059559036492267526) (lf 3178821) (lf 8781397866791225835556) (lf 81604190059559036492267526)) (node (lf 130304812916909) (lf 86871619387416) (lf 130304812916909) (lf 130304812916909)) (node (lf 125908377247941) (lf 9298059827641410191404) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925349) (lf 891813891691561016) (lf 1925349) (lf 1925349))) (node (node (lf 10537345173) (lf 3539325) (lf 8781478932684030279718) (lf 10537345173)) (node (lf 864788446912544912) (lf 138548666662936) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535388872717) (lf 8265096208204882935862) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458493610) (lf 8781325793804024987656) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1286173) (lf 16912449603) (lf 8707908145663846449220) (lf 1286173)) (node (lf 135801968418983) (lf 8265096193911231774748) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430150867) (lf 123159664394326) (lf 14430150867) (lf 14430150867)) (node (lf 7852597305) (lf 6051207673089068548108) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 2617434119) (lf 3178785) (lf 9076590799171296296980) (lf 2617434119)) (node (lf 26940786663433) (lf 105562780467216) (lf 26940786663433) (lf 26940786663433)) (node (lf 9298023808193998979228) (lf 1008905279020367912) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389369941) (lf 1071941933532561430) (lf 8389369941) (lf 8389369941))) (node (node (lf 26939175854089) (lf 3408207) (lf 7674674287159932289060) (lf 26939175854089)) (node (lf 61026184060943) (lf 8264916047727113371672) (lf 61026184060943) (lf 61026184060943)) (node (lf 126458200129735) (lf 7896026214343152943150) (lf 126458200129735) (lf 126458200129735)) (node (lf 6778560549) (lf 1044943975603830854) (lf 6778560549) (lf 6778560549))) (node (node (lf 47832447049751) (lf 900803493190197272) (lf 8560118009296671146032) (lf 47832447049751)) (node (lf 31339638464533) (lf 900805692213231644) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724033677) (lf 1008911876090347584) (lf 114912724033677) (lf 114912724033677)) (node (lf 1648378493627318350) (lf 8781397851398063046664) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 6375596047) (lf 9297843639466133225488) (lf 9076861061328427384936) (lf 6375596047)) (node (lf 35737953558569) (lf 6420241643651337650206) (lf 35737953558569) (lf 35737953558569)) (node (lf 134705007206549) (lf 882790748243132424) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153060609204256956) (lf 6789194529629104635916) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 109961364504713) (lf 3375405) (lf 1153055654958497812) (lf 109961364504713)) (node (lf 89464347826477860678565896) (lf 9298113855443775946768) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1564847) (lf 117653516173352) (lf 1564847) (lf 1564847)) (node (lf 1826911) (lf 936838890701586468) (lf 1826911) (lf 1826911))) (node (node (lf 97316511015053) (lf 3318163) (lf 8707755005684329529380) (lf 97316511015053)) (node (lf 105015240155279) (lf 7084369463003828371480) (lf 105015240155279) (lf 105015240155279)) (node (lf 7047028805) (lf 117659421818926) (lf 7047028805) (lf 7047028805)) (node (lf 7986864231) (lf 1099008061853302892) (lf 7986864231) (lf 7986864231))) (node (node (lf 13745439023113) (lf 918828887084204067) (lf 1153056756349190192) (lf 13745439023113)) (node (lf 134702859493557) (lf 783712102304301084) (lf 134702859493557) (lf 134702859493557)) (node (lf 44535523106831) (lf 112163608428616) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007157) (lf 8707691939896383438856) (lf 2007157) (lf 2007157))) (node (node (lf 6509813785) (lf 7084261372214724771856) (lf 6509813785) (lf 6509813785)) (node (lf 106115288719541) (lf 8264952079822667284510) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 882790748511567884) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224555201) (lf 8707800028486463782924) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10537279629) (lf 3359031) (lf 1153029266813255702) (lf 10537279629)) (node (lf 59926403915789) (lf 7895909108658213191704) (lf 59926403915789) (lf 59926403915789)) (node (lf 1153027620096901296) (lf 9297942734051098345516) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 141302345490641) (lf 1098969578946330662) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 5570207763) (lf 3309935) (lf 8781713118765142343716) (lf 5570207763)) (node (lf 35737416622121) (lf 9298059816646293913624) (lf 35737416622121) (lf 35737416622121)) (node (lf 128107132035209) (lf 9298059832039456702516) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 7674476113383164837896) (lf 1908841) (lf 1908841))) (node (node (lf 466969) (lf 112155421147171) (lf 9003056044246666379320) (lf 466969)) (node (lf 65424633159703) (lf 8265006121918684200988) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750395921) (lf 8265105227498765598796) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 1153035862943596552) (lf 2023543) (lf 2023543))) (node (node (lf 10625756967207314849808) (lf 1008885487810969616) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1564861) (lf 112160789856286) (lf 1564861) (lf 1564861)) (node (lf 6510272537) (lf 891797947900542990) (lf 6510272537) (lf 6510272537)) (node (lf 3178761) (lf 8781388847497343172622) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1613965) (lf 3178773) (lf 7231862348601457147924) (lf 1613965)) (node (lf 88859811120685952352403462) (lf 8264952072126085890064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389107757) (lf 11543085096) (lf 8389107757) (lf 8389107757)) (node (lf 1827019) (lf 1071941933398343700) (lf 1827019) (lf 1827019))) (node (node (lf 96217938927759) (lf 3293509) (lf 6789194542823244169252) (lf 96217938927759)) (node (lf 6936768500368374268044) (lf 810731499300388888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1630279) (lf 8265060173910305767468) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1071957876786708536) (lf 1990891) (lf 1990891))) (node (node (lf 14295441557) (lf 774698305241579536) (lf 8560172046994641551398) (lf 14295441557)) (node (lf 105564995960976) (lf 6641539521041959993372) (lf 105564995960976) (lf 105564995960976)) (node (lf 100344237589254090412032012) (lf 9298167919530025418806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 6789140484234552836104) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 33537050976269) (lf 6346364587667236257808) (lf 9076861041537218084932) (lf 33537050976269)) (node (lf 135801968320663) (lf 117658213859356) (lf 135801968320663) (lf 135801968320663)) (node (lf 5704933445) (lf 90170356359204) (lf 5704933445) (lf 5704933445)) (node (lf 1024123) (lf 6493992581253686394892) (lf 1024123) (lf 1024123)))) (node (node (node (lf 22541129293831) (lf 3195173) (lf 8781532965983954173972) (lf 22541129293831)) (node (lf 57727112241161) (lf 7822320286348798918672) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592287) (lf 963875879145439272) (lf 4362592287) (lf 4362592287)) (node (lf 8389369885) (lf 747687708499165220) (lf 8389369885) (lf 8389369885))) (node (node (lf 44533509398543) (lf 3244369) (lf 9002839860469435924516) (lf 44533509398543)) (node (lf 61026049777679) (lf 7822203197156533583896) (lf 61026049777679) (lf 61026049777679)) (node (lf 4899528773) (lf 9298023799943902789678) (lf 4899528773) (lf 4899528773)) (node (lf 15638241445) (lf 1107994370387132486) (lf 15638241445) (lf 15638241445))) (node (node (lf 84023517546408279848181766) (lf 10201096216) (lf 1153022671488221232) (lf 84023517546408279848181766)) (node (lf 93089501971846011145191444) (lf 963856087935942684) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130305886822541) (lf 8265096213702441074752) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 7231916385199915925512) (lf 16040911023) (lf 16040911023))) (node (node (lf 122606218043535) (lf 6420169578360718196752) (lf 9076870070726705397868) (lf 122606218043535)) (node (lf 3825655833) (lf 8264916051025648255006) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269653364884) (lf 1062934733338279944) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249001711) (lf 9002803818478277361676) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1155085) (lf 3359023) (lf 7231862349700968775702) (lf 1155085)) (node (lf 15772000427) (lf 9298167898639304491024) (lf 15772000427) (lf 15772000427)) (node (lf 11806208975238779568176) (lf 14227767336) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6376054815) (lf 1098968479434702884) (lf 6376054815) (lf 6376054815))) (node (node (lf 114910844559503) (lf 3178857) (lf 1153030367264423972) (lf 114910844559503)) (node (lf 131404458746023) (lf 7379562404179991855128) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436416009) (lf 7084369478396991160372) (lf 5436416009) (lf 5436416009)) (node (lf 7986798631) (lf 140753327317100) (lf 7986798631) (lf 7986798631))) (node (node (lf 204823) (lf 12080144436) (lf 8707746009480191049784) (lf 204823)) (node (lf 103915996881045) (lf 7822230220953321111580) (lf 103915996881045) (lf 103915996881045)) (node (lf 61029271330887) (lf 7896161336625625464904) (lf 61029271330887) (lf 61029271330887)) (node (lf 8389566517) (lf 7674728314962298044424) (lf 8389566517) (lf 8389566517))) (node (node (lf 1946361873) (lf 7822131135164449013776) (lf 1946361873) (lf 1946361873)) (node (lf 105565532897460) (lf 100066161770526) (lf 105565532897460) (lf 105565532897460)) (node (lf 1108007568553951430) (lf 1062934733606715404) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195139) (lf 9003074034455920082956) (lf 3195139) (lf 3195139)))) (node (node (node (lf 112710479126669) (lf 3277113) (lf 1153049058022850582) (lf 112710479126669)) (node (lf 90673421238059478307651596) (lf 711652306692849688) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 680003) (lf 7822230229749414133804) (lf 680003) (lf 680003)) (node (lf 140752589668572) (lf 828759098861748272) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1220629) (lf 3252619) (lf 9076870031144286797860) (lf 1220629)) (node (lf 26941055115281) (lf 9298077831044803428376) (lf 26941055115281) (lf 26941055115281)) (node (lf 1044945627757707400) (lf 8265096207105371308084) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638249700) (lf 7674485120582419595272) (lf 15638249700) (lf 15638249700))) (node (node (lf 101715094462601) (lf 13690830883) (lf 9076861034940148318264) (lf 101715094462601)) (node (lf 93696104703966975552176150) (lf 7822320292945868685340) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12396644407632502292496) (lf 138552156323916) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577880247) (lf 9076842994153359736840) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351717) (lf 6715389541134645952528) (lf 1351717) (lf 1351717)) (node (lf 1564851) (lf 7896161313535881281566) (lf 1564851) (lf 1564851)) (node (lf 794709) (lf 1071941932995690510) (lf 794709) (lf 794709)) (node (lf 3293449) (lf 9002758783581515202574) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 548871) (lf 3260685) (lf 1153022669206519822) (lf 548871)) (node (lf 10773348927599370608674) (lf 7822194185559232315408) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1400987) (lf 9298122870339612098590) (lf 1400987) (lf 1400987)) (node (lf 794649) (lf 698140415546802196) (lf 794649) (lf 794649))) (node (node (lf 112711552966797) (lf 3506491) (lf 6494001601647080685604) (lf 112711552966797)) (node (lf 130304007577771) (lf 7084261376612771282968) (lf 130304007577771) (lf 130304007577771)) (node (lf 11953940561512800755778) (lf 7896071249239915102252) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 876645) (lf 1044931880975925296) (lf 876645) (lf 876645))) (node (node (lf 29139004497941) (lf 3219847) (lf 8560081975002093977638) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 8265096191712208519192) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15705145547) (lf 138550545711156) (lf 15705145547) (lf 15705145547)) (node (lf 7449976939) (lf 5534689829625983565832) (lf 7449976939) (lf 7449976939))) (node (node (lf 101165338640520) (lf 639043) (lf 8707755023276515573828) (lf 101165338640520)) (node (lf 105015777091751) (lf 7822338307344378200092) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556881) (lf 1135030259721961550) (lf 123709085556881) (lf 123709085556881)) (node (lf 1112522164304265398) (lf 6789041407241773760524) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1006706695) (lf 3277079) (lf 9076536755975767752724) (lf 1006706695)) (node (lf 15436529831) (lf 8264961079325340647440) (lf 15436529831) (lf 15436529831)) (node (lf 16980123837) (lf 95662746484776) (lf 16980123837) (lf 16980123837)) (node (lf 999920077649821850) (lf 738672810515529750) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 11678236815) (lf 3260743) (lf 8707655926492527198244) (lf 11678236815)) (node (lf 8707709976289488437388) (lf 1008889885857480728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 98530627489893313900199942) (lf 7896161321232462676012) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258181) (lf 1044942876092203076) (lf 7047258181) (lf 7047258181))) (node (node (lf 14295670933) (lf 954842291477438480) (lf 9003056034351061729318) (lf 14295670933)) (node (lf 12282405043) (lf 7822131141761518780444) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082885) (lf 109964048269376) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 9002749773083725561864) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 990878240020267148) (lf 7379382255796850196496) (lf 8781695123058330501190) (lf 990878240020267148)) (node (lf 9076653869361651826838) (lf 783713199668396062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852433429) (lf 698136016694919176) (lf 7852433429) (lf 7852433429)) (node (lf 14020088513050675216444) (lf 8560027917512914272268) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9740205152083657170950) (lf 3162407) (lf 8781587009179482718228) (lf 9740205152083657170950)) (node (lf 57728185999397) (lf 7896125277042280857616) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953575599) (lf 109956397858856) (lf 12953575599) (lf 12953575599)) (node (lf 14832804045) (lf 828752501791981604) (lf 14832804045) (lf 14832804045))) (node (node (lf 5435957261) (lf 3277145) (lf 8560172045895129923620) (lf 5435957261)) (node (lf 91277957943850287122137102) (lf 7084360455804573614104) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535120453641) (lf 963865983540903982) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 1098992668690514000) (lf 16443547813) (lf 16443547813))) (node (node (lf 100066162573463) (lf 10469531676) (lf 9002947953457562779696) (lf 100066162573463)) (node (lf 101716973740181) (lf 6641602571436743295004) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132620) (lf 9298122889031309770816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577896691) (lf 9002803816279254106120) (lf 16577896691) (lf 16577896691))) (node (node (lf 8191210140077751713934) (lf 702640711941718032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 3825639465) (lf 8264925058224903012382) (lf 3825639465) (lf 3825639465)) (node (lf 5839151175) (lf 698136016963354636) (lf 5839151175) (lf 5839151175)) (node (lf 140753999085758) (lf 8707691942095406694412) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 42333143965709) (lf 3309873) (lf 8781388851895389683734) (lf 42333143965709)) (node (lf 59926672416811) (lf 6420169582758764707864) (lf 59926672416811) (lf 59926672416811)) (node (lf 141300197728441) (lf 1135030259721961512) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827031) (lf 828753601303609382) (lf 1827031) (lf 1827031))) (node (node (lf 792713258540826760) (lf 3195245) (lf 9076734923155465437220) (lf 792713258540826760)) (node (lf 8781505959783715651726) (lf 8265006119719660945432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 110514274869385) (lf 7822284277342989189172) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 140753864188020) (lf 15638257831) (lf 15638257831))) (node (node (lf 3825410069) (lf 963875879145463872) (lf 8560226100085774745656) (lf 3825410069)) (node (lf 9002857885867424759956) (lf 8264961085922410414108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 100949364644900102929465358) (lf 117661166649416) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664330421) (lf 8560181037701221892104) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6510092317) (lf 810727101253877776) (lf 6510092317) (lf 6510092317)) (node (lf 499755) (lf 8265006123018195828766) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 698139315632504846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 6493992582353198022670) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 9518817198302440800262) (lf 3211535) (lf 9003074035555431710734) (lf 9518817198302440800262)) (node (lf 1368103) (lf 7084333429808762830864) (lf 1368103) (lf 1368103)) (node (lf 4362575917) (lf 783720896249823272) (lf 4362575917) (lf 4362575917)) (node (lf 761883) (lf 828747553519894548) (lf 761883) (lf 761883))) (node (node (lf 43432789811215) (lf 3440961) (lf 7674593222366639472676) (lf 43432789811215)) (node (lf 97318390243469) (lf 7822131139562495524888) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758963909) (lf 7527172396562072010796) (lf 13758963909) (lf 13758963909)) (node (lf 843843) (lf 1107982275759226928) (lf 843843) (lf 843843))) (node (node (lf 10182981046451145187346) (lf 3441021) (lf 1153018272770555942) (lf 10182981046451145187346)) (node (lf 97318524526737) (lf 117657945423896) (lf 97318524526737) (lf 97318524526737)) (node (lf 42336231399437) (lf 109963377180726) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 8559955857719852957704) (lf 16040943819) (lf 16040943819))) (node (node (lf 253979) (lf 1135024762163740739) (lf 8560226106682844512324) (lf 253979)) (node (lf 135802102669479) (lf 9298077833243826683932) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159329734800) (lf 123159530176596) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986815033) (lf 1152999579327774732) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1543626759) (lf 3522845) (lf 6789194534027151147028) (lf 1543626759)) (node (lf 22542605918217) (lf 864770298527350800) (lf 22542605918217) (lf 22542605918217)) (node (lf 12684992669) (lf 864790088797028392) (lf 12684992669) (lf 12684992669)) (node (lf 8389402717) (lf 891797948437413910) (lf 8389402717) (lf 8389402717))) (node (node (lf 26939175854093) (lf 3457357) (lf 1153018272636338212) (lf 26939175854093)) (node (lf 26941189316623) (lf 7527046284777389129752) (lf 26941189316623) (lf 26941189316623)) (node (lf 126458200129735) (lf 123156845821996) (lf 126458200129735) (lf 126458200129735)) (node (lf 7315693605) (lf 1107993270875504708) (lf 7315693605) (lf 7315693605))) (node (node (lf 30238650343447) (lf 774702703288090648) (lf 1153051258119880742) (lf 30238650343447)) (node (lf 31339638579237) (lf 774704900767809564) (lf 31339638579237) (lf 31339638579237)) (node (lf 112713566560397) (lf 112163071557696) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930401964) (lf 7674593206973476683784) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1302559) (lf 7895891089861657165840) (lf 9003056057440805912656) (lf 1302559)) (node (lf 31339772813353) (lf 1008893184392364062) (lf 31339772813353) (lf 31339772813353)) (node (lf 117112149942421) (lf 747682759421771784) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224719069) (lf 1153011673955860492) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13490069641) (lf 3326247) (lf 9003074038853966594068) (lf 13490069641)) (node (lf 57727649128457) (lf 9664315408) (lf 57727649128457) (lf 57727649128457)) (node (lf 12819292319) (lf 112155421147176) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 891802894427799588) (lf 14832738461) (lf 14832738461))) (node (node (lf 44533509398537) (lf 3473755) (lf 9076680879959936892964) (lf 44533509398537)) (node (lf 105015240155303) (lf 7896017195049270280216) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436416069) (lf 7896161322331974303790) (lf 5436416069) (lf 5436416069)) (node (lf 7986815079) (lf 1108013062084804712) (lf 7986815079) (lf 7986815079))) (node (node (lf 117659959279767) (lf 918821190502998046) (lf 9003074054247129382960) (lf 117659959279767)) (node (lf 134702322573461) (lf 8264916049926136627228) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535523139599) (lf 918844280381472840) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577880243) (lf 7305739390291907379208) (lf 16577880243) (lf 16577880243))) (node (node (lf 6509813789) (lf 6420178585559972954128) (lf 6509813789) (lf 6509813789)) (node (lf 4362543129) (lf 7527082316872943042590) (lf 4362543129) (lf 4362543129)) (node (lf 7986667543) (lf 747682759690207244) (lf 7986667543) (lf 7986667543)) (node (lf 17249050849) (lf 9076680866765797359628) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9887797112474236461066) (lf 3424565) (lf 1153012774138593302) (lf 9887797112474236461066)) (node (lf 26941055082509) (lf 7526974227183351070744) (lf 26941055082509) (lf 26941055082509)) (node (lf 1153027620231151800) (lf 7527055302971760164908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 794719) (lf 1044926383417786406) (lf 794719) (lf 794719))) (node (node (lf 936845489248239752) (lf 3162479) (lf 9003056033251550101540) (lf 936845489248239752)) (node (lf 26941189365801) (lf 900803493592891416) (lf 26941189365801) (lf 26941189365801)) (node (lf 128107132035269) (lf 7527172400960118521908) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 6124949611188743929864) (lf 16577781959) (lf 16577781959))) (node (node (lf 3825410069) (lf 954873077803057219) (lf 9076734934150581715000) (lf 3825410069)) (node (lf 1499191) (lf 864776895597117468) (lf 1499191) (lf 1499191)) (node (lf 44535523155985) (lf 8265096220299510841420) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135041812513849524) (lf 8560226073697495678984) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 6510092305) (lf 79170072018960) (lf 6510092305) (lf 6510092305)) (node (lf 516139) (lf 109961766567966) (lf 516139) (lf 516139)) (node (lf 5839167513) (lf 792718756098211854) (lf 5839167513) (lf 5839167513)) (node (lf 3514795) (lf 7674584203072756809742) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1613961) (lf 3326223) (lf 6125057704176870785044) (lf 1613961)) (node (lf 88859811120685952419553314) (lf 95667175669776) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4094074909) (lf 918828887084204072) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 936833944576983060) (lf 1810635) (lf 1810635))) (node (node (lf 81605370651179753903570950) (lf 3195205) (lf 9002758795676143108132) (lf 81605370651179753903570950)) (node (lf 130304007577741) (lf 9297870665461944008728) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295867589) (lf 918828887218683948) (lf 14295867589) (lf 14295867589)) (node (lf 1990885) (lf 936849887965347896) (lf 1990885) (lf 1990885))) (node (node (lf 99516339658901) (lf 3383707) (lf 9002839861568947552294) (lf 99516339658901)) (node (lf 105564995961004) (lf 711654505716105244) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928820162573) (lf 116560447045686) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 1153003977105915912) (lf 1941613) (lf 1941613))) (node (node (lf 1946329101) (lf 5756068777307456864272) (lf 8781695121958818873412) (lf 1946329101)) (node (lf 135801968418967) (lf 116558702215196) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309199059) (lf 138552827412566) (lf 16309199059) (lf 16309199059)) (node (lf 958521) (lf 8707538819708075819020) (lf 958521) (lf 958521)))) (node (node (node (lf 4764917767) (lf 3244321) (lf 8707691946493453205524) (lf 4764917767)) (node (lf 57727649128487) (lf 9298023783451228373008) (lf 57727649128487) (lf 57727649128487)) (node (lf 1564735) (lf 1135006070465789992) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 1098963531296833558) (lf 6241820701) (lf 6241820701))) (node (node (lf 44531361898505) (lf 3457359) (lf 8560118002699601379364) (lf 44531361898505)) (node (lf 25841409253391) (lf 94568200896536) (lf 25841409253391) (lf 25841409253391)) (node (lf 15436792007) (lf 8264961095818015064110) (lf 15436792007) (lf 15436792007)) (node (lf 15906709733) (lf 1062958374113345606) (lf 15906709733) (lf 15906709733))) (node (node (lf 84022336846697872777953286) (lf 918817891968114712) (lf 8707691961886615994416) (lf 84022336846697872777953286)) (node (lf 64325255864357) (lf 918820090991149084) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306155323533) (lf 12885540928) (lf 130306155323533) (lf 130306155323533)) (node (lf 1648378493627318318) (lf 9002758780282980319240) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 34636696838159) (lf 5829873768000938803216) (lf 1153052362060709992) (lf 34636696838159)) (node (lf 4362543159) (lf 6641602572536254922782) (lf 4362543159) (lf 4362543159)) (node (lf 134704470204565) (lf 891797947497889800) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153060609204125884) (lf 7674638245168773726220) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1006739467) (lf 3391789) (lf 6125057705276382412822) (lf 1006739467)) (node (lf 1400875) (lf 8265105194513416765456) (lf 1400875) (lf 1400875)) (node (lf 1564831) (lf 123151745400872) (lf 1564831) (lf 1564831)) (node (lf 6510338127) (lf 1044925283906158628) (lf 6510338127) (lf 6510338127))) (node (node (lf 114908697059469) (lf 3514795) (lf 8781541981979301953572) (lf 114908697059469)) (node (lf 131403519221903) (lf 7527091320773662916632) (lf 131403519221903) (lf 131403519221903)) (node (lf 4899512329) (lf 123156980039726) (lf 4899512329) (lf 4899512329)) (node (lf 7449927751) (lf 1108015258624950299) (lf 7449927751) (lf 7449927751))) (node (node (lf 1677910037) (lf 954857684640227372) (lf 7305793459875714990136) (lf 1677910037)) (node (lf 101716973625493) (lf 8264925057125391384604) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232238784527) (lf 963880277192065096) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389566579) (lf 8781478916191355863048) (lf 8389566579) (lf 8389566579))) (node (node (lf 4362330129) (lf 7379409277394614468624) (lf 4362330129) (lf 4362330129)) (node (lf 101717107974297) (lf 98966650126366) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116164759) (lf 891797947766325260) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304157438144) (lf 9076734909961325903884) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11611021453) (lf 3408183) (lf 1153030366324899862) (lf 11611021453)) (node (lf 90671650296583557193433100) (lf 8264843990133075312664) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 565315) (lf 7084360466799689891884) (lf 565315) (lf 565315)) (node (lf 141302345474257) (lf 1107976778201088038) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 3422740499) (lf 3342703) (lf 9003074047650059616292) (lf 3422740499)) (node (lf 26941189333009) (lf 7822338305145354944536) (lf 26941189333009) (lf 26941189333009)) (node (lf 1044949476249747652) (lf 112162266251316) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047028777) (lf 8559919828922833928200) (lf 7047028777) (lf 7047028777))) (node (node (lf 3825410057) (lf 112155421147203) (lf 9076843020541638803512) (lf 3825410057)) (node (lf 93694038668630720082395158) (lf 105563585773596) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12396644407632502292552) (lf 117661435084876) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7986667575) (lf 8707908112678497615880) (lf 7986667575) (lf 7986667575))) (node (node (lf 10625756967207180632080) (lf 9664004112) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 1548467) (lf 963857187447881758) (lf 1548467) (lf 1548467)) (node (lf 712777) (lf 936833944174329870) (lf 712777) (lf 712777)) (node (lf 3211529) (lf 9002749776382260445198) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1351829) (lf 3195157) (lf 7305649324896429572116) (lf 1351829)) (node (lf 127005875364007) (lf 98965710602256) (lf 127005875364007) (lf 127005875364007)) (node (lf 8389107741) (lf 810743593928343592) (lf 8389107741) (lf 8389107741)) (node (lf 1826971) (lf 1107970730417373204) (lf 1826971) (lf 1826971))) (node (node (lf 95668115996815) (lf 3342661) (lf 7231916400593078714404) (lf 95668115996815)) (node (lf 8707709976289488486564) (lf 864774695634141208) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 47834058006599) (lf 112161729380396) (lf 47834058006599) (lf 47834058006599)) (node (lf 133056612319460) (lf 1098979474550980664) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 117110136316053) (lf 864770297789153296) (lf 8560181054193896308774) (lf 117110136316053)) (node (lf 105564995944592) (lf 7084261378811794538524) (lf 105564995944592) (lf 105564995944592)) (node (lf 100344827885064449117683724) (lf 138550679928886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639725) (lf 7674584199774221926408) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 51129237020685) (lf 6420151563962208682000) (lf 8560226107782356140102) (lf 51129237020685)) (node (lf 7010591510958326464662) (lf 123155772080156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 46734814781461) (lf 96767426125872) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007731) (lf 6789140486433576091660) (lf 1007731) (lf 1007731)))) (node (node (node (lf 40134926082057) (lf 3227941) (lf 8560181044298291658772) (lf 40134926082057)) (node (lf 31339370061861) (lf 8265042144118633463824) (lf 31339370061861) (lf 31339370061861)) (node (lf 4228309039) (lf 1008911876090232872) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 747687706351681572) (lf 15101305045) (lf 15101305045))) (node (node (lf 1140957193) (lf 3342673) (lf 9076626836764408348708) (lf 1140957193)) (node (lf 91276186993368266130636814) (lf 7895990173451506008088) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57729259987013) (lf 109962840309806) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 140750777180230) (lf 16443613413) (lf 16443613413))) (node (node (lf 100615985504407) (lf 1134990677303123992) (lf 9002893910262034235440) (lf 100615985504407)) (node (lf 93091568025198314593337380) (lf 1008892084880736284) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306960629901) (lf 116561118134336) (lf 130306960629901) (lf 130306960629901)) (node (lf 131407344877742) (lf 7305703361494888349704) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 855771350710796430) (lf 6641530507245635469328) (lf 9076897092324469669996) (lf 855771350710796430)) (node (lf 35737953542185) (lf 94568603549726) (lf 35737953542185) (lf 35737953542185)) (node (lf 1098995421161226388) (lf 1071941932593037320) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001663) (lf 9076590794773249785868) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 24740957888523) (lf 3457327) (lf 7305649325995941199894) (lf 24740957888523)) (node (lf 15772016811) (lf 138548129792016) (lf 15772016811) (lf 15772016811)) (node (lf 106115691389105) (lf 1135023662652096552) (lf 106115691389105) (lf 106115691389105)) (node (lf 6375989279) (lf 1107975678689460260) (lf 6375989279) (lf 6375989279))) (node (node (lf 97316510998665) (lf 3211625) (lf 8560226089090658467876) (lf 97316510998665)) (node (lf 131403384938639) (lf 7527136356769936703512) (lf 131403384938639) (lf 131403384938639)) (node (lf 57729796874249) (lf 8264961099116549947444) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 1099009161364930670) (lf 6912794663) (lf 6912794663))) (node (node (lf 31337759301641) (lf 900825483422752832) (lf 8781532985775163473976) (lf 31337759301641)) (node (lf 134702859460757) (lf 8264952078723155656732) (lf 134702859460757) (lf 134702859460757)) (node (lf 61028197523471) (lf 8265096218100487585864) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852433461) (lf 8560172030501967134728) (lf 7852433461) (lf 7852433461))) (node (node (lf 4362313753) (lf 8264852992934283558928) (lf 4362313753) (lf 4362313753)) (node (lf 864792845495992472) (lf 7379562407478526738462) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 999917328870719638) (lf 1071941932861472780) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3219847) (lf 9076861010750892507148) (lf 3219847) (lf 3219847)))) (node (node (node (lf 112711552868493) (lf 3359035) (lf 9076861016248450646038) (lf 112711552868493)) (node (lf 90673421238057828838834188) (lf 6346391613663047041048) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1613893) (lf 7896017206044386557996) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 828759096714264624) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 15944596496403) (lf 3309943) (lf 9076897052742051069988) (lf 15944596496403)) (node (lf 35737416605713) (lf 963853888912998424) (lf 35737416605713) (lf 35737416605713)) (node (lf 1044949476249747592) (lf 116560312827956) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108541542600) (lf 8559928836122088685576) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 101715094446217) (lf 13690830915) (lf 1153051259327840312) (lf 101715094446217)) (node (lf 93696104730989123407757334) (lf 8265042150715703230492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12396644407632502259728) (lf 14227767374) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781975) (lf 1153049057083326472) (lf 16577781975) (lf 16577781975))) (node (node (lf 29140078370853) (lf 7084324422609508073488) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564843) (lf 8265096195010743402526) (lf 1564843) (lf 1564843)) (node (lf 6510256153) (lf 1098963530759962638) (lf 6510256153) (lf 6510256153)) (node (lf 3326217) (lf 7231916388498450808846) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155659) (lf 3293453) (lf 9002947934765865107470) (lf 155659)) (node (lf 12148121765) (lf 8264916043329066860560) (lf 12148121765) (lf 12148121765)) (node (lf 855787295240175770) (lf 123155906297886) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 598041) (lf 738675560972320788) (lf 598041) (lf 598041))) (node (node (lf 918828892453732493) (lf 3350935) (lf 6789149506826970382372) (lf 918828892453732493)) (node (lf 130303739125925) (lf 7379409281792660979736) (lf 130303739125925) (lf 130303739125925)) (node (lf 11953940565910847266882) (lf 8265006130714777223212) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 942181) (lf 1062946279485440048) (lf 942181) (lf 942181))) (node (node (lf 46731190542357) (lf 3375485) (lf 8707655927592038826022) (lf 46731190542357)) (node (lf 11215908654132681310224) (lf 116558433779736) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1679437) (lf 8265006136212335362102) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 6124985639985762959368) (lf 16040960235) (lf 16040960235))) (node (node (lf 101165338624136) (lf 963886874261880899) (lf 8781541999571487998020) (lf 101165338624136)) (node (lf 105015777091735) (lf 7896125283639350624284) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085524113) (lf 16912449614) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986913385) (lf 7674485122781442850828) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1543577607) (lf 3440925) (lf 1153011674492731412) (lf 1543577607)) (node (lf 126456052433063) (lf 100065222246416) (lf 126456052433063) (lf 126456052433063)) (node (lf 12685058221) (lf 954858784151683112) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 747682760361295894) (lf 1810525) (lf 1810525))) (node (node (lf 1187857) (lf 3293511) (lf 8781442902787499622436) (lf 1187857)) (node (lf 1433647) (lf 10200875032) (lf 1433647) (lf 1433647)) (node (lf 98531217785703672605851654) (lf 116559775957036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 1062957274601717828) (lf 7047258149) (lf 7047258149))) (node (node (lf 954862087519273109) (lf 963849490866397200) (lf 1153049059096592422) (lf 954862087519273109)) (node (lf 16308936883) (lf 8264852999531353325596) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323595) (lf 9298059838636526469184) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598604) (lf 1153011673687425032) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 990895282651873428) (lf 7526956208386795044880) (lf 9076861042636729712710) (lf 990895282651873428)) (node (lf 9076653868811560468630) (lf 810734797835272222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327135043605) (lf 698139315229851656) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020088513050138345532) (lf 8707601870102859120652) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 79791760605869320014209030) (lf 3211559) (lf 9076734914359372414996) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 112159850332176) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575583) (lf 954873077803057192) (lf 12953575583) (lf 12953575583)) (node (lf 16980353237) (lf 882795697320525860) (lf 16980353237) (lf 16980353237))) (node (node (lf 44533509398541) (lf 3359067) (lf 8707745998485074772004) (lf 44533509398541)) (node (lf 97318524510375) (lf 7379508360984463310872) (lf 97318524510375) (lf 97318524510375)) (node (lf 7047028807) (lf 1008901980485697582) (lf 7047028807) (lf 7047028807)) (node (lf 9003074085041038983332) (lf 1062977065811017832) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117658348617879) (lf 774706001822973982) (lf 9003056039848619868208) (lf 117658348617879)) (node (lf 134702591025331) (lf 7527046286976412385308) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854107422429315212) (lf 123158187999296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662547) (lf 9076590792574226530312) (lf 16443662547) (lf 16443662547))) (node (node (lf 2080612377) (lf 8264843985735028801552) (lf 2080612377) (lf 2080612377)) (node (lf 3825639449) (lf 95668115193886) (lf 3825639449) (lf 3825639449)) (node (lf 6376054855) (lf 698139315498287116) (lf 6376054855) (lf 6376054855)) (node (lf 140753998954686) (lf 8781478918390379118604) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 42334217707533) (lf 3326257) (lf 9002749780780306956310) (lf 42334217707533)) (node (lf 24741897609229) (lf 6641530511643681980440) (lf 24741897609229) (lf 24741897609229)) (node (lf 141300197728433) (lf 16912449576) (lf 141300197728433) (lf 141300197728433)) (node (lf 14967038111) (lf 882796796832153638) (lf 14967038111) (lf 14967038111))) (node (node (lf 936828446616682632) (lf 3244397) (lf 1153035864822644772) (lf 936828446616682632)) (node (lf 8781505959783715618958) (lf 105563317338136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035271) (lf 8265006135112823734324) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 140753998405750) (lf 16577847527) (lf 16577847527))) (node (node (lf 204821) (lf 12885450816) (lf 8707800052675719594040) (lf 204821)) (node (lf 9002839869819446395028) (lf 100066027552796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1712209) (lf 123158724870216) (lf 1712209) (lf 1712209)) (node (lf 134705544077493) (lf 8707754990291166740488) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 4362280977) (lf 864770297587630096) (lf 4362280977) (lf 4362280977)) (node (lf 499739) (lf 105563719991326) (lf 499739) (lf 499739)) (node (lf 6510272597) (lf 698140415144149006) (lf 6510272597) (lf 6510272597)) (node (lf 3416479) (lf 6789140487533087719438) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1155209) (lf 3244303) (lf 9076861011850404134926) (lf 1155209)) (node (lf 30239724216359) (lf 7379481334988652527632) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362575901) (lf 810742494416699432) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608356753915930) (lf 882786895388696596) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 43433863553039) (lf 3522881) (lf 8560036937906308562980) (lf 43433863553039)) (node (lf 130304007577765) (lf 7895918115857467949080) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295834821) (lf 7822320301741961707564) (lf 14295834821) (lf 14295834821)) (node (lf 106994141370981130044981282) (lf 140749300785200) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10182981059645284720658) (lf 3473789) (lf 8560118003799113007142) (lf 10182981059645284720658)) (node (lf 106114751783057) (lf 9298122867041077215256) (lf 106114751783057) (lf 106114751783057)) (node (lf 51132727140421) (lf 112162400469046) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943787) (lf 8707529810309797806088) (lf 16040943787) (lf 16040943787))) (node (node (lf 1286299) (lf 15033172003) (lf 9002947964452679057476) (lf 1286299)) (node (lf 135802102669463) (lf 1008892084881047580) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159329702032) (lf 9298167936022699835476) (lf 123159329702032) (lf 123159329702032)) (node (lf 974905) (lf 6789068428839538032652) (lf 974905) (lf 974905)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 7305703368091958116372) (lf 2617368583)) (node (lf 57727112241189) (lf 7822284257551779889168) (lf 57727112241189) (lf 57727112241189)) (node (lf 16980091053) (lf 900818886352863272) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 1044920335768289302) (lf 6510321693) (lf 6510321693))) (node (node (lf 44531361898509) (lf 3490125) (lf 7231952429390097743908) (lf 44531361898509)) (node (lf 61026184060967) (lf 7822194189957278826520) (lf 61026184060967) (lf 61026184060967)) (node (lf 14362935495) (lf 9298167914032467279916) (lf 14362935495) (lf 14362935495)) (node (lf 7852564549) (lf 140750642962500) (lf 7852564549) (lf 7852564549))) (node (node (lf 47830836387863) (lf 810731500307120152) (lf 9076897053841562697766) (lf 47830836387863)) (node (lf 29140480991253) (lf 783712100156768284) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886871693) (lf 9298077853035035983936) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413527748780) (lf 8560036922513145774088) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 2080563215) (lf 8264825971336519286800) (lf 9076843033735778336848) (lf 2080563215)) (node (lf 31339772813337) (lf 10603528222) (lf 31339772813337) (lf 31339772813337)) (node (lf 134705007206597) (lf 792718755695558664) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304224719037) (lf 6789149493632830849036) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13490135177) (lf 3375401) (lf 9076861015148939018260) (lf 13490135177)) (node (lf 57728185999369) (lf 8265096187314162008080) (lf 57728185999369) (lf 57728185999369)) (node (lf 1564855) (lf 954875276826345512) (lf 1564855) (lf 1564855)) (node (lf 16980353181) (lf 936838887815544859) (lf 16980353181) (lf 16980353181))) (node (node (lf 5436219409) (lf 3490139) (lf 7674737337554715590692) (lf 5436219409)) (node (lf 97318524477583) (lf 98966247473176) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729796874309) (lf 8265096203806836424750) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 140753058881640) (lf 7047274567) (lf 7047274567))) (node (node (lf 1253401) (lf 954849988058832926) (lf 9076861030542101807152) (lf 1253401)) (node (lf 103916265447589) (lf 94568469331996) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232238784583) (lf 7822338331533634011208) (lf 52232238784583) (lf 52232238784583)) (node (lf 16309182643) (lf 7674674271766769500168) (lf 16309182643) (lf 16309182643))) (node (node (lf 2080579601) (lf 6641539514444890226704) (lf 2080579601) (lf 2080579601)) (node (lf 3825541145) (lf 810734799580200990) (lf 3825541145) (lf 3825541145)) (node (lf 65426780905495) (lf 792718755963994124) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249050817) (lf 8560181039900245147660) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9887797121270329483274) (lf 3473717) (lf 8781478923887937257494) (lf 9887797121270329483274)) (node (lf 59926672416805) (lf 702645109988229144) (lf 59926672416805) (lf 59926672416805)) (node (lf 1153027620231151792) (lf 783720898397323308) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6510338129) (lf 1062940781927301158) (lf 6510338129) (lf 6510338129))) (node (node (lf 1543675923) (lf 3211631) (lf 9076843009546522525732) (lf 1543675923)) (node (lf 35737416622125) (lf 8265042148516679974936) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912455598217) (lf 7822320306140008218676) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 6493884492663606050824) (lf 16577781927) (lf 16577781927))) (node (node (lf 3825410057) (lf 13422362691) (lf 8707908139066776682552) (lf 3825410057)) (node (lf 31339772698647) (lf 7822284264148849655836) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750412305) (lf 116561923440716) (lf 53331750412305) (lf 53331750412305)) (node (lf 1103514964915290292) (lf 8707800026287440527368) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10625612833327407104016) (lf 954842291477217296) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 417835) (lf 7896125284738862252062) (lf 417835) (lf 417835)) (node (lf 6510272585) (lf 828747553117241358) (lf 6510272585) (lf 6510272585)) (node (lf 3547567) (lf 8560027918612425900046) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1220749) (lf 3424531) (lf 6493992585651732906004) (lf 1220749)) (node (lf 88859811084653856798556166) (lf 7084360451406527102992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8389107765) (lf 94563234840616) (lf 8389107765) (lf 8389107765)) (node (lf 1810587) (lf 1044920335634071572) (lf 1810587) (lf 1810587))) (node (node (lf 81605370723237347941498886) (lf 3227973) (lf 9076545771971115532324) (lf 81605370723237347941498886)) (node (lf 130303739076749) (lf 774702701744554008) (lf 130303739076749) (lf 130303739076749)) (node (lf 15369674949) (lf 7822338316140471222316) (lf 15369674949) (lf 15369674949)) (node (lf 1925351) (lf 1044936279022436408) (lf 1925351) (lf 1925351))) (node (node (lf 117108525703317) (lf 684626312694005776) (lf 9076626837863919976486) (lf 117108525703317)) (node (lf 97318457409680) (lf 6346391615862070296604) (lf 97318457409680) (lf 97318457409680)) (node (lf 59928551661581) (lf 117659958689846) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478765) (lf 6125057697579801018376) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 4093878285) (lf 5829855753602429288464) (lf 1153049061109858372) (lf 4093878285)) (node (lf 105015642742935) (lf 9298113862040845713436) (lf 105015642742935) (lf 105015642742935)) (node (lf 133055269994707) (lf 138553498501216) (lf 133055269994707) (lf 133055269994707)) (node (lf 860217) (lf 1153003977374351372) (lf 860217) (lf 860217)))) (node (node (node (lf 4765048839) (lf 3277089) (lf 8781478922788425629716) (lf 4765048839)) (node (lf 31338833174537) (lf 7527172381168909221904) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592311) (lf 1008906378532012072) (lf 4362592311) (lf 4362592311)) (node (lf 8389369933) (lf 1107970730551590934) (lf 8389369933) (lf 8389369933))) (node (node (lf 3288473615) (lf 3178833) (lf 8707691955289546227748) (lf 3288473615)) (node (lf 61026049810471) (lf 6715398552731947221016) (lf 61026049810471) (lf 61026049810471)) (node (lf 1646665) (lf 7822284274044454305838) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 1071965573368102982) (lf 16443580645) (lf 16443580645))) (node (node (lf 84023517438318590189256710) (lf 954846689523949592) (lf 9002839867066505691184) (lf 84023517438318590189256710)) (node (lf 64325255864341) (lf 85767141785628) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306960629957) (lf 1135012667535769664) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503516619794991923246) (lf 1153012773199069192) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 52228882882575) (lf 702640709391581200) (lf 9076897090125446414440) (lf 52228882882575)) (node (lf 31339772715033) (lf 7527046288075924013086) (lf 31339772715033) (lf 31339772715033)) (node (lf 1098999269653364932) (lf 936833943771676680) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153060608667254972) (lf 8560081960708442816524) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 2885804043) (lf 3440941) (lf 6493992586751244533782) (lf 2885804043)) (node (lf 3154485291) (lf 117657408552976) (lf 3154485291) (lf 3154485291)) (node (lf 1581121) (lf 639016) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 1062939682415673380) (lf 6510338079) (lf 6510338079))) (node (node (lf 97316511015049) (lf 3162467) (lf 9002902910864219226148) (lf 97316511015049)) (node (lf 131403384971431) (lf 8264961083723387158552) (lf 131403384971431) (lf 131403384971431)) (node (lf 57729259970569) (lf 9298167915131978907694) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 1108015261108060268) (lf 7449927719) (lf 7449927719))) (node (node (lf 1677910025) (lf 11543273516) (lf 7674728341350577111096) (lf 1677910025)) (node (lf 134702591025317) (lf 95667980976156) (lf 134702591025317) (lf 134702591025317)) (node (lf 61028331806735) (lf 1008916274136858696) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389566565) (lf 1153022668803866632) (lf 8389566565) (lf 8389566565))) (node (node (lf 6509813777) (lf 7526983229984559317008) (lf 6509813777) (lf 6509813777)) (node (lf 106115288719513) (lf 9297969747952281223198) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804653068487) (lf 936833944040112140) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162371) (lf 8707908114877520871436) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13758505101) (lf 3424567) (lf 8781587010278994346006) (lf 13758505101)) (node (lf 90673421238059478307651620) (lf 85772107743256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 581699) (lf 7379508371979579588652) (lf 581699) (lf 581699)) (node (lf 1153045214564942032) (lf 140748629696550) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5570224147) (lf 3482023) (lf 9076861023945032040484) (lf 5570224147)) (node (lf 35737416622097) (lf 8265060162915189489688) (lf 35737416622097) (lf 35737416622097)) (node (lf 936859236700815496) (lf 12080234548) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282128667113555558440) (lf 8707493781512778776584) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84122774184073) (lf 954875276826345539) (lf 1153049060304551992) (lf 84122774184073)) (node (lf 93696104730989123407855654) (lf 7527172387765978988572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 101553310987325458780586000) (lf 123158993305676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13798700558169410289718) (lf 8781695088973470040072) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 303139) (lf 6420241635954756255760) (lf 303139) (lf 303139)) (node (lf 1548459) (lf 1008893184392675358) (lf 1548459) (lf 1548459)) (node (lf 712729) (lf 1044920335231418382) (lf 712729) (lf 712729)) (node (lf 3227913) (lf 9076536752677232869390) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1613973) (lf 3277077) (lf 7674584206371291693076) (lf 1613973)) (node (lf 12215238823) (lf 9297969740255699828752) (lf 12215238823) (lf 12215238823)) (node (lf 12953559221) (lf 864786790262095912) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 140747891441684) (lf 1728715) (lf 1728715))) (node (node (lf 10604380303) (lf 3162439) (lf 7305703376888051138596) (lf 10604380303)) (node (lf 8707655931444491223180) (lf 83568118530072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 56630151028807) (lf 9298077842039919706156) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 140749837656120) (lf 1876069) (lf 1876069))) (node (node (lf 12147990677) (lf 900799095143686160) (lf 8560226090190170095654) (lf 12147990677)) (node (lf 1466419) (lf 7379409283991684235292) (lf 1466419) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 7822320312737077985344) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 8560027915313891016712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 85837127663780156267462668) (lf 6641512492847125954576) (lf 9002947965552190685254) (lf 85837127663780156267462668)) (node (lf 9076653869361651925158) (lf 9298167905236374257692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820741) (lf 129752774959212) (lf 6241820741) (lf 6241820741)) (node (lf 1007723) (lf 7231862344203410636812) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9740061028098951421958) (lf 3260709) (lf 8781541973183208931348) (lf 9740061028098951421958)) (node (lf 26940786647049) (lf 109960827043856) (lf 26940786647049) (lf 26940786647049)) (node (lf 4228309023) (lf 12885426216) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 792723697592205339) (lf 15101305037) (lf 15101305037))) (node (node (lf 26939175837705) (lf 3391829) (lf 1153022670682914852) (lf 26939175837705)) (node (lf 91277957943850287122169894) (lf 8264925054926368129048) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 40136939708425) (lf 918829986730311726) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1044949473161969744) (lf 15906676933) (lf 15906676933))) (node (node (lf 118208171548823) (lf 864776894858919964) (lf 9076680886557006659632) (lf 118208171548823)) (node (lf 93091568025198314593337364) (lf 10469310492) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898132676) (lf 9298113881832055013440) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1990771) (lf 7674638242969750470664) (lf 1990771) (lf 1990771))) (node (node (lf 999886538786652302) (lf 7084252365015470014480) (lf 1153055660864077932) (lf 999886538786652302)) (node (lf 35737953542169) (lf 7084333437505344225310) (lf 35737953542169) (lf 35737953542169)) (node (lf 9003002017000365523092) (lf 1098963530357309448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248936159) (lf 7231952416195958210572) (lf 17248936159) (lf 17248936159)))) (node (node (node (lf 42333143932939) (lf 3178801) (lf 7674584207470803320854) (lf 42333143932939)) (node (lf 128654538801323) (lf 5829873772398985314328) (lf 128654538801323) (lf 128654538801323)) (node (lf 141300197744825) (lf 1008923970718318632) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321431) (lf 140748495478820) (lf 15101321431) (lf 15101321431))) (node (node (lf 114908697043081) (lf 3309929) (lf 8707800041680603316260) (lf 114908697043081)) (node (lf 7010555477762724118670) (lf 864774696573861912) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7047028745) (lf 100067638165556) (lf 7047028745) (lf 7047028745)) (node (lf 16040927463) (lf 1108016360619688046) (lf 16040927463) (lf 16040927463))) (node (node (lf 1677910025) (lf 918839882200670272) (lf 9002893914660080746552) (lf 1677910025)) (node (lf 134702322458773) (lf 98966515908636) (lf 134702322458773) (lf 134702322458773)) (node (lf 100949364644900102929465414) (lf 116561655005256) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727329169461) (lf 8781532959386884407304) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6509797401) (lf 86871082516496) (lf 6509797401) (lf 6509797401)) (node (lf 101717040857240) (lf 7527136360068471586846) (lf 101717040857240) (lf 101717040857240)) (node (lf 1108007568553951382) (lf 1098963530625744908) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260675) (lf 6051198666989325418510) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11611119757) (lf 3391803) (lf 1153051257046138902) (lf 11611119757)) (node (lf 90673421238059478307602444) (lf 6420178589958019465240) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 46734412161093) (lf 98967589650476) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668560) (lf 882802294390292528) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 29138736029715) (lf 3424633) (lf 6789194543922755797030) (lf 29138736029715)) (node (lf 35737416572945) (lf 1008889885857792024) (lf 35737416572945) (lf 35737416572945)) (node (lf 1044949476249731208) (lf 117659824472116) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638249672) (lf 8707502788712033533960) (lf 15638249672) (lf 15638249672))) (node (node (lf 828746454143238280) (lf 1135019264605519939) (lf 9076897063737167347768) (lf 828746454143238280)) (node (lf 101717107957927) (lf 109961632350236) (lf 101717107957927) (lf 101717107957927)) (node (lf 12396644407632368042000) (lf 1008923970718318670) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577781943) (lf 9003074032256896827400) (lf 16577781943) (lf 16577781943))) (node (node (lf 10773132750418941878306) (lf 7379472327789397770256) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1564827) (lf 116558836432926) (lf 1564827) (lf 1564827)) (node (lf 696393) (lf 1098956382659313678) (lf 696393) (lf 696393)) (node (lf 3178765) (lf 8560081961807954444302) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p38293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7452952b983ee1314116802904024ade021883b90764ad648287f490c723ec43152b38dee085c958c8d711b5217e481885ea55f4a4c45b52ad88ee129c955c0432553227c48187f2a54f096416f48c1921a1efe48088c08a6f28cc4e481cb13bd14ae18689b713ce072c4e542218d7a1eac39382210a6e1ca429587bf0cf145b67e6927c8a5714ec04287ab0d7a1f5421087bb0a5610148b6802105354a9695092a3a4f627240e689dea2db06442348311253e45b433892a1973a29640e48c06a53f1b7c37d529d922a21f294dc1f72422081294cc43908b54a5e69288ff8dea30fa3f4c7e911fd4a5623a8484894711dc25152939206227a8c8c6170c461502820cd2517da074457847dd912a1f7445c857ea07307dc1004b1f96d22c7c0e88a6aa057237437b4fcd83c2076c57347a38f361e8a7dac195136d14f605e80cb01923ed2297c9970396268a1a6c79b082e1e8a14cc6df0df10a1e1a3840684431af43d587270e52088430b862301061502110c7c10f7e1af43d587290e4e088414a852f0a7a0a2414c86790c4a101c3ea874708d60d1c3b542218f821eec3df86bd0f561c9c3948085069a1a643a492930c7e19143ea8771084247b42038285050e11ac8fc835907a61bec1108fcc9fab11d435284cf09093f367e68fd50ce217ec3028fd1208206545384fd59faa411c8159021206208a4552860118b13f5681c8fcb02ce065453a4fcd8f163f54338919102ce411c53a81951f99464681990250482318a823c1670b462c127eacfd5208e46440ca81670b4629c2949c7c10f7e19e43ea842125231cf412c8406869b1eac35e87690ed6191421386790a821f5430f85b906b20d34235928f850a101a295c7ab0d7a14ac29b87bf0c4a1d1c2d58768a51b1d1c312528b86661a9c10152898eca1ed2943c66908aa1f228ecc44d23b14a1633287810f8d4a0e20d87190f4d07060c881c0a503112433087d10f8e1b9c21286410c171edc38392748a471984940451d8a3a182c29152818fa249fe22487c8a4fb29dc0e78b28a4f707a40f181d714bd49e693c8a7503c22b9293cc1db03ce2dca93bc64b0f6d49d63da87b70e8a1af434e4473800e144c036447188e60fcc2385273801a1f743ed52718e1a1412937c5d50c4949b618591faa4d71764916525b8bb2496a934d1330f1e452289cc7970f1644e2933c4530f95499635c8498a4c71aec37e5261918a1fe292fc6a7040120861c582248fc31f8441045af8b5616bc312525d8dca088a92dc39b2481496635b86faa4af1bb492ac745071e1e12929c6450a894946273924f8dc612ca8d7c325073d45b68d791650f1645b28d7c7970f1e46ba43dc8f110f549362c98624a497138c3f25249920a2072476c90311d937ee6fd8624a48f490c46e524591a6226a921c905107549063a287849087139c3f2c6e309610b363f28842858f0b341638406918b23c4462523f8dd248f637882e0a477089c37592398dde1f2a91bc6f1096148d63778224a467160433c482b8c8620aa918c42d034f19240d3522f8c8a16e2916c6ed096948ae37884b4a42b063c90a52298de2089a913c42308dd489631f85810a81488e44b880391f6200a910c649022e170290fcd770fa234b2909c18f242548766bb87cd1af522c648a88b0a437226440fc8f1103d239e47d88e6a4331d143b45217920a225245ac6f10449001600286ab0e36121447388fb112d1fae3f588b490ab242c42a5209831e482290ac64d2427108c0d452119136234c42048c3912a241446140858c9a0212907c86d1202209a8e4c68f2392224a904c64f2411483644a890511b9482e0c8809ea41310c40d452078eb6105c3d252058e0e1ca2901c86d12022432900c25905c147fe37086f88e031adc3b586990df11bfe37f86910e0147f63f68910a3f7108423551e7882a479a8fcc3d9239547de1d3840105d147d604081a8a3e709641504b81947e0bf4648488f885e1c943dc47e7911e16142c086730c7e1f343e88d2517021f9a8eec79b23b947c60c083450309479e3cd863b0eb61e92649c43723bd2e060f08a3e8fe347a422d47e79a4a479c5bf80850fe221ac3f38429238a048c484c6011abd21ae208840d19251fc65c08af1010a47c48e284290fcf28fc6b48d0d192233c43cd8437076a0c8417e875b23d6116c444888b0fe21f9c43e886b12120cf43d282690c1a0fc28f8c08501f6045451f8d691a1a32446788437076a0c8417e875b08b60cfc44591ef921621aa63bc083040e0a8a5c0cb810812103463b4b818822103c5c051ed84b2109c20351eb8f360f043ad845b0f4647a68e6888aa3cf349451f91e303ce47645784ac7879a0f0456351e5885204548e251e3947e07545f651e1a3c207740f389c0a3c326940f08a6aa3bf0c841bc51dd8c761e928edc11d030d47660c8813d0381475e36f91d58d6e1be28e9c83911af240c422488f8b0a16043e88a3f111e0754692488f8b0211545f647ef8fde223a3ecc7d911ae1a3a63bc08518ee105c649485d91ee217263bc085238a2aac08a8c7690b7245442d51d18322070a8e7c5930b7547364858908905f245441751cb883e11aa8e4c90311ad02160c78085105710b40d447ed8fda20aa0d3c18f022e069a8e3c69b0d2e06440e0813f027a1e128e2c18f034d470e38984050c49) (ReplayFast.packedGroup 6 0x4d7c9b2c69f0df50e6686f86ab2186492c867839926bf1b849af43998056437c35490e30ba21ff444388a926b243943a283988ba305c402443998d121a0c3fe87fb110e234c454884b09524d942e185cb0ba24232004d0dd073200229bcc6e30df523669a183e1029e0102347c90511b21a3a253c6b50e650e6625386e326f20e648725379a496430c9bc908d005208dc85985b3112a24143fa937b82e201029bcc6e3044a0e341cd90b320be05d401393710d721adc86190e30bc623ce02380408e87229c39b88d311e5129e86784a721661d0c370817121ca00ac9bd53638b6a0d643b7474382e200ac9be8743211a1b749bc802b008211dc3fe888711524cc49b184a8a6f305c4015937920be0e3c9bed0e526f74ddc9ac5379805611dc2e584a926ef227c48187f300814dd606980a0a6631a5437d4743805611dc3728821044a417c1c690e52646227c48187f302be0102253d0cf005611dc11b8249211a4284372822326ae4dcc87086d5094e227c48187f302de0102004d0dd00121d0c971c6e3259f1ad437d43718db60dc295ac7070e55394e1c682249c9f11d424348f98e0e1cf2465c84b26dd1eb60bc81488e87437400486b526be1cce37086fa8e071ad49b8468da6621c9a2ebc7450f561da22e8c7850736417a004d0dd21be4b3c004908d0052010c242c7f5120a22543f284e3218611d424384850b46145c80f80171f4516ce23a84870bc6168c00590e306b2407a004c6e3001242cc112838d21ca1b8c1ccc78924b2438a004d0df001222d21aec4e30961011e95a88948017121c2f1859921c61adc971400986da05d4371878f0f2a439c87290e307360e4c1cc86b70e8a417c34e8027008e1fd43fe87f3120a221c48188d9112a23d441180090d1a002c9ba813880171d1472880ef203e16cc25a85d10bae1894388840706ba1ebc3b540098e06439487187450d6e439c3718e51096a170c2e885d7027604e400480ef01ee03d480f85b30c4a1c34870800b1ca61a3c3a188f91202232c72787328b6716cc3d687689c9f1b8c7298e4f0cba12c427190c3090e12142cf850b0c1d4dd637185c30bd612cc24384e321854b3e96790dca6e74d5c16790e10aba3fb29b8c6e50df54dbe0fc86dd04314db63728820a6d7438438286d50e694d9e22a86690f8d4b3e867802b21be4d9c85992cf211a1b94410822520be0e340af90e5008e4aa49ac52cfa19e00ac23b86dd26be4dac967535b8dc24d6a9b5d36721660e3c370802b02e24d6c0235369855a085a9b3c02b08ee05d43c78795008e439c87290e30ffa1fec3708745110e234c454884b26ca42349b3839b20be172c25486d50f7643829b3c4770f0a1eec2e190e10daa12a29b2c47703f21b7410c84a906da4d8e2e18784a59f417c2e5815f259e12a29b0c2a701494d6e36e81f908ee1fd43fe87fb120a221c46988d91152212c25482170b860a9c9ad535fa19e00ac87292aba5564d629aec8a7267e085a9adc7850d361cfc39e868f0e0a43829acc4770db21724254535785a249729aac8db0ded4d4e22a866903814d461b683e0a69f08ec368815f269b01149a5c7fd110e4d2647086f6a68f0a441418406a68b485c450534388d2439a9a0c7850dce148a99fc8d310954cf60a7817d203e172c0778136a6774ca43dd90e4a6734a4c46d5337871e439299ac2af042d4cce39493318d361da22f1c4750d5e168424345e18bc218642f1532f8b26177a996c5a3090d4cae991932502714ca61b99310a64f1e5c3c890b306b2438a09bc477095204dc992c36b11494c8e36c85cf09514c8646987fa874b1bb425943a387460fec1d2531f805a06bc09b531d8b2616f2945c1f725154c6e3b483270e5d4c460fc9310a63311248fc531790924c5647d880ea62707e411b8217257a0112988c6d1006608621b5c8f110490d9e1b583f506cd4c3e31e930d8cbe19e2985c13f0cce177a984c1170c9216ea983c5810ed94c1627693038d721be23b8c3cf07962b123b6c63d0cf11cbe3b886950ed91cb639786930e594c0631f8548a5ff1e6c31b806725061c6413d92fd921e216647b8858a5f71d6c3ae8d3ea5f32c042b68af8a5ef095c16145ad8b5a189297ac7450ed54bce3a286c30ed5070e1fc83f30cc6070a978c3890706101a977c44d08a2089a974d2e915ce075454952ed8c864bae3308678a5d3073c0f38be6a40b1e5c7c451ad910e23828b5c6bf240945968b591ad0f2a4592100c1f704e608028b5c7970f2245aa973c40725cb1d3419452e38e8a1dba94ec3f1253a241a970c1e314ed4b7696e8b1125bf075c54952dd839e07a460352db8dde089a93ed27d03b629dc0e48a92a5b31f4433f52d783c229da93dc421089211ba340d27b25ad19fe34086110cfd21de4808876a5af4b5c53a81c915214b5e0e781db164d4b5632491c4a5a74b4c96a81ed03ae2a1296ad2d31522075457252d3839e07a40f38be48353063c0d45279a4f207b40f481e314d149a63318678a27344e493452d1932e26540e689aea59f4aa402352ad80564ab21b8c37104314b36222846aa5971b7496352c98dd61cf2963c477094d45fe3c8879722fd14ae185852aa58b0c9420352c386d20f8a960c6eb0d394afe014802b22394af646b87f2a57713c437c4a538dd6088a50fca53143e1d6450c4a538eb6)) (q (ReplayFast.packedGroup 6 0x22fe1cd9234912b4bbc0de481da6721bda3fdc38d25b5043e0048f1d021e08ec846824f2166175e72993a4858f0894111837f058d043e78e800909be043a243c90b117d043e78e85d7211a00a42eb908d090e4e843fd8f1d00121e2c3c890e521c6439c2ec905f021e407c9b190c30d4a4d3a2ebc487274e4e82087c15f00124e8c07787f50ffa241444387bb112a207447090e10d96227c861810f21be1a8437b410f8d86175c3d5859925e60cac087489f88ea1a949964487a7421fec2e18f1d0012433c23b86cf005612a4450889f120a240c44a87f30f22438c9d1901f00121e2c872936321861a940228601090d1fee9d08f1d00121bcc3c5879121ca438c3fd905f071e490437684fd18951fee004878b21ca1e4487193b7211a00a40af804500124edc84686d10ffa1fec44388d31152212c988836d24821bb486785b388ee16ca9dbc6ef071a49029dad28d0b63165c31245ad8b6216b29d9c5a71c9d08660fc8218a7631a9437b47778e161dda9aec1f90b820aec9ae53af8dce23e29d6c0a900854eae1cd92daa7531af42eb537f804e4e8c9bf9390a74f002445a838d274b1e2c87253a382d601129d0c0090f2e42ca99ac1f926694e7e1c688b4a73b0e2c45a539b8da24d6a9ccc6a5272f1b2c37b48459206211498853638e8a1b0c9b14e538dde394a384c7090c494e5638387ab0e4d46b68d687fca727011c022539181de055409c538f8ff60c0c4698864a71b1b8c9c5c4b709614e2637186f8a1bb17642594009801212dc37f90dc91cb24144725387835a051a405c90310154e1625b86fe807709c4355851700754e0e05282a706050c1e0fc8306826b198433e4007800e04d29c0c6e50df121f648a887d07e14dfe41288f10ff14df60fc80b3055a012495e8212901f056c407537981de05549b5c5a3021d4cf60d7933ca6d31a5c37d535b83f208cc9b453378592028a42fc6e110bd23d6426888711ea1cd2428c55d266217023a0c6b52569170636a855d258d043634d873c801343740048f1d26560432128d21b0681043642880a700123c7486e90cf08ee1d0499b805309e2004400790c3203e3e8c2d1810d26da094484680370dba12a44508905112a1704241848721c6141c28b869f21be1bec34b87270f56439a086c0091e3a43744288741014e4cdc008901f00a613c4861905f02aa043299bc0091e3a43743a0817b029e005408690c290a3002478e90dd10a24cae371931d89d612c22e0c0150bc6430a2dec5bd0c2617021b8c03706e121460048f1d10a200440b3901e959b054480f4851a1ba002478e8741219e1bfc27890c310a204340bd8011203e168c4d58251135a4c742c986b70b7218443edc7330bb509462e185c9266e0522086c0091e3a433c23b905f006a172c12881f90dba12a44508905112a1f6c40e8011001e407c7d180ef0b460034086805f09050946867905f0b9600d486e80091e3a11dc84682510dca08940be836d071a407c87280ef265521be35b929e90a343740048f1d009a1bfa1a0c0ef0b4606540864251a19e417c2e5803521ba00241d48477211a1b94112836d071a43942f0932315462294128878911e22144871882511ee04e443780f501de0d0480f83591599203e01884770b9606bc25481371146001c47d880f01254d0e9639331812e4c5445151c98c92069246cc6fb11371a4c39e485fa6621e12411c2a7062d1d06859878f0f2a439487186878dc24962183c217060e217c42245b38b9612a2005c9031045002686e800900164df401c80bd26b63e8a29cc2c9080d12161c783e086a30d441a2840686e34d6446c81f906e1002e005848480771c1438d400b8016029c343908d03f208cc850936b0dc6492c861803b21ca1b6c0588fed0142439416a90e10df611d435b86b521c6437c3a085e30e0a47221ccc359024d00ee005936b2496430c343908d0466428411b90b3007600e42d9889b11a6212c1cc8538a3e30e0c1c4934687334d0c37181f9014e4dcc15382d305aa438436b933104360db41ed83e10f0a0e642ec91f0a6e7029c050536b80724d6e37f801b09ed4b8e3a68406873339449a3831c8017002c0148025211a3fb49ab8398890b02f47d1400b8016433c0b88045090a4b8c86f5357859e4972005c00b21ca00ac343908d0db2029c05880bd1fda3e8c9ab804502c6005c80f535783f21fec469884b042e4cfe15380a091fb11dc1b9932326de236699f88a68d0f0e6492e82cf0a7302c47f6400b8dc24b3c86f800b211a00a434390cf02e21214022452d8a7214b431246878016423401490df0d0e232e0b880448d0f1fec9ad88d306da232a1c9c6dd08ee0db41c7936f20be21342e58887115212a2005c6e11ca21a1c8678223044a492c1c683930736430c859905f08ea05d401380450fea241444a800b0bc6121c06490e30b32428435b87450ed210ac1634687a1be1b840158223044a0e341cd90b320be057402282a700561ff444388a911ea1a1c85080b31fda0b749b54687a6ae4dcc87086d5258d0e6606490a080134374004869f26f24e041cc937f211a08cc850823721661a1c867477785920a1412f4687a1ca00a4343868326b21724453889f11a6240c47e87f30eee00a41b688d8a7031a7c399537f8d3e4dc29afc02b26b10e661cc92e326bd4df63719364a6bf) (q (ReplayFast.packedGroup 6 0x4152239c1af20b106762899294833700c42a98f9921124d3c02a8095101a4c5490b88a3252a1a0c96340f1833a066c0788011001e00240a48147089a493c8e8866324d906760cd80f1249e00440078a390011066e078924f002a2b9400440f3a11642c4118909e81e3003c00a8009259612bc9ad81470292014c2268aed01e222fc1c580f31fde3fac7c18fe91fce1b3c87192ef1926485c7f288dd04964ec2079c55321a243643c690b081e3029c0d68011001e005400480f11f063fa47ef851323a2184430d8195034a15045bb40f18aa615342aa90d11c9239347d090c1203a422c02a847525de07e40178893112e1f5c405880301e603c42398093033a066c15a82b907252bb69ad8149028e11340048015001e4b2c0088aed23a2184433181a51aae077c5bc535da1a2422c11a909ea6b712bc0048015001e4b2c0088a39809628e29a7cf990a264222906d20d27614ac695893b0a69342bc2898f9ca59712bc96590d1099e430299ec4d9099a431299dc8bb0af94cce9d886a511ba485c7274307a1a23fac845909f0da200bc156933326260764183533986da1eb2999d3331fd64c947f153338afa22dc46b9293266643447d1908ea6674c9c845810f265b1b3c9635327805e0ab43688216a64b4c5c7d153238d9e4b1c98bd2af0af94c4e01782ad042e4c5c04c52ff8d6a1be2977c5131fa94b2e26184b921894a2e2d1851309054a1636e82ad21bb43747d152818f1e4a02941c8bf1fed31263388c48a4db49b494190e30aa60a647ef86b90d6e19c47f485bd0b463572941cfeb203a3e842ab8671032a43545be8299211a1adc6ae85a521ad4a063cb90eea4db19c46ab4b339892439c599525fa1661b7415690dca40f051c0a4844d23eb198c8e851dd8fa211c28e4c643085206a251cd0e5147247742a98fdf23923e0a8eecfa1203a47263388195147a2704873c6430349439605c80c51f05438e2a985511fe5438604b9317042d4376454884d042d433e86790a30462423a867c23904964212649c2d114a52b9626684c12181245640f800c92172b9454881cb14e912ce37884b2920b02e40678fe4920708cc9be4137806a04da480c0292625238636888e0912b064444a48fb8daa4d721a0c167068123de20d92fe84431c1c11048f1804a4e6a46ac02926b5234e23b932291a307dc92f48cf8f364a0a466d2810a45232632691f48f531e6c3d4420583ee08120ffc1f703fd080e0fb8202833f062c0cf448188ea1202241c4750905122623a8488915f0eac64941b9831a06e210dc1f90435084e0fc8212895311dc254421783f2085a10ac1f9042922463cd92068f4b1e6c3d244a588ee12923d3c79b0f4d03e644880f8905b2244416488391aa220a443c8d5115d1f8e44387e290cf221c4334815910e2052404c88710111ff644387fc914f234c453481391a6204a403c8d3100d22b647b88ac8fbf24043ef486d920221b2440c90b1101205e4858816910b24544424873922a21ca41bc8f1106d22ee47d88ba906b23ec41a4801920a20023ebc9030fad183e468860e918f23343074885918e183a441c8cf0c1d2206464860e87e322141f8487f91020fc240cc88307e1205e43f83f081f3206407c47df902e03e2006c7df00191f5e3eb800c8fc71f8c00650c38f561af499950b38dba00dc850c553258d42360c791c88b8300c42e0505f8c8649a280fc03726dd3fb6264935e84031ab41004fa3806e4b2a78ec2452515223e222926c9057063c41541a3831e068a0d2c18f034906ae0c781aa837f06440df41c5832207120dec191037914e620e91dc85a71bb486e4251889e4a120ddc64b111d043e01880371fc500260878009219e0b4c01b908d00623fb412881bb0a7242cc1c5821f01360512728c3df083e0f820ddc009219e0b4c01b908d04a222fc0188fed013e02840dd82dd24cd1cde2c985da821f0944087817b27411a163428736959b05ec029400984a200243cb878b0f2242cc87290e311fb176492b42a5859e088a14fc29f07ee0a92412c82511e22042128d05f02b6417c08782510022407a1c9c60f07e20e4c4674251821e005400788fd218609447d148fd821e002400a90c3113f134c44f48e1846a23822ebc6e909610b4e00490cf098e175c169814f219e002429c90b30f1643948738e53071e4bbc84648f58e0e1c9a2ebc2d320be2b34169814f0bae42840048797264e42cc47a90e68baf433c00484c720be433c00485d7211a08d447e90e51ca21a7c35186a521c6430c2da8745264e1dba728d0cf1e3a439a29cc79700110e4e46a88848713294c37582d705b614e2169d0cf021e002437982d3098e1e5c3c587912166439487190e702fa394c9b1908d09ea4bbc1c9838f071208d402990a120be043c72880d71fda06f40d78a929e3b0024367823511c2438499d8f1d109b221c42648f588d20f8a29cc22506ff0dfc20342d38012433c367810f1ca2407c9d085d7211a131c3c5879121ca438c87393250f764bbc870817b11ea417c850933d08d23fb41ed80d706a60d1c18d82d30a714c9600484c70d9e11dc1b6838f20be172c9c8932509514bbe00487bb21c223d485092b388d20f8247ac1f90d9e08d415788e1042e1a1447a5235832a01b286fc0d7013d3c7600486cf269123860fc82af2565175e9d085d70011) (ReplayFast.packedGroup 6 0x228c45d85531446408a45ec8bd001e4392427c0f100a2053c25b80091c9242cc452836b0aa6205427886f3007228840bd817d1f2602e4129c3a905d64fec00493ef13da143c2848253109e29242e585c70b8a388471288849f27416c80d85cb01de4c7a510c0f100a212dc0048e492166228c45d8553102a13c427590231442288e7c980b90012154c8128a2327ce4162511c009216622a442686dd0aa600bc9fd93ef13da14441dc821b054e0aec18b8f99052a288c87c87bb21e53e4e00490e51f25288607884b7001201442789023029e05dc81080090172002485988a1242e154c8128a21203242f42d186e126ca393a510c0090aa6409481389ed07722882813d0b31152213436e8553005e0db410d82a705760c6c18b844308420a54236867127de144487987bb21ed40962e48a48a04742bc3ca878f21961a1c8665021a166228c41a88a11002154c87290210ce24fbc7d5c5130a224d247d3878f0d6a1ccc7d55021a0363e7c338926c9c9303c440a84f109d612dc0048e4921810e1e0a387ad070e4f12724c00f1c913e669a7906898ab4f747ea481581e212dc00493f1268a11f427a8c551f5a3e6400480f108fa13d400790e51f5a12dc0178815001203c423e84f5001e43947d684b70f164f849168faaa0230024078847d09ea3eb40289011211e15343cb80b9210e05f44ec4fad8aae4eec25a878b0dda3eb2808c0f100a211f427a84b7001240442aa80b913b205f49e65011801202e43c58797005e0024338857d117222dc90b880b113e40440be8aed08e642fc3dd8099057642e2808c02f2022409c81281af0f76026415d902298ab03c49f8934508fa13d425b800927f2408462a8f999f32423a810c557277612d4935878b1f5b1ba487d4c55805e003c872847d117a40843cb878b18aa4f7c7d592b31f594fe607893f1268a11f427a817b27854fc6004855327e250049fc90550b96500e0ad8afca80300242a980f100a2500482a80b927cd50060788051096e4ffa9e8c0b90ce24f429ffc0092166228c45d855301724ff6004857d27f717c452453f1a7e24fe484787970f16421c84b92b321314fe6004800f21ca154c07884b721664fde45193f591764fce338857ca7e3002407884b702f602e433893d1279f4f3c84753d18aa64c5c859534581e24f4486d84f5218a1e2c91690cca1b703c400484e521a241743cb878b0f2202e40d790b121b2435c86d93630f762de49a2805113b14f4609493f109ca43143cb878b0f224f4485753f1a1a21e5c3c590b121b2436c0bd92b3871e4aca9f7cfa3255e15da9f6d3e720a94fae2d18482a7d3481c57f52358172015428992349f273e4c9f3c5cb14913e4e7c986710a2615da7d0c8bd20b6056c2e589ac9c933e842898055015e004472453e58d3e4a7a511c3a32596288a724cfa1203a39242d1806d2446120a9e4c44f080d4d3e9e49064a4db01540ca806b03ea098422b831c9f33003c7cc80af0ce242247cc934f24d94f8e1c08148902b3e942aa80550a2619c404a88150aed4f86977851327bb225c45d86710aed40868108fa498ab01549778c55112522f60a38149089a474452489a90cc617cc52548098aee01b440488bca0434f742d1801120414f7605780550a2631549ee53df814e03743388f9d269249b29c3d0610aaa4e1a9eec89309054f5e37484b4a70f056c92fc67126f9315640593870129314e9038c55153e17cc62947bd80120dc405d82ad24be42c43c793d521b61eec3de8b7905ce28421b8d09f21360dc49eb93d4a7b718f42dc525f805e497a422c6d1213a42ac85493b10dda490446d836d10894f6630285f113594f5e017909f215a23ec3dd90a6a7ab00bc86c925f21554f4e82a878b0f22425c92b9094a5634ac499353398da200bc3c5879127a21a9437b88dd11b6485c46b889f264e086480b933920ad4f4682d90cd24ae432a9e7c797210d207640e92c6a79b48b457653cb8f763fe29e4c7bb20d54ef694993bca78f11549e2c66923a14f0e9358aeca7830db40a453bf8aae12d43749092a77b236c9d853bb8aae12d437490eaa7731eec86d53a78d5e393a9d2c2ad042d4e867268a92a737056454f537d94f63934552536f855a4382989c0bb262515ee04c857b102b205445e535f88a206f29a2c67102b62bfc7268a8a950706bc541530188464712833c6b90d6e416c2f1906681e3003c07850d58b9241a26aac5a3266527664ec81bd037e39341f984470c22292c8e28d54a19f289c0998a569aab28b40f289c49aa3433c85a9087046a426a572c64d03490e96341929481e30054078800915ca35547c18fe91fc20e947f580350b964d147f7800915ca3fa47c185131aa2435433886b52602358a9a2c6cf25de4d1425443a5a49e0e947f7535b8b72187c2a04d558dfe355299ec61b0cf135560088d54a50322ec2bf4d55801203c400a8ae5095e43949408d55218243447d0901d25de486c1a04d558aa6172c6aa52cb8b96173486c52819f26418482e905b0ce2154c289926da5de15dc8fbc8bb112d2b96572924f267943560788fe1249e3fac2e580090532438c6aa43a5874a1e2c7fb4e4d8cc606fa724cfa1032a40726abd0d10f2e42c25bcc5570aa64352576d281217a1e2c85a4a399c961892006c36b00191e3622591f68aab06bc830454d835e)))) (q (q (ReplayFast.packedGroup 6 0x15ec3758c93044a3f941c58fe702e6092c551457ba1c64c5c2514473827611cc7f080f100a2066c7f585cb14ad12961eb846a88e704ec04c817b117e3f9c3c78ff685130a24385825e871300c42e082b326610d4e192836084a71bbc111413b813204ec729857d006200242a980f1096e094c9b68353114612942e590d486a702e49fa4253801202e404c813b1ca615f4018855301e212dc33893231caa43bc42787890b920e248768a4921e20d4c232805107c504ee004857d013203c425b880f0dca13c41118225054e0db43a18773117e2044398854d017200c42a98671027642bc85b84730a2215ea09dc03102e63e640d785cb04a6209409d4811902200223a1c0f1096e02642be880f09e21b9400480b900621d0c2a68671112a42f485790b726b2144494088a2912b1e543c7925921f91d0e07884b7013215f440787430dca0894111844b001202e4018855305ca0fdc23584b70ce2225485e931726b122563c7817321561164516805115bd1d0e0048c930e8622fc408c0b90aa619c498b80310b8212942e590648e871b949678c9304460a9c0188553102242f485c90b726b21b64382874290231e3c3ca90fd0d6e4dc2407c57d013203c400480b90aa612dc4078aed0ce21bbc45f8223054e225485a90a308b22042407cc9315da1bbc45f8223054e225487590610daa203a44ac6cf0f2e203c82c4811a0c215540ac825303e620dc408484f8aa643ac98b85c08f5f1ebc39747dd8d2e1c9a2bfc70f04bd15f604c857f0336434437287dd0afa213c858457d8dca4db4729857c8fbb02642bf80f10336434437284f1096e01443ee884f8f2a496486b47dda1624db40be87dc8aff0264379819b1aae1e2c72990d88afb417444a81af02b64b2c5474253805a094a0cdd22b013300240cd890501310e1e223846e842b18142f88b0c8133002407884b701323f8c0cd82151fd61b740878671264a438c1c38fef09e23fa42a68ff10a221aac2bf88b9116e485c94984810bd612a21c3c78b117908567f284b709d613947f78fe90da208d49d888dd11b6485c46b889f1fbe12d437686e91fee3fcc99482af1fc208540bb93c08133026401880090aa603c425b80b9070e213c84784f1211219c42be88b9116e485c94992c70b82129434190930bd6153424085112121213e0188553096e1b3c9fb92c68f7b1b7c47c438781e212dc04c93d100110dc63c890a8860f47dc97740f38d560154138806f24464a5204cc19b01e212dc00480b901e64214845867109d64efc847857d116e202c9e7878b27a6425c84c802d035e1eec04c82b3212503ce1b8819b01e2002418384eb0ce2427c15680f320ba056c0d793a10f7903ce078819b06e20c1c27580f3001213c405c884f02ce0e1c80e484fa182002433884b7109e2de42a690d30a221aac2bf88b9242e12042f592071615213e004867127d1211631e88158eda18642dc47bd95224d7c55f40f3a13e002433890b101e605cc22c8aa525b22a72183c02f0012066c05c837101e212dc3de830721b613d47d688150ce221148518555055a026440588b70af9211611a878b245a42aa40ad3870da21e2c3c89339108a06bc98943078f7a00240cd80b901e212dc40a90d126ba0c1c3c58b7927724f5240ac02f0012066c05c837101e212dc7d68c530ce2205485182ad109e052c1f0844723a2198c6bf85f715fd213e004836d071e43bc36d821b2676212240ac2350f161e44855925721511ef6004819b06e235443388d571f5a4f0c3de847320b2056c9be47bd8f2e4e6c830437181e2014400480b906e21ef4275908b0aa628823dec371001202e40788051096e423c3de855300621b3c96388a311764ff23dec37101e2422c27293cf211205ec8084371801202e40788051096e0dc40bd817d0f7a13ac27887dd001242cc45092170aa6213a3eec00901724174338901d218206bc2d189d916f2153486985110fba120a3dec0f100a212dc9ff837102f600240cd80b901e2014480890db218a427427a82351f5a27b21b8c009033602e40788051096e0dc427587bd01e6154c85988a3117619c42be80088a9b1ad494f4371805e12dc0048d510a9a126c2a9928506e115366a880090172014400489ed1f5a355a129c1af0131066e0cd8fe301e2002433882531fd615347f3804f102a3f842e5815b161619fc7268469151e2b8c1f181d5039626b453980dd2391205633884b7001e3e0c87288151fde13c47f4851327de438c94f86b71fea1e2445ed3cb1fed20562a68fe70f163fdc9598ff88a9b1e5c3ca878f1fde3fd43438ff684a703c42758fef0f1648b47fb419b801203c440a84eb04a6422c27884b70172288c45e80dd033606b40a3854c917b288c00480f1102a094c05c84eb2116154c45e93ec94470024078881504a602e4275908b0aa60144510ca490b96172482a909702f61b84843879524b24252427ca490b96435437090670df5094e42780f1096e0024724881509e2094c06e8671014e42cc454884d11464c5436e8553005e4fbc2838a211446144c2888fa70d6a4a7c37d8fa90d2e0aec395821b06224d42511c02f1f3e015428a8097218e0aec35a929f219128867d5902284a7213c07884b7001239242a9881509e213ac45e8a210172002445e80f109e21bcc25b803904a63e82510c0092166) (q (ReplayFast.packedGroup 6 0x64c8278599237a05f41cc4007805a202c0058007012503d68cd881f233603d482785a3068203dc028800d229e22f41368fdd01be46c40cb8c4881eb03dc0be80f4832f466c82785a3108a311a0b0c6190cf103de2bb907d01ee46c40ad8acc81ef15dc83e81fb068200348a780df1fba0a7c136815b152d03d62bb907d23361acc23a81f70682029c006914f1daa3b648bd8161144646c406c80df201e3f740168055035e09b422c9039107220f440587d7100620d404a809301ee03d4035806f03e6140415882ab0332065c3368392944715dc83e917b02c20d0456680510dfe288a566c57720fa0d0400689e901a2403c0d7925e93d3159c8cd81fb229e3f7414f854304da144c5564577801a453c4f4857694d71acc50c833314932274166820293e3210c8d8457783f60d04006914f0022003c025904f1fba0a7c1368167152d0d06006914f068215dc8d389f1002643dc00a8011001e466c8278fdd0976168c13688bc948b06544dc4a198b46393a4f8c00d229e22544f4c241045208f48d9912b26da45ea2bbc00d229e00540098011001e466c87b904f1fba168c13689e904da15dc12084d3117927a6006914f096e13ac45e8241236515de3f291b286830d042bb48098b96130425443418682202245ec6b320724844727480980b600348a780150026466c87b829f04da207c06189fe8683016c1a08809234e1394274919b2362150c2898a46901341f41a0849b0b9617844f888bd101246ca45ec05b09e213cc8cd91b10a86144c5224809801a453c120889486830034061914e826f28b4468400d801a04dc00a919b09a612ec3f091b2826f46c400684b7026e44ac26c84cd2366466c3729302801b04dc8958c9323760d04807800d234e17042ae88a31176202409b912b002a466c008904f0682403c64991bb001a469c2e088a1242e168c44f8e4f23661a7c37284f30df920268d885b381724fca006c00d0aef003c7ee400d826e44ac45a836d0022413c1a0900f00aa15dc07184e90966014c2e180150026053c0a0919b21ee41f423a81f7005a03bc00681388aef46c43388011209e06541a0900f236202bc09b912b192646ec2ab80551012144c52441378022413c1a0900f026e029c07180dd23623f740b381950ce215dc83e88bd035e201441b81f08aef0d048078a19026e029c07191b101ba3f74008904f02ce065433885b3234e15dc45e8805106e07d459989e902f60f2c8bd49e994d6439c57748bd8022413c09b80dd1fba0d0480780e3236248d452445b380aa00bc85985531142228c4009315106a01ac04b81f504c20a9c22b8314826f2864008904f0682403c45e91b3002a466c2d1813709e613ac8d891a72166228490b8e4f0d66225209bc13714320d048078acd0026003c8bd90f71fba08ac05589e8826f22f48d9907d0b660044827815501de28641a0900f0dba172c0d78136917b22f45764aff9fba413c0d180ab1f692bb61a0900f0022413c44a802f15da3c74468917b04c22a8c18e4aed8da220e446b8217054e1e5c18d917b154711a48e04a8f84c20a3487b822f11a128b6921902a943328648d984d3149128664ec91b101c612dc1a0900f005e07e4008904f002a466c25d85a3234e1b8c37e8013001e1adc87b8fdd237a16f419c8055122a41f456683670156286248ac47501de24549bc49d9896e136426091b3107f1f948d34577a3620d0480784b709ca13ac8cd91b325de144c4ec8897225622ec64985770aae46ea2d9d32b234d0d06524883f22560d0425b85b301ae004c00890f7209e1acc11791b309d613cc8d391b10b46393c44992931f46154405082d5237520fe06b82cf0141206e40d8898868316cc06b80130022003c87b904f1fba1acc40f834122f6091411591b326ae44aa1a0cacd20fa168c1a0921b1c9d207e26991b3099a12ec8d887e19086469a2d9c0d70022413c51691b326ae44ac00a919b0b46004c00790f71fba1acc2d98053029e1f848bd8333040620fc40dc81f032a04423f0c6b30b4611d40fc8acd20fa03bc019834110361f8440f87d71082226481c8061091116ce25b84eb1c9e16cc8d34a2d8f2e28b48bd4a49802a466a516c011209e035c00a8013233643dc352889f113a0b348e0903908d2098418e4a238f2e46ca2d9c5b31125288608a84290c9a47124f6c2d526e927668d8919b117a403c026800f1fba150c057851313d526b63cb917a920b1b4495848bd845e225600990f6909f1b4411d8216904b1fd43f9924311ae080c81c82170432104c1978257087a205c408c87506f1203e014823b274515263ea845f0f95150e2a186150a911d0e36e8037055e154486e45b38dba00dc46b933f042d15f616e857b8dd6089a0cdc2dd14a504ee90692ee81e31b3c46e88db242e4a4c7ea856d258d026604c813b01e248ac7f540f1833604ec04c80f1096e002400a800f00223fa47c18fdf0a26031c7f28c931fe6438c36a85a30906224c94984a308e617249418fe088e700d42d9419b8276026407884b70012066c7f584730af63f8401a85cb0afa394c7fb88d3114a0dac3a190e328051d0e375822506da4e440088fde8afb04ec0cd8feb0af63f842e584731fce0584586457b88e604ec0cd8feb013203c400488bf1fee12dc2bd8fef26da1e3c7f3457b917e3fdc2e486710db2) (ReplayFast.packedGroup 6 0x347c0880b234e13241a0471390964c8402143418682466c8dd880b234e1b540068f8100b2086c0108c490e2646c2624c4ed00363f748a790f7053e09b46094341a376202c8d386d5001a3e040158059229e086c76a8ed9255a010c2ac855b0aa21fd43f992172486235c9498e21095244ac1a090f70d6607cc4ecce4f252a18c42c8851f106722b4463480b843646ec0068f81108646c44ec8027005241f4895883309b601243fa924b242e466c62490f7003200747ee880b209d312642191b1001a3e0426d8c471c4a31247ee49d9a71a27627c1c26d060527668dd821b001a3e044ec904f02ce00fc3fa9217108646c4925919b10163f74712801921ed38963598a1893b3210c8d889d91c493936925919a9c4b210c8d8821b001a3e0402187f5242e3894724c0171fb9389600e801f21ee311c8cd41398272170c25a4e218dae4cd26abc167209d314e26a919a9893005c8274acd8dae235219ac33515992cce0068f8102ea00fa576c6b32529213636b80a910992b36358820280b31bfc57690f7189212dc0068f8100b23f74566821b2376030402187f5242e311c599919a988f1acc0ce4aed801a3e0402c8fdd043646ec9c28b790d921b8c8d38aed188e46c2624d1b1270a00347c080591fba139c8d38c47817a46ec36a800d1f02086c956855d201e036c4fa4b798d761bea599c4e3234e2bbe36a8aed81821c4e2a892ac8aef140c38942c781b60c5a02cc577159a086c0068f8115da44ac02c87f3058d01668dd86d700b20384566821b11ae085c15382bb0142403a576c0590aee2b3410d91bb001a3e049ab900f270a01143f992930b821f82566c00d1f0200a4012912b26ae403a41fc5a3117915de00681711f010b1e02284b7107e00347c084bf0036466a02cd1b1043646ec0068f8100b245ec163912b0dca4d5c80780b50aee05d402487f50fe6485c94985c1234e49648de85e313e30d748cd4577801a15dc7c042c7843646ec0068f81058e403c26d8a22858f086c069917b001a3e04065816f058d15de26289f1234d0b1e4cc800d0523005c0c34059954646c49c28ed700b20a442bb912b0dca0b1a2bbc00d1f0246c49c28059051a43dc130821b237600a436b8aed001a3e0401487f50fe6490c46b81ff04320cac56643138dc6138c8ea405980b215dc89591bb0dae00347c080290436288c80780d306260a9c10b884b26422bb6065804294471b5c01480b5109b0aec422c043069f4af410b405988120fcc1fa83a9043646ec0068f811daa3b6400d8019002e466c87b904f0d660d3c8d386e302ce016489580290dae01143fa8825248604a410183a706560f6a02cc6b303ee11d40068f811daa3b649ab925d044a4db480782a706da41f401280b501de01143fa87f3242e490c939800b000e4a54727820300b2015c09c865b036a143c2ce832f07250d3e10d91bb001a3e0401586d50aa24ab496380a7016a22a4189900f109a0a9c9ab82172255086e8dd800d1f023b5c1a791b3270a086c7ee801b0032005c8cd90f7209e08b411f82430d6644ac8a7917b0dca4d5c163936d201e118c148907d004a056c42291b1016a010444ac7f5242e2862422c0e10639086e1a791b3001a3e0410d914f0466092411f80bf225645ec87b86e526da008400e822520fa466c827836d004e054c07780410fea1fcc90b800b0272170c40591b124a2172c8d3480b801a3e043448845234d086e1a791b3001a3e04405912b045a08dc87b917b004200748cd904f112a469c511821b236205ac344421b901644ac35d8895234e1b5c0068f81005205ac4028041201e1fd43f980db242e235c2f191bd06ae028410582a70616086c566c36d07b5288e00680bd1f0122560068f810dc6225406091b109ce12c244ac167001a3e0401480410fea485c422c843251646c2405c00d1f024d5c92e900f054e009402a80a910a2469c44a80410fe6202c4224895801a3e0444a8833801a3e049b6817522f50d3e0068f810476093c1268247225645ec8a790f70042007400c919b209e3f7426b834f234e00ac419907d0716087c15382cf201e01540548850906700347c081530d1220148d8900f059e036c050434f8d4a00347c084d7048e43dc126914f049e45ec11d912b1dae20cc9ce86f1201e41f416380250152054c145834f0082082c3fa86c5242e4ecc8de49f1801a3e049258843233613448d849e9801a3e0426284bf23622456982919a912b055c83e4845812e155c4f8483789ce1bf2419c00d1f0208ec126912b229e0b3c40fc6f10445201605482b08d131b54015855101824ddc96342b1804a0ac22bbc6e51dae0b1a1a0c6bb26e10ac69bb85c08557130c37b41f384da40e20ccc3330405065e37291d4801b003444a40f78c22177a07ac07d0a85024e08e91ce801b0054006402d835e0154136802d03ee03bc0ca806b0ffe2014403880b0fae20dc42080930d1207bc1799038801b07dc1a0800d229e466c2bb907d01ea090411491b322561b9407b80d901be13cc8078fdd002247540168055209e46f419c891481ef15dc83e919b02b603d4006914f045244ac12091b30dca08941b68223054e08f48bd86b303f60d048d884cd01ee403c0688fdd053e150c4f4826d0a26014464640f78ce213340ad8341014e06bc0038833112607c450c8e4f0bc6))) (q (ReplayFast.packedGroup 6 0xfc3f988d70fea492490b93a5229e26b48d987af233604448d884d114d64fac87b851300323f72088c059001a3e040b480e11fba065416d85a7066e04423d7d04f000e44ac0068f81201e20748bd8237066a00940b480a7007e26b48d9802121ee1ae402c86df0fe64a4c480887a866b413c0068f81103a45ec0b48007225608dc80780250f5e27c48d880b5007e1fcc46b8335274a085c411914e866b403c0068f81004a001c895904f103a45ec11b816913e246c405a803f0fea485c34184db066a26b48d9800d1f02413c003912b103a45ec11b900f004a05a44f891b1016a00fc3f992932166469c2718187134927c60068f81201e02c4827800d1f0220748bd8169000e44ac11b900f004a00fc3fa9217120243dc010919b00b2227c48ac459236524063fa924300b20ccc78e820323661acc36f89148f5f2404827800d1f0220748bd8169000e44ac11b900f004a09842108a8f23622a8c8a787af007e1fd49218f9313e243da547c2611202115c827800d1f0220748bd8169000e44ac11b900f004a02d401f87f710c62a3c8a782ad06012a3e827800d1f0220748bd8007225608dc130900f004a05a405a803f0fea490c7c990f7120210844f8c28d15fd2406827800d1f0220748bd8169000e44ac11b900f004a27c43418901236202d401f87f50fe6490c46b93a5042e453c153831904c22a3c7c990f6951f00347c0904f000e44ac40e917b046e403c0128169016a00fc3fa880104c20a347ee805500de144c7d6490193e21a0c827800d1f0220748bd8169000e44ac551914f16662a3c4804f93866607fa599c9f10d3e016425b8f99053246ca4f8c9f1236626b640e89ac93e327c48d88aa3229e00347c0881d22f6001c8958237201e2ccc3f988d706360a9c3f04b33801a3e0401280b116651f86003912b001a3e0411b900f004a1f8410b4aa3a09e00347c0881d22f605a4003912b046e403c01280b31f2600fc8d987f311ae4e943f0c6dd0fc127c60068f8109b620748bd8007225600347c08237209e403c0128169016a00fc3f987f5154646cc02c86df2526485c85991a7143227c2551c00d1f02413c003912b103a45ec11b900f004a05a405a803f0fe6235c7c9884f229e2a3e153831a903b00347c0904f000e44ac8078025103a46cc7c9914f09be203c3f988d7109e0a9c8e084690636413c40e91b31f26453c8e084691546001c895800d1f02403c012904f103a46cc26f880f0fe6235c42782a70fea490c7c9914f01ce2a3c18a4aa3801a3e04827881d23663e4c8a780072256137c40787f5201e00943f988d7109e0a9c7f0880115460c6c0708fdd00aa0654035826106292a8e40e91b31f262a8c8a74fe18f5e403a7c9c007225600347c0823b201e0094059932710964c840b5803e903b00347c0816b000e44ac0068f811fe243dc116900f004a20749c28044903b4e143fa92171fc21a7c35c83348f5f00340588f80866b28648cd4007801a3e04807802500b220748a780b3000e46cc19a917b26da21bc83e91bd1f26413c0a987af1fd308fc3588339007e20ec1014f93903a453c0068f81003a43dc11f800723660cd48bd936d20fa00347c081571fd22a9a19ac00d1f0205d400391b3001a3e0440e914f04923fcc87b900f004a02cc59987f524860cd48de86b71fd201643758f930666413c37c80171fba0a7c0f9826d13361acc07484ed23353fd633391d09fe7001c8d98ff188b201627f4c00723663fa48cd86b91fc13fa60a78007236600347c0900f103a453c059802500b23fa48de845921ee08fc01f87f5242e3fae26a85e29fd3001c8d9886f00b11d263a483289f2700347c082490166009401f87f52486080c0ff86b304da3fac8cd487ba3621be40068f81004a12dc27190a1234d1ebe87b84598d764a7a1e8c0590eba0b6e94f86b72379001e0068f81201e20748a780b300b21bac76b824d1f263fa40a780490fea1fcc3fc921710f6088c11282a705b60b5c1b68ff123361a947278599000e41f4410839122f6101c22c83d106561d748e087af2379001e0d780069fe33e4c0068f81049a02cc0a780490fea490c01090f71fce3fae00d8fdc9fd300347c0881d229e093402c86eb1fd2413c7f890f71fd620848bd8169001a3e04807914f0166266400c80e49fe33e4c0068f81201e009440e914f049a02cc7f4904f00861fd492180590dd63c748bd882120fa054c5534fe9903a453c807801d1fd243da7f5c00d1f0220748a7907d049a055c5534f9380b21bac0068f931f013fa60068f81049a005c00f8fdd23363f9c26b884126423ed27f3c6a703e53f9643183029fc71b3c26586a71f3d3f8694f80589f57226c02c4f93896e132c25891a6903b324c02c421b8d361a4c3b74059a376086c02c91b31f263eac87b881d0d4e4e5a40ecf93103a3f7410d800d1f02237c9908fa89fbf1a9c3658a2d03e50b1e16782c69f6b00949d64fab9f564c8446f8f93237601648d986cb04364ec47d6c02123353eae7c9881d1fba086c0068f811f5302f42e84fa18d9603047cfd34b00853e6600684df1f013e4e0068f8100b2137c8d9481d80b246cc0068f8109be2072712c36d1169312600680cb1f0120768dd805923661b2c10d801b002e466c6aa904e90171a944ec43418d96154440e4059801a3e0402c914f0192) (q (ReplayFast.packedGroup 6 0x93c1eb900494ab161c37f4a258fd615824f8c6bb041527a6321921293a3328c6b58069172126b64d68823107627440488b91038e2c024e8cb57038e2b024d6c423084a1cb44e88091198631c45ab89ad19b127463968ca31ad62e446c389ad80d2245638c8fd69207315c0488c2a9203240404886f51ab1240637a8cbc90f7071c5bf483b8c8606a2411c44307ae11b240ec02909921b7402292a909511f8635981f28fbf13ac92747c18d6e1ae48cc454f804a02cc01f419982d2066441d804887e31b7410b43d183e602fc95b41118d4e1fd43f9924311ae2344101884f0826095c08842c3817e4adc7f342b58cce0702109c57d05ba050c05241ef817a0122088c6d10052213c10c8321087a0166161885d1031003615a800d1f020164088819b225600a40f7821321ee153c021932111be1fd4921921707e2175c2cf91b309c6466c3598e4f07a2080a2cfc6d10d4e1bda2a7c05902220fc42eb82b5001a3e040cd912b005207bc62491b1108613848d9919b06de413c2a782d5229e02fc724454fa6e604421f8d1a70fbe0164088819b22561b7415a800d1f02084c87b802903de3b5476c83f1014e010c3fa87f32486235c94990390406407c10b847308260c8421e825710fe21dc1d8837887e3469c02c8111033644ac0068f81042643dc01481ef07e2167c8d98fe30fbe0164088819b22561b7415a81ef0a9e4d522cfc05902221f7c3e082b5001a3e0410990f7033644ac0f78ed51db21b7c276919b0a96153c44985e324b246f22a7c0590222066c89586dd001a3e0401481ef11ae085c15380c9017a453c9ba8fdc8a971b7401492ad00861fd43f992172486235c94992951c9e40e4101901f042e12a428085910b3e104c190843d04ae19641c943f1a34e1f7c02c8111033644ac36e82b5001a3e0410990f7005207bc76a8ed92362312495680432572153c2a587f50fe6490c46b92930406407c10b84a908260c84153843d04ae171433883f1014627cc441862724d11f7e10990f70d4e46cc9f280588f830ad40f78c4a856b01640068f81096e175c8d384cb2366016436f89e8842701640068f81042612dc2eb91a7099646cc36f92628427084c15a43a3a726178a109c213234e0164374802123360e8c5bc91b2874700347c080590222066c895802903de0dbe9d1835f808e227a198c0ed13d5084e02c821312290ae62d393a6856b0074827421384261a947d6421383de0164088819b22561b740068f81042600a49a64213803a355a0fac5650fd6231a0f7c11100b200347c0819b225608b487b8059001a3e0411d8914822300347c08007225604440f7822d135907be0068f81103a466c08880072256403c01280591daa3b644118fe100861fd490b924303de07d40a7817920fa178c0d791bd13a2393c94a801d21ee40e4109886f2365084e3fb88350f5e17ec03481f083eb001c895800d1f02403c0128823103a466c7f080430fe6235c0fa821906da07bc3fa92430222007487b83df0d660cac10141f583de208c0068f81201e00947f080430fea490c0888683003a43dc101832b07be00347c08823201e00947f08043000e44ac36891b30d921fcc46b836d04260a9c7d586fa83df208c0068f81201e009440e919b1fc2010c3f988d70fea490c90b8475022203ec003912b03f23b5476c917b06be07bc1b683a3073e08641098129063e1a0c15a82b91c9e005c00e859b1fba43dc02a820306621f7a0f7c35f06de07bc0a291d10cd205120f7d17b029e07bc7f08823001a3e048078025103a466c02187f7106a1fd490b89d11c9e1f842fd83b503e907be0888823001a3e0480780251fc2010c0a781ef22f61fcc46b80072256407c10989030f2e469c153914f23660c6c00b884301cd0dbe006818522f6001c895907d06de00347c0815d06be403c0de8a8286bf01643e091c083df11240068f8122f605bc22b8823201e00947f080430fee20d40f7835f0cd607d44e887e1801a3e0440e919b1046403c0128fe100861fd490b92952486044400e801721ee3f74034903883df45ec411800d1f02403c0128fe100861fcc46b8007225607bc8a780eb055a4c9c3f091b283df45ec22b887b001a3e040b7830f104600347c0900f004a20748cd8fe100861fdc41a87f52486485c08889d1003a4a5487b9039002e3f7403481ef165e024459b487b801a3e048bd816f08ae208c8078025103a466c7f080430fee20d43fa92170222064c21181ef03ea11ac187887b022e04542f18671237a46c407092090e5d21ee8078a9901222a7a1afc00d1f0245ec0b78fe113323f8443d800d1f0245ec411900f004a20748cd80430fea485c4e88e4f06be24024e8c81d2336044435989ad803a43da3efc87f0fbe49ca1afc00d1f0220748cd8823201e00947f080430fea485c2f191bd248604442fd83b11436080c1af90f6920317ec2f58a250282295243dd17b000e44ac807907d074606f41b781af13a1208e0068f8118a6207600f81108f5f1a9c36880250fea1fcc92188d711a2080c478884f04320c8420982b505720cde43e885304f50cd634c810c8223001c895800d1f02403c012904f103a45ec11b8169066a029c01f87f5242e044434186dd0da2469c8d98e4d05b7135450c4111a01e00347c08025000e44ac827881d22f608dc0b48335014e) (ReplayFast.packedGroup 6 0xa0c5f6887b10ae472a906c3211061215e42b92078fa23f2a8e5d20717da472c5bf50f98c8243e2903c28317da21ec8e48856a1c7216c15e48579922438c9038d6703ae108c0d382eb189628fc6af90c9061e354c65e8257241a35a43279209238a016c07d811519e2104c0fe875d229e215c13a520d834e357c20d87191202243c42c827704f607f402d90fb19e1438e8718423240f359c0e68b7ea1c747dc8718c90a3fb18b444850e3894a112423591f91ace312c6868d69075233c420d862d21c547de21284490f9e11ba8f8c25705e223da8e5c1c9147d472632191c18fa246ca8dec41f07b211b28ddc141074146ce330867aa36321b419e51a78892466e3e7846ca3331f3c3da517b8cca49fa8a7c41303fa0f141a1512b888a0c3c23550fb822a068a862c44521892a8e20c8aa30ebe20b448990c0a1f31f4c3db474b86b21daa2cbc74b0b2d43de97e87a6a1d70e2c0a2487b97da43ac43d8af0a1d72bc45f690eb039e43bc51f50f38e62148a877c6430aaa04d63e88134a1d7359c0e98af09ff3016c13e485d8d82082a40cc43f031a21fc40c887710ba3fe2872c32f033d438e19081fd0eb6224486ed2030679436e86091fd033d436631e89d0a1af108c96a50d587de0cf2869c0fb0345433619083b10679432e3f6819ea19301ec90a50c5861e47e2860c7190c6e1ea285ec4310f6d233e31b88cea16310c40d3485790da215a131c3ef04c60cf2857c45b07d60cfa850c8ad212f140428f50938cbe19f2845c6bd0ede1a6c39544a588861292844c75b20410a0e1418beca0fb0c841d89004a0d31124235500b885a402a833c5850c7e19e2832c883122141863ba88aea0bb1fc43d2505b864241663af9004a0ab116c8f487a6a0571904815504f910e1462812c643204940ae33087cd0cf5409e0948180a04b20ac811c017238940861909005882e4012418c43f0cb604cc3ba81b906f221dc418501d8cc23922141c2831a4a478c1418d250396406c5bf89d5885a275280dc1d91acd40463e6867ea01f08b488249d58c862a7a141c4210506275418889091ace07345bf900b80f23f727fcc375035e0af27eec113034527567fc8421121227545bf81c91fb9275621089d51211401619f886d121a1e927fccd6703ae28fa7fbc44908421f3c2378ff3a412193c14a87b69ad710841858d6a9fe3164c2ee4fef80f248227f0c20f06ed3f761888a3e9f97155433f4fad8a0215927c6c11d06c926b634a89ac99df162c33f4bdd8eb21d6c67749d5831e27a432191c50842112433087d1268e1f1c236874d068a47c4194428385062bc243cc42112110e0e42e88788507053c0e881d31f5a0a0c4ea8382963f18cc4484a8786b21cba4eacf8d1acd0e0e58f89d50c86348a141c14f1f5a074c0e381d1039e270451e8a29031e190c4158661238a2a1c14184490fa21f1c203846d07060d141ef4a87839e074c51e814f1f5a07444848a2893ab3eb458f8a9f13aa2b6c5ee81cf145127564ea81d503a226924eaca8703ce27527d6c421085a2c7e58f8fad03ba072c5434fad95b6071c5ee4fab8cc647627d2d2fd04ed3e662128d7c9db3114476c45558aaa10847c6c31112113e0638885049e070da4200829c9dab164c2db490988921f4423745558fa21552480c6330eb21e9229cc7590a7115562aa841f120235f448485230c7a274422486610f8e04369a086e70219048e09191c4921324242aa4e4d8e322e82484c41f0b0e361c1ec89089b0f11242364555919a15526bec30f1ad711142374d59888a0b9266cc6432601315e190887c93a3197c33d455599b216142c385670cc21f4476a85551ab235ac5c889d119ee361c38c8c571c9235f262bc47f1546315c28e4aa3882618c403488718216067a2aaced50fa219842248cd9120216142aa8d0f171633d46bd83210316106431d83b10f361d6c551887110da1fb448687a91c9a067c135887f087e10f45f98cc31db3026c8fa4e4d821639246b74aa388320cf40fe8c508aab3b5466c89010ace140455184130aaa34745b386370e321d6c034851f110e1ea2551c50116be341431c8aa28aab140476a8cd90b0e159c7268ba100d2161c6b484490cc21f443e38cd90dfe319c0fe86f50aaa3e9401080131f96135477a455598ce037c06a80e100323c7c8fa8fef214608cc605908f117e155276ac7d10892190c21181a901c211ba726c7190c6e104c19086610fa20ec43ad87a9121a243c43688ad067e147c28c80fb00b601a48738b7f08fe2e54724c63d0cf5355e04d82e499b3161c3e88c910cc219ec31e85ff194d315e456882896672ebc37a8bec920324042c387d11665314e37684b0910f221c4884c498d8a082a599c47107ae198433d863d12112bfe282862495471c644678069121e22b428f4a9f80f206a254cc29b151f096c393490992122bc42ff8b069213181c4844a838d7a1dac4d6c69b0e4d245622183d32395240e5de80691651240622185850b0e036c071831101c247d44808bed175e1bfc5de89e916522fcc03489030dea2fcc5de8ef5007a2a4c41184250e5a2454605490397e62ef43e9872d18161bd448a49018fa20384187831101c6036c2c2858714aa27a45418903120226b2541d00b1e063e345418b7f0dea2cfa541c1c7151e01a460d8a8315692a3e6288af91507))))) (q (q (q (ReplayFast.packedGroup 6 0xb943118617002a004c2a39349274a03649af8c9ca74b064420283ff0e36027c1724b438b4e0ce463d48e58c46063c30b8ddd1b7a09c400a80110a8e3aa470d8517272d001620283ff0e360b9415383f9054206440028c6d168623946d180150026374c9a48dcb0d560c0c81c9387a4862182472c27106062184472924300760804999d333004200546d553339b66004c7234b438c46185c6ee8dbd04e200549d34005880a0ffc38d82e1054e00149a48b430d5a40e441e8863060610141ff934705c9001620283ff0e360b8417283f90542188c30b81910042151c0028c6d814e027a002c01d00420a9c0c8800518da4e1c99982710606218443288e5264200ec01f8e11029e054c0b48e2b21d63a42999cdd3097e4cca9c3c021270e010a636cddd1d5209c49d24005804231b40028049270f1fd43fb921710c60c0c138934d9ba6371c35582da800b009c01580210322053c9a68005028a4e1c1c58e1302d23a4a9c3c027000a4e740ba9386800b1c146e480051c554e1e3828dd11d220016138851700094d36013802b1c363adc7198169273a3a6a636c02b096e4ccc63692371d6d4cce25b92371ba931b6138830310c2239401d92371d412d0e311861d0c2e18849a48dcb1cb202fc636830310c2219447293210076391c00f8e0711ce07bc01f84b700564d32473c191029e05a40a98e4521d6388a38dd3330e36239c52283f9080a0a849c3934916854eb69d6817503dd4eb605f93490c46187430b8621096e05d401f802b004e28e47118843096605042a280090a2a2ab29bcc01f1c0d4d362588a3898db1b2437886e51c96395401586a109963e7a5a1c191181a0acc0528de8948b36ac9ae824d04461b9472a48e78e364ccc473935d047e090411186e51b71239e5a1871b07f210141509333270e4d240c88201107a218c9d088e7014a3692473cb4307f210141509333270e4d24100883d11ce218c9d0803b0e36064452280a51be1291605f9349003e064405283f9080a0a840c78de501ca29125d9d37501c92d0e38d83f9080a0a8499993872692372c6d1823f07f21014150819126f2303238dc3f9080a0a849999387269231b46e5871b048208a46ec925d1b991c6e35680150e0a063c0c89039107a239c431871b26be48e46e282b316862ecc0e48302a47306449a64c6d8c2e188c00a854707f210141509333270e1c149a4819118da48e43568201107a239c431803b0e364d7c9d0934d1be14e8615980ad060548e600a93a51c8d31b600a93a11c8e145c63682af247238ea9d0c015048208a49d085171d4a497473353a184521ab40088705031e31b45a3871b05ea23ac50082cd009648e41028aad020a38229c3d3490c46185c6ee8e59274236f400a85471d52145c60a824104524e1a9d0cddd0c46063c30b823f165a4e8470d801f274f151c75493a58a2e30529d0c1951bb94e6e0528dfaa6670fe420282a10c46063c30b8021003a151c9998ea91bba386c28b8271272f06545a353879ce2497476453338c2e188c0108547003a004c1fc840505424e5c6e98da31b8e1aac9c38dcd04461b243728dd9049a4cca9c3c233270d4e5e0c88271272e145c6369239014a4dda91cc61d07fe48e4111539784e236cc9cb8e6704461b94752824d18354e5e157823318194e1e15786d70052085c423937da42e0b6a8d6c043235a4ec29bcc2b3014a37129a4d3792692376a9bcc26d04e2395a9bbd37705660ab473853778c46187430b86211bd60abc6fd5375832202929b9ce67055a37c29b2c0370dba4d446d184bf108b0644052920b054e029c422535fa6be14542888dd2a6bf375c28b8ea2a6bb4d74114823f1b594d7671d82331b554d569aa8241046a38ea9aace55045239b29a8c0d924154d3e10b93611bf14d3606c809ca69309bc6e55347814e482a999c0211ba6004c00e8da31b8e135c99986f70b4e237c6ef93210d8a4d140b493411ba14d160c880490a9e029c04f8dc4a513191c2159288a08307b4820534186ae082a99fc5fb14a1223635f86bd0b6d21de43b888c8e1b1c34312533ba412005c911533983ca07ac4ca53358b2616e2998c62b212d1d863b087630d394ca6226866702860702992c6990d221dba991c4ff263f13dc98bc6e309694c4e226813d03790f96333813f037d09fe333813f038109e613f83e504f14c0e82092d5937e07344e9504183c6075c58e501ba3d609b41a1485788621ed2141c8572082215c5f68283203542f632790bca447193c911501ba0363492965c11506cd4aa620682ef25514ae679090e904764242901d2030685495e327925685cf19943e342e385ce0ff41715263822e423287dc42921f50a0e42b8bed24c60a0a954c25704f543060c6865d0a0222142ce85208507215c1418d2490d7164444247e78fce162a141cb7f25661f34954828310d6497c86052a9a4be4aa28ddc78123754ace33092b18c8619ea954c3c119e14a163f3867aa507045c2dc52818b362212936c4530f91498e0e58d24a4bf190c8f25257822a488a928c07b2411488e21891c4a3c710c4904853524ed43066b4828319222fb421d90c108b60be462550c199e2222c8e689010c861d6c86091e31abe354c08b921b80f606928e5c75b0e3243048f58907121a21f443682629ac31d6c3ae8d6090f711243e891bc90af) (ReplayFast.packedGroup 6 0xa84184854f0c46185c63d847d0a2e151c38d4c7b896e4ccc6d986ad09da13846dc8db504821b3c5a4ca2d04011c6e00280f307f2101415083090a9e09c438d8da5015a0394500471b83222edc0c78b47013e161c0e68c9a8a9f09c41fc84050542188c30b85451b6e1454063871a89431ab40fd8271040208149ae824106721bac6dc91d51b7d127e2eb8db503f609c40c7819105060654072937516920a9c16e84a1093e36b49ae821723a60802184c6230c2e368c00a80130022151c6e993491b96371c1138dd90612153c9af8dc71ba62d0e30b86210b72168c64b454f8dbe13cc8ea43099b8e372c6e983f90c2e100c3108ddf06d216fc5a14227848223444209245113d03ce00280f3044e3754374854f1bb21a841268c7b2692372c1848c9f108212c499084b709c24d146e98601117931ee010801d1ba6371c26b824d113e05ac44e87fd2689153e00280f3044e375437486230c2e210c2a28309004200746e9935f1b8e12d499a85a31add0c260798dd7019a00e41fc84050542063c9a48dcb0d5a08fc64f883d1082218c990830906060a9c9ba8dc501d2153c0ee89b8844f03cc00282271b8a02cc63d8dd90dbe3e7c26480b30056010c3fa92172486470c6e586ad193d470e010801d26993e7e6ec823f16f2372a113c2271bae131448d4c9fa69240e46e5491b8056064405282dd1b9a0c0611986dd1089089e9a3802b26ea0a9c16e8dcd04661b7410b93651096374c990801f007e058c6e340f3800a0fe420282a1017e0c0448d8227005603cc63d8df726ea0a9c16e8e6d04661b7410b8845108e12fc9218ea50402008472a4c7b80561a8412684cb0d9e3e7a079c02b08ee02fc138805518f603cc7528021003e395470b81f7047e080441c883d10821f5c401932100d603f401f40f3817e12fc0794c7b8d42093426586cf26963ed2113cc7b017e09c4759824d23861fd4423886106060a9c64f801f1c264dd46f993270a9e39a40a981690dd6089c716838b1d25327e31186170a8e327c75051c38d42188c30e86170c42485c9218201147200847508ec58a2e135c94a4c7b84e2188c30b81910dd212c425b84e10a8e31ec76280a505ba327c7528e67049a303a63dc0bf04e203cc63d8ea5054e09341818fb526422192762c2711be2327e28b8c9c98f702fc01280f31d4a31ec12682ad109e4af47da4c7b8446399a48dc301017e09c401c83f9080a0a8431186170a8a31ec28a935f1d7e0084126800903ee3f9c41c883d1082218c9908303054e4dd40748df5004a246c2a74c7b8c46185c2a280bf04e200e41fc840505421c6a607c0290da221124a9c4b709ba23a62eb8eb290cf210499081ee8e3703b45004301817e09c400283f9080a0a84311818f0c2e100c18081fb03ee1ab411f81f31072210499088670e361514474847700560f4401f84bf098a3a8c762801f06d2385419c8b4518f2017c07e87d691d3219c4a984b70bae23a248dc18f140226e448d851526be017c00f87d701fa38524a9c23f0d5a07cc41e8803017e09c41e8800100de14549af8eb109c6175a38dc301047e1ab40f98841264200140c8884312a60f447da802b005237cc38d8e6892a7219c26488e987f209c420282a111d123ae3ac8c9e91d33ae40fd83f90c2e100c31084d51d42007c1b48e130b760ce42d28c7a90cf08fc35681f3107a200c05f827110ce01bc00083d1096e475a472c4c909b63ac2433c23f0d5a1454433801f11ca12dc27684e307a200ac75848e58a2a08fc35681f310824c844718e1502d607bc26485d71d61238e36f930490cf145c35b86ad0dbe4d7c37c823f096e139c1e8802b1d4111660c78b470c2e188408585b9192d0c4e94a804700850c06180827100720fe420282a106264d7460d431388b20012180c00507f21014150831308b21b7c11182a7044a09241d480bf04e20fe420193ad0fee21bc431836306020f04607473f83221c6e16e80a48627001436f8b79062503ce28b80f2862739147298e5d10de1e2472d403b8806188472993a6800b0fe420282a10c4618741ff8617080618848e1871b05c20014472823f049a092439f803b1cb23b241898e9a8e7f100c3108dcb1bb23744189c6bb0dca394c9d9403b8c2e188c30e8621238610141ff871b05c20014472823f049a0924189854707f20a8413880bf0e7e238c01d851726be210c750403b84e218743108a0100763a447508305a73a394c2ef922a807709c40c88bb7031e2d1c01d88eb10ce0c12471c18f1caa3a9400e8517272e385a39fc73f1d4a1aac01d8517097e23a492292948e7f1b5423b82710e0a1b949d28e451d221aec355803b0a2e1a7447189530e7e1f629d2c6e5080618849b68e53274a1aec9d9c69d274f4d043a853a58c3a126c31085e51c8e388c72e85170b9e3262189c4030c42008400f8dcb1caa391470386e50d72394c473869d0ea2475418984b709da392c344800891cb001420283ff0e360b8430b861d0c4618848e183f90542100c47293a51b4609c49d3847d2666090411e8db91b621b9435c936d1ca61a746d48dc10ea2475418984ed1b6a17746db85cf0aa232829d3d3a51b4609c41fc840505420ffc38d82e511ca188c0c786170322151c6d9803b0a2e23ac5a38bb710ce027c182c2a7014e072c18253a587f2101415083ff0e36)) (q (ReplayFast.packedGroup 6 0x2fc0f78043029e2d1c014818f1ce60e647044b47968e2d260c78dc71bbe0d64093814f02f201140138dc8968f063c0c880bf03de010c0a7815f00562d1c875812706b238d25a3ce13273a38125a1c7bb1b852ac62f192951c9e141c2cc8ab11dba3b8c3dd8ee495631af45008edf272a3b9a500c6bd0e8a4ea47708e770e0e4b0207fc0ff1d0a28043cb8e7a955b08bc7204a0181fe3a14001840507f2185c310878b1d1a1e447458e8f0d7a1d143d593a90ed604941ab85b9053626e624a872c91d7057c0f7481d8bbe12d2403c6970e551ffe0d78a5e8b771a943538e7f00423902255c7ab080a0fe4861872f093f081c14d436ba59e000a113c5410e5503fe0018dcf044e39fc07f8daf09aa1ad437d840507fe1b7c37286e31d1239841708e8100520dac9ba8ded00aa0aec4284459880a0ffc0c886df0dca0b8405240ff844e000c73f80130022382c1fc84050536373c0c786170c42168c2dc84591d06464428984cd01fe2e146a78063009a290a22cc6b50c3a188427986fd0dc61b847408e8d0bb612ec2e48d5a861316e42d18c4e844f000c6e7840507f2008400a801f053639046d78e0b044e0c221b5c191014e02a404e8dec8613007c70580151b5e05ac1b583090dca1b8c3708e611d023a342e4881c86d700546d786b5096e123427684e31d063a0434492b51d110c2600a8daf260a3a0c26d88e2844f18743108243045a39ec7308e5326da1b941128e8d1c520db401385df0b9a4e441b588a51fda3a040cbc4e3249d000e20283f90542000c7438dcf044e065c73f42018dda1f2a0cbc0151b5e065c25b84c909be0c220cbc0151b5e007c705816b00423904139818f0c3a18841008247048608b40cb8e851cf63984729936d0dca3a342ef8e29044a17345a58ab1194a042c1ea8c7c8403219c1004197802a36bc0108e41003e185c310848f0b76304c123822d1d0a065c73042278006373c7438623031e185c310847d0d56145c2a3822704e63904009801d1b5e382c2dc84d502d60b6c2d18af5113a2e146a787fd00c601040158029004e3a047308e29245612ac0a0822486130c2474242278c2e188c23e85470006373c743851707f210141508227003a382c23e8b42844f185c311847d0a8e000c6e78e870a2e0fe420282a11c8203fc6d7802308b2089c0928359192e1ee44758e8a88b336bc72085171cf6090c60a43098fca3a02113c5170d56089c0a781791c52135401380bd11e64a52113c51703221aac0c78aad024e1664244889d059a08041168e6121d6057c71440ff831e2d1c00881951c15001623e84b708b24a6c94a400387f2101415086230c2e00146ed83090a8e3a9c0018dbb002600449a48e571c32127c07f804d040a3b0427982271d8d08160638513140103fe75a80ff1bf24d4476085130972323207fceb50026395c35981f70022386423a818f00aa02b40188195137201ac02587ff100e298c3eb884101fe0812471c1910505127e00283f9080a0a841848ea7000636ec00993490c2e188c2a38ddb093e1ab46fc80ad0bae01342748a010a263b02356c1910bae013404f449f800a000c6dd80131cae4d241fc840505420c247538ddb1da21ab43f0849f107a218c4718ec7099e3b049d093511bf1238e00280031b76004c72b8ddb0d5a3b449c6849e805b054401646ad845209047378ec70dca4c7224fc1911fbe3b1c2758282800700141fc840505420c247538ddb093e395c00e8e1900063b1c12684d70d5a238c38d8ed091c74dd416e8c0f1cdd1c6e3658d548d5b00141fc840505420c247538ddb093e395c00e80031d8e135c1268e191bf21286012836e80073a9c24f8e570942000c25b84bf0fca3ad2250c6bb0466238a001cea7093e395c35d8e1909421fd43f992172492235c00186ad1d6a1c6c471d3711cdd1c6e0c886dd11aa4d3a356ce191d4e063c30b86210b724fac2d185131d82139c647806916f5000e35d8003005600a40138eb51cde38c4371882104163a64195816926d5127e05f823f0fc2210499086ad1d8e127c75a802b097e010a356c23f0fc2210499080bf09ae3ed40218fdf1bf200a4768937505ba39ba24fc23f0fc22104922938d188e210c76043099bb6008400a801f2692395c6dd8e19047e0c2424f84a08a9f009c0a9803e894305ac0f784c909b6137c75a8ec110863b1a24fcddb047e1fd49218fe71d8e127c9258eb4893f13246094309802a36ec05f80211cae08fc00f8e190922123c18487f50fe6490c949903903fe3f9c358832b1d8e3b4c2718eb51fda1dbc3a28ed6861312dc079c16b009100161fc84050542188c30b8621000a03cc1848271093e005400885470b72153c02686ad26661284751935f018e2802250c4f309d23a942508ea08d5b09c428b8c971402168c05680c71bca4d4470a454f8c42185c00a80110b72188c2a3830904e2153c28b8c970b4631ec2eb8e128a9f005499985d71d42128437f8ea489431ab412086cf098e2d2224fc3f9080a0a8400280f30612153c38d85d71b6a127c28b93331b661ab400f8da70942490c46e88e31b72090436784c70ded127e079800507f2101415083090e36175c6da8271032231ec9998db3003e369c250883d1006326c6d2849f013d326e02a80ad00dd31ee311861708fa12ec2a38c8c8e37001407983f9080a) (q (ReplayFast.packedGroup 6 0x213607f82130d9236e402f840500760ffc2558c4f05ca2b346ec8df71d923a9442692371cd9213601284d510992b36119881f1cd912ae70b80ff0c3a185c31084e10b7212ac11982491ab639b474b86f1273a2072255c0ff1bb212dc2708ea502d602fc02487f5242e0ae4765800309563b3a02fc2130d9236e407f8dd9017e000c20283f91d662b3401085310536395400f823f00be13246e788e31d9a123c9d48ece959b3acc6dc8ea5097e280627d88e28d63394c3e541f3a1d638ba02fce171caa09b411f81f7005611dc05f83f9031e100c76583690d620ce47f481f318f22d1407e883900be1f5a364c03b01fe000c20283f90d6a1b2414d8a010df636f4010840507fe1b9437186e11b5a0b8400e82af1b4e37046da8db30c3a185c31085db0b72168c2e48ccc940300ec1ff861d1402283e37087ca94034e1407f8a0f1402101401d83ff05ca0fe4364829b0042000c35a818f0c2e188441b822326ee081c00e85b9181e08cc0148b2f183a010c61387f30216235c70d8acd1bc9303e6e68e711cd20e246f54bb385c24dd2507c0030d6a00ec20283ff032202949b882e08d93000c07f8c0f0d92032401d8003181e1b247018c970d6a10141ff8a0f27020b82507c03b0006303c3648e03192e1ad407f8bb326ea38a4507938911d1325e2c18c971c69396e1778a089c6b03fc500840507fe0b9450a8e29a4ba4dda701c0031c031ad49b4872a9bc71b549564ca5847e09247224c0f8d6a14c4395869726091b2601d8dbd1b46000c35a80ff080a0ffc36487290e5a1a5c6078ca51b5a0b8436b93751b4a0154056802f1bc64dbc118935d268236c26f1c55d108636d2652c0ff0076000c35a8da30d921cb43948697080a0ffc6524c0f880a0ffc6078ca5994a353e1728222994b1bf464bc5832415303e6d98dbf0d5e36f420283ff1b5a0b8415793751b4a02b40178c0f1b5a36ac9ae81f323a63882607cdbf1b66185c310801d1b4e16fc37e85a70b06284a364cdb31b7a1ad420283ff0c2e188436493711b5a0b841578c0f268200746df8da70b7e169c6684c0f9b861eac1fc840313e227be00e83648d9336f435a86fb1b561b2437286e31b5a4d746da82af006e1f848e982168077000c2a6803a91d3132426a8ea08b6b08fc3f0403b800627bc2da821301fe37646dc8ea5017e00ec6078e550fc21acc420932111d20f447da80291bee1cfc73648e9896e12fc4744c0f9b7200ec3608c0f194a1b2437486eb257e39b402187f3108a325a652c7070d824ad46528d4f004a1cfc6fb4d4f8d824ad4283803b0b6a3a9402187f5242e00749f58e16994b06446a78282992f235c46a8df680771c1c119823f049239b472a8e970dd61b0401d869c93df000c10980ff080a0fe414d86c1181e329464b8dd9017e27bc11982491ab639b474b8ecd0dd6066c11288211bee0db4717802502be173402087f300164e4400e8e1693df1c1c3608c0f004202fc0c889ef1bc637f627d82829bc71b9c25a8ddf8ef21a724f7c0211d4a1b04383861d07fe185c20186211d9a373c75986e90bae1a7400e87510f8e16e470b87ab0b461c9c2c189ee9b9f00ac9554d5b846609247368e531d2d325e36f800307f2101464b829a9a9f10141ff81910b061cf404f82de994b084c00183f9080a0a6c6dc86df192f1b0437d4c0f804212dc2eb8c0f053236e2607c4b7181e12fc14c8eb2981f12dc14c8ea48427000c20283f90426303c64b8c9f00420a6c2da4c9f896e175c26f8db5097a36ca64bc213192e13646db4c9789be084a647cc8f09ae13747514c8f9b6e133c6d94c0f8426137c6078213096e03fc6d18dbd1b5609b41208fe7107a218c9d08da5189e31ee2638db4981f084c0108c0f09a636ca607c021096e03fc12684d709963a846078c4f880a0ffc0c880a5247a12c2607cea9080a0ffc1728df1056630aa2dac6bf0b692dee153937496933a845588e46968f033405f8dd6956300ac7f14a01816602fc6e249b981da482a478c7871b7d0e2602a80ad0aba0e22433c03126850e661208fe6842703fc001840507f2084c1cc8da31b661afc010829b1b5609047ef8dbd0e0e1e446df8dc30f561ca22dac53125690e6607f824d000610141fc87970f221e2c1cc80210536219c2da8ddf1d3a396c1618fdf0052009476e8e731bfa0e342be4867849a378472e82c31fbe00a40128edf1cea1cfc70045b5804209342da93a91bc6397c1618fdf005228022dac021049a16d44dc8e9f1bc6397c47888671fcd26e63d589b891e306440a7815f02d638141c7814483df01240f780cd1bad0e6630b86211d223aac75783991d59084e07f800308fa1e5c3c8878b0e960934109474b8c2e18846d88dbf1b8637041ccc6bd27521d143d5874b0b71084e00180ff0f2e23c41cc921711ba4ec407f80030f2e23c41cc921711ba4e643c586c90d9e1b441098eb71d761eec75e48f18f161e443fa9321242e237c9cc88f10da21a9455848f1a642237c9cc86a50fea485c727859911e23b7c77093a91db923c699088df27321fcc46b87f5242e1a9455888f10052085c15393751c061eec70048eb805612a2109c61d0c4212d44758e750bbe3b7c6f082131f6a3802475d26b168e1eec6ee88eb1c652d1e71c88eb1bc50e6612686a5113e393c2f1859907323ea46e843999692) (ReplayFast.packedGroup 6 0x17209cc19127420c0c9b08df280bb03fc01d8b470006084c005805f0d6a01746ea813904664dc46e641f38aa2377209cc02b01fe04e46e580211ba6010c3fa87f7242e22ec94a80fd0d06377495681538aa6246c6e241398056000c35a840507f207ec14d80430fea1fdc90b88bb15da374c07e8ddd06121d0202ec03b00ba03fc09c823f07f210140fd829b182a304c24691908273017407f803b168e084c005805f0006188c20283f90c3a185c3108139053628e401581f304924d74652815326da394c4548e230bca39743fe85cf008232644739379232107ce35a8aef0b9904e607f803b0006084c005805f0d6a188c30b80210a8204e401081f309ee310a0f9c23326e239a209cc6230076185c010854100ba03fc5a3800b005607cc45088a9242e20043fe8c9b00e2010c02082330ba215441d28483020e007409c43a59d520e946f84139827238240cd8de48ba3008427b8d4c83e700ec07f8b470426002c02f81f3000515e607484590df50e960cd8e6683e700ac01081f30e0615e47d192c7074a399a2bcc5510aa61534198c623080a18741ff86170c420644170939a83e70074015889d0ffa010c02082330e0605ac70440fd8aa215e202ec0ff00762d1c00182130016017c35a86230c2e098413680fd0fea1fcc3fb9217252622ec02e8153004215043a08021003a07cc2bc85511d263a84709934105723ae20f9cea902723a6c15c93411db9054e311861d0c2e188451c8e450056054c9b68e531c46234c72e415380564d74198405d81fa1fd407f826d04c200ec00182130016017c35a824902a607cc577805d0b9b39641e8c74106124642198ce3b21661b744228de886131b7c24686f880bb2bbc23b921704c2188c0c78617004215043a08ea9252a1a2c00e805d1c3507ce90b826d0c46063c30b8e4b004215047508475252a1a2c00e8e1300bb2cd402e810082a703fc124803b168e002c31186170056392c0108541066103f607f826d00762d1c109800b00be03f40158029004e39a47258e2d26da00747498e13049205a402440fd81fe09b401d8b470426002c02f8043008208cc12480fd1cd2392c749936d003a38b40a98e1281fb03fc136803b168e084c005805f000611dc0f98579116e4a4c96386d501fa00842a68e5883e711dc07f823304da15442a980fd004238ec72c8a4505ba37a207ec0ff04da0984109803b0016017c00186230c2e15043a08ea901fa04e672c801d1c3503f60c78b8b00ba041c07e8483112625ec3eb405f8c46063c30b81911bb236e475f8eb3168e131423b802b00be04e41368e550042150427c8ea516ee25ac02e801d1c2e04043fa8043008208cc124814f02a639b40f98e968203485c9398101090504e66ec8db91d7e3acc5a3805f00561314311818f0c2e04e472a80210a8213e47528b77191a00741038e1719da04140858041008e120a09cc05f005613140c8823f15de010c1e88ec90fea1a0c4008c9b1bee211405282dd1cd9017e01584c50322144c75280211caa08fc136804307a21fdc3418863255a154c9c18df6801700ec10980ff00be0c246ec8db91d7e2d1c0058021003e395470b823f04da136c0b581ef0fea1fdc92188631f260c0c74b82a724520db41c5838d1c5e3b342e6937e801703fc109803b06123afc6dc8b471bb2017c3788ea509a216d472a801d1c2e04e47178e25001504e66ec8ebf0b6a395400e8e170a2613449ce8e97049205a43f081ee8017009c077815300821fcc00581388b6b134436485b48613000c35a805f0de21bea113c1751c1902fe8ff85de80bf017c9c685d1007602fc6db8da30c46185c3108227004215046d9801d0a260c246d342278006017c424870700761ad4311840507f2185c14d924b044d212605f8dad0076368c02f80ff080a0fe41ff82e11b7a0abc424802109c60a6c6d5826d18d521266db8da30c46185c2a08db30a26330a2e8c0bf1b5a00ec6db8da300be000c07f8623080a0ffc30b862126ba008400e85411b66369c2dc85130b4615341708dbd055e330205fc03b01fe188c30b8621168e02fc119935d1b9a39ac010801d0a82399c2dc8e090a26168c0768a42817f03fc01d8b4700be000c2e88dcd005202fc02187f311ae38842a68ddc817f174401d8dd709a202fc6e945d180be4e342e848479f06391a2e8c0ff00762d1c02f8003017e15342e8801d108e00a402187f50fe6485c46b8e211d863aa49458e1a908f174400e8e6b1cce382428980f30fc31fd490b93ea8ba317447358e671c761f84364d211188d174601480430fea1fcc92188d71c4239643f08ea8895739ac7338e3b0a2609b464640bfa496017e24d803b042603fc20283f91bb236e475f8e6d017e08cc014805f1d9212ac75280210536395413689e101d2254c1e88683108912ae0148233017e144c26880430fea1fcc90b88d7252a1a0c46a821716f637da02fc029046602fc1578e211092212c43193210606010c13684d11caa0084752403b842603fc01d86c91bb23b246dc805f095617447368233005238844239243003e007475285b51ca9174605f86f1003e00747528e55047e1f844209321109a37dc62784b70ba121369c58fb48957017c10986c91b7203fc6ec80bf00763b2420283f907fe12ac62782e51bee0acc42680210536395413680e513ed)))) (q (q (ReplayFast.packedGroup 6 0x4c14d8e5504da2cb2063c05d1bb2000407f80c7021e017476480ff080a0ffc1728df7056603f2087c00526a2000207ec05d1d923764002800101fe10141fc9239103e37dc759855d00260a6c72a826d18dd031e764840507fe39b417082af018e004c9aa40c7831e2cbc05dc011032a385a02ec005000200ee27986fe800b000c02e80050076153475f403b8002004c0028dd701fe00ec02e819b1bea02b400080151d46000c38386230c2e150420283f9031e188414d810f0012090460a801103fe304c23f872b18321af42df400581fe0014001803b0c46185c00080150a8201742a6819b0176031c20283f90026004414d80fd02764bbc44b889d10060b341cc8de9246a381a09dc013031e017c0f981ff182503f6267805f03e6306a002c0030c46185c00080150a8201742a680ff017610141fc8ea50a26004c008829b1caa385c13686b3000a133464640bb80ba000c05d854d1bb102ee07f803b00ba066c0008013002a374c2678dc50176372c12080151ba600446e380fd1ca637843668d5481fb00446e38dcb07f2100c6e88361066630bc02689e480bb01743118617000200ec00a854101fe10141fc818f01fa04ec6eb8ebf040a207c1538013053600241208399165a305441e80651fc9081602e813b1d7e3b0c00080151d46375c07f81911d6212f41c48df5013e054e02682828277000400980ff000200ec02e80fd0c46185c00a8541080a0fe414d801102761bc440f82a702a6031c1808205009a12c2180cea51c8e07cc42393870731054e6ec8dd3099e054a09dc6230c2e150409d8c95182e07cc2898dcb048237620f9cea50482391a09dc1f30276144c102804d191a12e42678eb282773a842a88ea881fb004c087801500be03f42678dd904da395207ec01500be187431080fd06021bc4008815304da395472c86cb0276092c722939d060f394c40e41539b9637646ee8dc704821c6a07ec01500be126c07e8dcb1bb237740f986b3048231141a08031009a482c6e240fd818e09b42898e551cb20c1c07e410f9bae09b4004405f80be374a074c6e525fd017601d86e506d500ee01d8139007603fc000805d07f2101414d80e9021e4d540a986ad0603188c30e86170c4237541368a3882a7063c00886ad1c26002c6ea410f82a600ee202805d0076000407f800307fe0b7c180810f26ee1ef418483a507322104922801525de4dca1d2cdf7055a39b2184ce3b055a37a2087c03b01fe0c0406383ff080a0b7c07483f900ba0a6c0008015061212dc0879355181a09b472384cf1ca9043e311861d0c2e188408787e507490c2601d80ff0602031c1ff840505be03a41fc805d05360004311818f0c3a185c310854106124d541e884eb074b0e9473443d1a6aa188c30e86170c421f9425583a5845228e2184c1ff18410c061ff840505be017401d800101fe37346e28dcb045202ec156810f8c46185c00a854113c601346128c210ad2308a074c05d007603fc20283ff01d20b7c0878dcd1b8a372c1148553055a3092087c3ff080a03a416f862307f2017414d803b000203fc30b8309002a15041808513021e09b4646804d0409043e0638e3b021e37a436e855300aa0ab49a1430989720054180ce471be2399c1368553055a31ba074c3f9080a017414d803b000203fc00186230c2e03a409c8153002a150418084c309723a92180d355018e063c0c881ff0505084e51b89c100d227fa0ffc04d03df26dc4f5806913c1054e00183f9080a017414d80010d6a11643a092bb232104e620283ff176503a66e68dcb045204e48c880e91bb213c426088e281d308a436e80370322130c074859e827304e400a8dd282731b7401b819109721d0c6ee87411bb24ec4074c8db11ae4d8410b405f84da391a02ec013000100ee735800101fe00ec1148013001100ee00080131bae000407f840507f20a6c004826d031e004470a800b832a2cb2000c0ff080a0ffc0c8803b001600046db8eb1168e0174761805f05c239ac05282af01d237d42ae8a1080bf03fc01d82130016017c372805d080a0ffc11189b905c9017600180ff042600ec005854d00bd0006184805d01fe084c01d800b00be000c1d28569000204e42898dd502a607ca09ccea1005615442a98ea91be21c1c36f873d05ba0c04733400180ba0c241d2856901fe00ec5a385070426002c02f80030c4610141fc861d0c2e1884010829b0e8207cc1e88a391d6e08fc136813910c221944009243264207fc02181ef000201ac082801f1c250f46311861d0c2e18840c8802b0aa2154c72c8dfb047e09b40528043054e4e3a0f9c1f31ba90e9607f803b06122d1c00180ff042600ec005805f0d6a15e4526430980ba141c07f82130076002c02f8003080a0fe46d18db50a2636cc010829b1b561d041368dbd0aa2328a02ec00301fe084c01d800b00be01746d183091b5600846d9854d1b6a12e406381911b7a154436a838901fa369445c88b7014a485c47682a70d0a4a52184c0ff00ba368c0058db5042600ec02f8003080a0fe430e862103f609b414d8309047a4d746d8936d1ca636a42f28dc10b9e153465085511b790c2602e83f9080a07ec14d8da301fe09b40058db5061236f42a88c1686130fe420281fb053603fc00182130076002c02f86b507a10c0e6e187ab1b7d017601d800b11ca) (q (ReplayFast.packedGroup 6 0x37e402a80a9004a058c0ca803f00da200c3fb419d802a36ec202810307f2008415181111bb6015c763818f241637e405484df04250446081800300ae3b1c0038ec10322038c6dd84df0505040e02b8ec70322006c753800f1b76135c14140af880a0fe40c7808700e3006414e4057800e3b0402b8dbb10863ad40c884c90505015e3118617001e000c07180150a8e162a003c0071bb6006c0038ddb001e3a9c02b8eb50972159c0c8806f89ee0a0a02bc06f1cae3a9c35984750ace02bc6fc81f7000e376c6cf818900e2029c0078dbb09a20094088804301821fd43fb9217248620d45768e4f0406005c2878509082638642ce832f0212042c081927300ae03ac175833704f606c442981f10cde2212088c06f0222395a038c5671d4e02bc6fc806f1cae001c6ed807104c2003c6dd80b509a200940608111845a091c1218e6f1d8e04ac74c40c18d664adc81c40af800e376c0578e8701a6482a057c06f1cae001c6ed8567080a0fe4175829d00e203446dd823f014e006c00b8ea71c3213443598163012b01249be87f480e3188c0c78617010e006c29f406f800e00646ed400780b6001c6fc819d00de07cc737406f80de36ec014820d012a08dc1808e99015e007470c86bb00de36ec06080211d4e144c0ca816300821fd490b8801057201c476982612681025605785670c46185c02d8545031e00847538513166a007404a40af80de36ec06080071b3e062472b80af1d8e137412386a703f239bc0148fa100860b0c08841f9800e37e402d81f3800603be1679374815f001c6fc805b015e39bc9ab8000815f395c0578ea7033a01bc6dd822d01dd067603784db1b7503be0378dbb005203040c880430fe6235c94982830322138c75a86dd203e2024254836d1c62170c0a640af80de36ec06080071bf213442da8c471d0e22749ab87fd1cde025e014822d008501be0038df900b6064486f8002800f159c311861700b6151402a80af000e36ec0778e6f012e155c2a98ed11d6a1ba400a84b11d4e13ac2898ec725de225c401806f04c2063c009830903fd025e0038dbb0ace188c30b805b0a8a063c00a8ea70a26025a077c0071b76159c311861700b615140c7801500063a9c64985131da2155c04bcb83002202560ca8e18800f016c00080ef004a02bc02a85670c46185c02d8545000e3a6404a8ed10aae025c400819d00423a9c23a851309a225cc0368101003a38620cec05b080a0fe40c782a31cae090c6268b3700d2305a04acc9301dd001e07780af00aa067404a8e57000e0b440fc881f08ee3ad2003c0ef004a02bc02a8ed103e63b1c0958eb508ee001a095d36d0dca18743108306812b015405780ef033a1874310835d03f23b4418280078aae00940448eb5098a0ac442885c1054e228c3fd9315000e02540958e31069f0e2c10f412b8c3a188409485cf025617944c1927283f30094044861d0c42064426d86eb05a2208440f87fb1c62179475a80070aa6234c2e788a917ea260c3fe87e3025601020cec0250112228404b8ed109b61bac1688821103e1fec7188eb511a6001a04bc8a1101a00942ab8097054e207c75a84c50b8103be01280af00aa39bc0fc834f1c620674180822d1cae007435d8e1906d603bc1ae9273101a4a7c04b85571da10d7623a80211d4d067626d8fb5257a015405780251cde0e64768834f1c623ed43fa87f3242e4a4c8598eb506ba4c440ce8ec686bb0dcc00687bb1db50676374835d0df63a9c34f819c869f39bc1c484db1f6a1fdc45d85b3069e02bc01c808900b6159c30e86170322024407386790ce227721a7c055015e00941cc8ed1074a025c2a98eb524d61ba4258800d096e1b6c1a78fb4874b0094409931510961fdc10b8fb50dba1b6c25b8eb505a63b5a1ccc2bb0dae155c87043899cde00e4057808900b6159c20283ff060208b472b86bb07120dac94f82e901ce28421b5c2bb06d50e262ab836ba53e3b42199c18f03220ccc5b68b2303a229ba199c33317c2071c56f433383ba072c5454309845e395a180ce6f04763b1a166c0c500b902b664791ad1d4501760c78191015a063c0c8805c856718ec20e87a6855f155c2a98eb6840b37dc2678df082a706440a941f389ba1a9c1238fa0827718743108304821f394c2ef40ff9cb2091c76440fd938a280c0348a40818f031c07e80a9015e36da07ecda3016a375a063cda51b8a03046fa40bb87fe18743e440ad815a26d40ec89c6815b07940e589dc80bf1eec93a40058dd223e2000c001002a001202ed303146100b6141800b805a134c005402d9d42131c752400b89763aca002c005000203fc20283f9031e06440098011053600b402e805f0016372c70380c3032a26dc02680ac801700041fc840500260a6c016805d002203fc005826d1b8d002e01683f9080a0004009829b0022001407f818f0322002c6e980bb009e02b205dcdd30c2e18842dc81670b462a82056c4d3050501760c7819117462cb40e381c9152e012c4f0400b84da002a016c0010022004c002805d01fe09046e58e07005a000407f819101860654141804d01f900b626981f2800b01746ec8005000203fc06393511bee02ec009810f015a4d5472a86eb047a00b474b88211c5d03f60c789c8817701746ec8001017603f2087c0111c2d03f602e8dd9000203fc20283f9031e) (ReplayFast.packedGroup 6 0x22407c80bf052a3744055805d05d23a6c15d89bb032a0044706405d8d6a187430b829909e61ef433c888f00b902fe20283ff017e0c5a07cc0891cca188c202818f07fe185c07180dd1d2a374408780f905d23a6c15d855718de2d4c00a80690a8232fa087c0e31d2a0c3418887bd1d36155c025833281f3037407186b505321d042789190817f153417440579caa08ac736402d805a091411c8e3a805b39141178e64800f18743108191000e05ec02b8e53002a177c381804f096600b2030c18f0322410402e4057800e05ec30e862100ae018435a84eb017e1f7a030c0570026001c0be840507fe185c310819101f200542dc8061033a043c274800f24160a0c2eb84d305d23b247368e171bb237dc15d85a30156284a087c191021e013c141419d832201440718283021f13342698ebe80c30184733410381a2035c0004057800e015c02786fe80af001c027819105060054005405387fe18743e54007800e00fe0078000800f001c0c8801300a6388c0a2838f1cba00fc3c58e5480a7001c30e8621007e015c0ce810f071e176c003803f00ae0674087838b071e003c0098191036a06dc029828301c6005408184cd00c106de1178dd90c46063c30e8617032213a427285410cf2040c03085130ce22e245f881c715ed06d6736878b1ce9043e30e86211c5e08bc0878e26833b18743108191028a38bc1178e271ca622d42f24057801e06440a38e2f1b9208bc7138c931ca600547198e371c561b4c9158e2d00ae12f410f82a7059e05446f34057802a38ac6498e33032238b425e828300ae0a941118de7054e054602a80ab0aba219a02bce2d1c66063c0c8821d0022013404e8e051bce0654055855d138900fe1ff840303221ad4399803f028e1bec02b86e5074d015e1f084691c7100fe37f861d0c4213ac2ed4007800e1a4c34b800f0002063c30e86170322015c0718053007e19ec0ad846922da06d202bc0150322015c30e86170cf200fa02bc2830dfa12c40054007800e003c00080110026005430e861700ae0544071831d08d219ea0a8c62307f2187430b84030a8219f4234872d07c61eac1b44057801e000400880150c46185c0c8803f00a60a0c07180d70a82056c0a8819d00ae38520a8c6b50e55015e0a8818f0322375c02b8df4833b064410281af152215c4544403f809a06da003c00f0002187430b819d000e00fc234867b036f056c0d9403f80a6003c0088013002a188c1fc818f080606448b6805d244a00fa0dac52f1329001e0ce8011001e001c00086170c3a11a433d81b302a2387a0d9c191031e1a049684007801e000418d80110026005409483ff08060f8410e83a70dda1b84003419d801e00040088013002a188c30b80e3009a0c442a0819d0dfe0f840d986ed1ca6001a0d9c12907fe100c0c883a70de200b20cec01100260fe4201803f833a1af49614007800e00fa0cec3f908061c9c961876107c504461fc86170e5a1cac35e87b4820739ac1178ebe81f34d547428aad1cc101b6373873c80af06543ff40078c42185c2dc861d0252177402b8061000e3acc1178e4a80c3391c1178ea480af385c1178e06807f188430b85b90c3a04a42ee8e691cce3824003c5cb0b4605545814003807e001c76080031b7613a475a84f31d8e1b3c25b819100ae224c94984730f1638c476b87971d320e3c0bd814480af00fc0018dbb00ae3a9c0818e570d6612dc50c80111c31000e02b8ea7007e12dc03087f5242e1fcc94980031d6a00e427d85e31fda3b4c3438ed680c3018405380031d6a00ac01f84b726f501860018eb5005600e402b81031cae00fc25b84fb00c238c40af806d008a0104116823f1cde3a1c9ab80b11bf101b601f80390006015c27d8eb51d4e040c72b86b3096e0fe430b87f50fe6485c94985e31c9e3fb42398ed30b323b5c36a86b70e8a3b443b487bb0f6d018601f80390006015c27d8eb51d4e040c72b86b3096e367c0c4806100da152c6e78e6f117e3b5a036c0b100d901860818e57045a090c737936d1d31011e02393a28007040c72b803f096e001c76084e71d8e091c0ce88cb033a044470c81031cae001c760803f09ce3b1c12380571d4e1acc0fb8475096e367c0c4818f03221fd490b92431c9e4a5410188d10f1618c42cd84131dae005c6ed800304ce019c286806900c249cc19181b11bf207c44da81b501f206cc30741b5836a06dc1c941f1807e001c760818f0322161c9358e31035e17ec59341b181b6482a0cec1111c32001c76080251bf2482c00b80db000504460818e57000e3b0401f84e71d8e091c02b8ea70d6612dc0b58a1906de227401287fd1bf24d1c024410380ae3a9c01f84b7000e3b0400c8013003a000c6dd8e1902063ad42738ec702d6227c088889d0ffa203c0208e6f004a207c1678df88223004c6dd80191bb6029c054806c8207004c6dd802b003a386400c8ddb007e12dc0b58103017a0102081c03f0026126c02b84fb0d7636ec3f992931fda1ccc76b405780ae008472b405780ae007c70c4057800e3b0401f84ef1b7613b476382470d4e138475a802b0d9e12dc6cf818927461fcc3c887970f164a4c7698e991dae23ac23985c3104a4edc737403f80ae3b1c01f8ea709a6238a036d20b1bf100fe0818ddb0042395c08880571d8e005400f8dbb1c32091c0ce85072416))) (q (ReplayFast.packedGroup 6 0x3c43fa80c9008503c60c8802b005200947348df305ba0272077c019002e006c02d8007031e064404380a701de1fd40218049005600a4013814f1d42384c7258e691c5a1a940cc90eb1d2503be0038003248603bc7088e470d4e080c39583390d7a3aaa077d217000603a470982b91d721af439540e98d4a11d4003818900561b3c02192ad0fe64c8494988df095203a43ce879f1b3607dc3ec40c7800e000c740802b018e010c3fa9217248603bc078801b002e16ec73f8e0b1c9e0ae42cc8e8b21860442078c5070a6a14ec7418fd51cfd03be003800304c20a5c4688e40818f00ac05386cf1b3a016c0038189031e006c00c85bb1cfe3904063808704c2234441c88412526491496384a9252a140432c856d1015031e00d8e7f0d9e001c00185351d0603c49d840a9800202a405380c71d023a2401586cf1b3a016c00380030312063c00d80190b7639fc72083411d0614d4043826111a220e44209293248a4b1c254855b0ab2202a063c0a70c46187430b86210166033406380ef241637ea077c6cf000e000c0c780ef017e021c00d801904c2391c353813681df1b3c015805b000e06240c8939911ba236c90b9293258e12a42ad85591016027c6cc40c7800e000c0c78eb71d6214d400d808700323a841308e4b2732491c46840a98002001c0c880a9018e3adc077939911be4c840218049004e053c716814507163a4c0b480171c2503be00d8ea0818f001c01586cf255a010c3fa87f32642485c94988df0952031c07740e98cb21b3c35282ab01d24a52077cda10cb21b3c02d80070312006c00c8ea91cb21a9457682ab01d314044ec40c7800e4e6400d8019169102fe29a853b1d4502d606a920a8153001c05480290da202d47408e8911f637b40148844816b02a4014800100b6001c0c480b51b4200640218e590f5e0cc205ac029000e1c4c71040a98002001c7348ab1003238ea02fc05f0c3a0ffc20186210ea21eac3e3406b8d4a4a5202ec4c909be3aca02bc55d255901567368e712732399a005c4d51d49001e001800b00aa001c02b805d1d0a091c720405d849a08fc72a400780aa001c0008daf1b7200641208daa80ab015402bc01900010156003870326ba3984720822d1b5d002e001800b0d6a1ccc30e83ff036d002e001800700160154360828f003a00649a0802104160cac02b805d1b721e446df405d80ba385c6ec8ecb1d4a05ac2d186af10360b6a02ec23b09be37347048e731cce178c0b580ee80af000c074800a80ab002c003806b00aa36e4729878b1b810156005800700d6015c0a8805502be009c30e86211ca63b342ef805d01521fcc02084b7099212cc75940a9a5263fb49158eb280bb001c0358055031e029c05f819d015202d46ec8ebf052a14d404340578c3a18840c888bf07164e742ed814c80ab091c003806b0016015400f8e0702d6137c00d8c931b9603fc02b813b1c95015e3448805001237a406d80be80ab137c035861d0c420c14500400b800e015402b800b01f1015e6d880571b710156003805d03f61b04147801d00320084105832b00aa0b1c06393331b62369c6d18db902da227c077c5a31035031e063802501fa3a5c6ec8ea51c2e13540ba80a900821ff444e93eb0a0e03bc39640fd804a137c1278e0d1ba23a440b5889f015223ca077c3f908060d943d58ecf049e3a7a02ac05d192603bc02a405d80ba36e46d682391b6101560f880fd00aa3a541278ebe81fb3a6c1278ec880ab031c2ab8054818f37dc1278dee80ab031c31186170a82063c01280fd1d2e37647528e1700aa144c23a84d102d225cc5c1804102021fd207ec0c70c46185c2a0818f049e374407380fc83e3031c6db93331b4a368c6de85130aae36e46478c54836f15343e541b58e661f2a0d9c0a501cd03a6649861d07fe1ac2035c0e900d636e20cecdf7048e37a20a9c6eb05a223e20a8ce2f048e388a087c6eb11f1040e37a8282817348dc6d6405d80ba02e207cce97048e3912005c24f001503a60748e6d045a3952074c23b048e38ea05cce9704763992035cdad045e36aa02ec24f046e39b202bc245049e36aa005cdb904863952003c19100d60a0c00380e9002a48dc005402d8282060a003c06b00ba004c003802d0dfe015a035c05d0026001c035802d00ae13cc02686170c3a19e405c406b80ba187430b806b09d219e402680b9809e05cc0d9406b807e004c02e8c93009a01ac05f8703017102fe0c882cf013902e605f82451bee3acc05c8ec8817f188c30e86170c4228e46f48e59017305cc2ae804f135101ae0c78191009e49f202ec03f000e064402e8015017202fc141806b01f213d40c880b9017e0a0c03580f91d26324c74d8e970d96038c18d831d054e0b3c14a8def02a2374207cc61d0c2e13a433c8e95001e01341668dd0817f3a5c00a84d31d2101ae00a8e910c3a185c035922b09d219e474a8011009e19c47069335208d01ae02684b70026391400a8e9119263a6c0c78e9300d60b3c4478def0aba1704450921715da141c0438dd1015603f2035cc931d36064404e83171bde098414a80110b82374470688a100aa02ac0ca880100d502e6649861d0c2e1ad437293570dfa37bc25b84f309d63a541578679017219c40a98a4a80bb001c0c8805d1bde040c04f405d800e00fc009802d1d2e3994202818f07fe) (q (ReplayFast.packedGroup 6 0xfac1bd40318e0a1cd2017c3e907ce231a012c029109d002e35e868c800f00946da800b1b72131c0034025804a1ba41ff861d0401009600384b7001636e426384b11b69001e0058db9004a36f43658007007e36fc35186f711ba490c0178db3004200c46d5402f801636e400386cb0d461bdc01788dc807f370c6de800b1b721b2c00187ab0ea6002c6dc80070f2e1e2c6d88dc10e964bcc19583571b561a9c51682028063007c10183391b4d00be90b85e2804b002c6dc80030e0e2d0c6e08025005e00c44788005000e000c35e87ab0e521c9c130828f0a0e14c46d580431b6500c6012800b1b722d0c6e080030f0e08846df402f801636e463d84b70bad00965a1861d07fe1f1a005c00b00a61b84035400b8a9a000a002c003080a0ffc005803f00be36940028db7004a00bc6da86e300620b7c02a855711f236f202ac00b007e0ffc02f840500620b7c6d78da51b5a0ab40038c248063002c01f80051b6e0094000802f1b6a006c6d984cd000e006400b8dab1b4e29ac0958db0805f00fc0058005000200bc00d8db2805f36dc260849b00a9009601f800b000a36dc02f8da50002001c6dc84d9004a36d42a980310d9e006c96393bd1b650096005803f000a017c6d280071b6e36e426c8daf0002006c6d984ff120a02e2002c05f001600fc0008007000610140c783ff0a6a001417280251b7200bc6da801b0bae005c00c8db3193e015c6d38dab010e168c13088bc805f002c01f80251b7200040c8849b098e006c6fe40258006017c20283ff000a0b94383800b007e000429a80070d6a006400d88430e821c9c6d58db31b6a098425d88bd0b420c0a002c00524ba002c01f8001000e36e40128dbd0d96006c00b8db31b4e134c6aa4025800a043c0014005801600fc02f8da51b5e001c0018dad055a00bc0028db507e2212c45380251b72131c47d93591b7a4ebc6e04025801600fc001805f1b4a36b401780051b6a0004003801b1b6612ec47d87bd1b7900166d680011b5e006c0028db31b7a01bc0128db880df1a9426988e080bf064404f800b007e00040c880d51b6e006c6d984cd050613dc04a84fe80871acc02140578016000435280030a6a12dc0038017003201d46d38dab0e5a0c0c15c8339149101560c8847d00dd010e94a92112071002e000801b008639fc26a800b00061c0c02180571d02000400d8e7f0032390435980171c16002c0038003004a3984741802900be3a245118ded2416029c02a405f8dc602d400040578002010c001800b0d6a001c0158703015a3984744813911f637b2021c00b080a0ffc02186e500ae353c0008039003602a402f920b0322035403740cd8aa2378a063c18f032202fe0f281d914bd02ce0e68a6880bf000400d88e880af002c02186e50002000c35a870700be4b02021c04301520004001800b0d6a001c05680010036399c73484bf1ce204e436a8deb0166015a021c0a90002006c00580070006083401488e9017e04e49bb80430fe6235c71082170dba3ada021c001002e010c022816301e102fe00086b5015b1c1c36f869d00bf02b438383f90c2e017a05ac6b507f2185c383869d00be02b639380830e5102a600580958dc601ae9678002809322743fe8048804b1b8c35a88368017009426f80250002006c0054025804a00040358001012a00947368e85000e00a400d8ea5015a010c3fa92170d66005c50c8e16812b00940008e8500363a940038191002e006470b8e550d6602b40cc80a91d2e009c71790eb029e0252056c0a70166482c6fb40a9804a000400d8ea50032395435980171c2e001c001804301821fd4130921724864a5472782b90406141c2cc8ecb0656422a035c0191ca9015644a8042804b02a403580010006031c02a80b5000602fc003873f0036005c00c8df11cfe384472380250166010c0b587f51fd2490c0778eaa80ab0004063800700aa006c00b80191cfe033405380b3241637c202ac0010152031c003801b1cce02b40148e7f1be202cc0218e7f26ee0152063c0c7015201ac000800301d202d60028e6b005203ca002c40507fe001405a82de81e71b440038003080a0ffc002884505bd03a606386a508fa02a4000800701d23984014801706de382a074c0ad26ee03a401280550166010a02ac7f32642235c46f884f00a903a66f580e900522382056c0390112482c07480a701aa1b2c73580290159031e0548001002e031c05380f9016603cc9058de481f3029c90580b11bd903ce079800701661c6c07440f38032005c39f80f101e63a0c0598df481e7029c0038003031e14d40438261094220fc6f440f19c1602cc6f240c78002006400b86a50152001c00180c701e2381c70a93990a6a386c383873f1bca00943c580c11c3a09843dd811081e3001c1af80f281df234435e8261256903a6311861d0c2e18846fd80b51d85031e0c888dd11be485c92193211c9e010c0248027029e031c70290eb044d031e06388e6819b06447238e110d4e3aa436586f711ba237c92193211e3a01242a78e91029e43ac71540c78212080a054c0010036159c01c819109fe0a0a035c001000602a438380c700061c1c003801b003203a4077850700ee03c490b806b1d4202fc72380cd156103a600c801b00b6001c311861d0c2e1884130807501e2485c92188d11472391c06480e881e3) (ReplayFast.packedGroup 6 0x19a40e0838f250e06446b592e506b921069b38421089211b433481c1071e4f1c04492870e6235ac23782eb108230dc59e8c2910c246f4431818b087a319461982550f361074190805890cb05ec0e048638892064497180f890c311243e3927f0dce10840c881c101e603e492a874d251e1eca42bc329080d2146332926c8d031a04364484f987a078459e46c99a8e07845ce4681814e4a8436484490d0246f405392870cd24f1c42781c1033611c40bd80f90d2a153c10585b318c5213e3ef83168d031a0422b92788d03351c34084490cd207049b388510e261f7c427847090a3112433481c126ce029c18b847108de213e1c78e50909b105431a8870854b083c1dc82a51fc1212e0d1875f01f64012406c64d02262032424c84903c20754593484996e607245f2484788220eac58f8845a3d24a62421d2fd04f1210655281db167920fe5aa81db157d20f65b281db15ad20e611d910c906f199c997483598c607f465648259892217400c8021003a187a40ec75919f5206e624885d0f6501ae03582cf2625204e1e08d00867f102c19f480f825222ba406c0810349202e20887a690133d042638f3c85530aa41ba480584ae104c40b480388460e1a3d4c4170f511be66cb86f91959014e21780528f6f10bc20345c18f6e1c742e048018eba363a3ffc43d18ad1fde3c0932e8e9f1d3c19447d98fee1f6467347f787820ec468347e586420cf23f1c75f0c660424802474382161d0a3f0d1b110fd1f7e94382d5278d1436227850c8fb30ed466e41c5889a07123ebc20d0f83022416f47bd880e1ebe16c857e8f474a1c9b3879fa38e01b2162c90723cd0b0616283ed05811e7635b86fb0d321daa3c3c63b021641623a8c6910ed51d2e35b876a8e87483c19f459d8c764012038c0710541155e2ab859d1851173621585cd08d91ce61ec813a843b1ce410e4741881a09ea39fc42b0eca1cd632387b88e274f1c228871308dd1cae24a8125245d1c6e1c782268c3f19142a3861f0b7d1c4e16a92868e0f10a4381470580260d82381c1150d4e43ea37ec6990df51be638c8d7684d309a43d146ef8d761adc1b346eb8d361a5c3c246e58b26122c91746df85f630f236dd2fd0f451b5e33287ca84e744d484d82731f651b4e97e827c8da31a5c39446cd802e00641b346c998c60bec65646c18f9e112418b846e8d63191492645cd8b9a03f2357c6011b111ab63ac868c8d4f00641b04685919e4bf434246a3920e24021b2c3610d8a0d92346c41b04f64bf43d441f9864a07e2345d0e3120d1a2620d89008d0b019c38c8278860b0c14203468384ae09d2337c44723a1071633381430389178e12291048ba33cac78b82451e5d173e36f8a0e8b9b0d649114217842e351a2d9c5b32146403c7a045b38b6608ec12390848b834d9c94386e724e916ee6c68601162116d67a4910d045a42b22d9cf19045e3ca22a2c427040e15122cfc44708d9167617a8cd48b3709241268233221d15e645f82268abb3df41208f268ab73cdc7a482351ef91566213811f00fe068a0dad29f0369155e17a8c628a6b14d479b4553841e34622a7c6fb253e1b843e243498692101a2a5d1191e6e090c84c4545801e0a6a2a0c57b25b61f12172c2e505be14ee37582248a6b3c9c1178f7c8a630af41f783748a5f19a422a923a8a1f10443d2450d8f021f2a284c11d06cd07c621381f106c1137639d92668713113c1ea8325027a01ac1d086ef071112ce377822689571d9413144a187fa0a8a241c01b0b7111ce22a8669055d1166309861f0a8d100e03f90fa87ff145c8ab43f184b6101a1f4c3b522750f9e2c9930887a30fbc15b8376874b081c08c836687331f549b34205919e221c102439383f60d821c4c22300d50df61f782bc86f7122c99a43738cd247621b7c76906c90dae094803e8533191414c435f86ce00842de42058c6e1c64102435d880e096c036434180b64aa219cc69111350cde203825b0e790cce27e853109f50cc64f78362808708ac0214323824634ea0f9c645091607cc2db4309823a098a109c77f04250c1e214810e860b140c12f4303803613fa180c01703510b1e21c82c6859b408c0d442c7886e32d2161c327080d0aee34a86910f090ae60f8836885630ac4663808d17890ac6045808f17ed0abe05091d0855b14d42c642ab896a13d2152c3ef057d0a66245853e852f0bf46564295a6ce01b49434267840e0a7a131c48b0b79089e33484550f95087639d869c842f0bfc63142138ef61a72074c64901d1081603382038ada425a100c25b0aed07fe04491d083f3113420341f78252060a091c429024507ce30f853e83e3100415141b78852471207cc0f301f106c60d88c4e833b104c1314199888e01ba0c4c44f237505d62c9928282db15ac998416b83da4ce20b4c42f1fe5057e26f880e806b00d440440c783d6031a030c66b00c1054635a87c0827710948d34139885a2a7a091c649024504de22391f4825710448f541118f1645fa087c18f1191040621181a681ff109487c40fd8c9e215a07cc669250e4d9c8ec86e70f0903ce223827e81e3435413a40ef8cc619ea074c121238902e62169024816b01e487d40ad80f6498a054c7d5250d025621481a680df0c44237406b827a11341ce405fa3a20a0a02bc4111201015632681a880a71c9493b403f86fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c9444b43886206aa59bc73d044d2cbe22a827e964f1f548c04b1d8c9a486a4b9c9730996135c8aa4b038eb22bb257bc3b9041e445a577d0a9212a08cc7924aed882241723f8c4170fe22c7a56bc051030d2b3632385b8873b0c941e9844307392ace30e867a815702ac0588ef695633bfc05e8f8a955b197c2ee4a9f8cca177254bc4471fe92a461ec88fa951711149534a6f88a209fa535c4c909be13548c14a5f8cca1892525c4bb098e3d72524c4d31ec9291622891d0948719d43124a41899a12ec7b14a398c76413c1594a37861e2452237c41f08dd0c0e0078302945b074c0e68a76870b2e2c5f981cb1a590dfe1c2837e900f1a444034a2382f605224e9c76513a5286621180e894271af43d592f49423072c0ee8a7a941f17d42ff8bfa941b1bd45d749c798c61bd46b347b58c821ed24d7d27902d626bc51881dd138d27769c98e4e92171a84762484989ae0112354c8631092277451881cb138d02ce059890b0d5207440e38b728d532f940ee8b2689031aa42d0851109011ed621287b493c318f44f04a03837e0a0a500ca5d0e32291a4ffc423034527f650489f505f228ca4fbc663088e0702244c6b309110cde21391ed066d27be4f784c909b646824f7cf7309823daa2a5c54b046e08ac7934835906a3402433c42310cd27ae65387191add279e57c8ab500d229da2a9c5531a0127964f28f211ea608ac79849e593ca090c11b909093cb42dc11691108bf32c1c58885f915e1278e12482432149122694d848893c316dc30c867a8f6710943d947b58fa61ed2446c63d239d1c2644687090e4d276621287d308dd274e19283d51f19272e1d5845a938b07f400449c18c5e2722255c11d095526fe32492828363175c0d84557887e155a4dcc63d01dd06662108198936b106c8e549a58c624302078c41301e126661208229223d265e10388d093073cfc116910292f722fc2ed49739e9612f47a6496ba2b212fc8b14953822a061a48dc229047e3cb2482c64f0f7123ee20f92cc9137180c30289a483f306440fc42318462226a479c3310d321da21b1c6b70d760d8a478c8f115c217cc69c48f18bfa179c57148418c5e18ac3148b848573008415c47618be217ec5fd459b88561d843dc453d8a7a26640e989ca8a7b07a40eb8a7a8497210429e80c5019e3bba118c59b046208d41258f2a8463166c79782311ea123b60328b1691d7180c69048e99772301438c8bee86af0d541ab48e78c5a18bc3158b8c91cb239451481e316d123960f681e51381238e47189e703c62cc2471c1ed03ca26da470c22708aa0b4c0e048df8c5a18bc3148b9687ff0ffc8b348dd85e616ca05fc4271e0502ce05f80b3017e2a140ef8b1c817f07ac05f40b383a602ca46ac6bf09310fee1fd83f306d1234e008836891a3046401148c98c0a2322465c06700c62c82464c5f10bf62c0a45ec3252791174645e88cb119208bc12385d0919722f412782390ba1232678d823b210d22f645e88c90456090c2e848c9a21e08b47a848bda16a423c11b8f1e82d719ac0b59279137e077c4d142b9884e006c00f82b89137226c87f9105049e3ca244dc89b1e8208e479c489b847608dc899487f8be217ec69c4863a0824b540f281d913691f6643187d886af00841ab85bc8fb321fc3ec889b182121fe6348c1f05f62832431c86310fd22e634c86910ed122de17b82ff1749015603d80548d1b1d6438c868c912b181444a48a78c0617ec68f48a1887a3f8244dc2ed05e2279a44bc62d0c5618a46b8436f8cd64b4c1b781d303d6274a44ac5fb15c10dbe4cb81d913450d961b2836e90ff396c4fb82f913c5218e17e82f705fe30323ecc2f505da27f22cec6490271155e32d8133037101be224842100dd0afe1768257057d154e63183c316210d761eb847085972eec0e38ab2842f1d6c2ce415f842e057c3ec42c183aa2f4a0afc2170892057c8de92dc82bf11241ae842302be11ba158c019003a068a0afc86307520b042248217180e360c046815f0cca49fc3e387310ee60b2c18582b08597112410b82c1180e360c046886307520d74211815f0cca1f1c93f80a7031e0c5c16592e68583094443183d7162217dc6c942b18aae33541588c63180e154c68c8d0108820b0419083831fc1057e0af8d1890e3193c93a415f980e34049068d92804b009495e815e8d8b1b143b5481d8ed61a449204801903a2004681481d8eb620720bac64902e9219e32481a890c70d742118d868fb3351c0ea8c068d0320fc203421786ba4d9c943866908aa1b9c3408803278e085c43191d904fe1e143a6886708521f641ed913a8aa733542a98c6290cf063c20388610f5d218e340835d1006351c0f38b1090c301fc7ee484f871e0f7241fc39525c91a0605393c7074b1f7c050435d8d020d7493c884926ce4a1c3348455278e1b9c8ec827f0afa20fc42782170f0a1a542a783a510ca0f6c10385b2874b0d7442484550d0249e441f82170cd247649b392870dce09fc3c28745074a1f6489d48418a7a3bcc0618f3e907f0d74424927908aa19a49b392870fbe1e7a41ec83d018a032c778483d9f8202f47a7435d814e4a843408421089211b46b5846f05d60ea49b392870cd24f1c0e087730e620224094838f108220f48de835c907b20f441f820f05820e0c01f435d8d024d9c210844908da) (ReplayFast.packedGroup 6 0x157c0e881cf1a42347c48e48c78b0e24a233bc63f0ced157e4c98d4d0abe1984612455f8abe161c463867f031a19843e886790eda258c3218d39083a3482463c58712c219fa2afc9230abe26144be856d1251157e0c6847b08f21fac4af8975126a231c2af8981183e22ca3f5c79b031a11d423d84790c6e2214455851b00b6259c4f487ea9a9b248c4c98411031a198469c89890eda161c0ea89289a731e6c23d84790c661a8e44286a2984b18fc9194a2580a206024a1c7810bc1248e32e898491071e6c23d84791106244428788910ea6262c612895a918f04043f5c7eb0c7618dc4a047eb8f36063423d8479118e1fac2af89230392250a2afc47708f243cc2af49618cba1f444b049818f36063423d847708f225dc4c089250c6e19740468a25118d34863e8893e9a3f190c2c3867899931f4433d4bf9883e4b124eec9dd011e022c5fc49dd999202345e346b38d6613544ee42bd887a083c17a82bc910311e423d88809a3b0ed41dd83b1158931ee22484250c9631ea688c633075a416a515cfef24a2201c85e49d781360b8a4e1ca2b1386072c4eb4d07834606941f986110381340e11f8f3699f708cc7934cf38b0603b2676c6432619337e06b93c699bb4ae4666cccd224608b47ba4ccd848e08bc7984cc7841e438a660c42900a9152e2a59119217e08b47ab4cbf8456449a65ad177223208bc85f4b8d8836233c38c8fa48a6b2e3429a9099047643c245ec42711793296486891310da1fbc8574ca3878a42ea64fc3c115d9327630b840694c3008400e85bc92f7046c0a247c3916a25ea3dcc64b0f711eae2bd92db0f850e461cb8391080d002e3d5800a89a313842584097812e4af4268460f8c6e140430745298a5249c2296c18f0cca164c2968174920b10c448243a389aa0e8a508ca61193a2c545088ba8993b071c0e88b308fef19943fb4a9d8c722a72525c4c91495120626684808fef05043fb44d1805213425d2c4431749326e31e8ed493a710ac4e94c978d6e4bd25b3c81516cd080638f8200992b13a42eb49b58f3626d2152c43d0549323e46a82b887a310f41e848e18cd223822e0c42f0b8132363328c230f8d320e3328425089231ee3e7860b13c51aae3e686aa974710b45d14c798b0e49a2189c6b3062531be1148241224d0cfe1d58321067d2ace30b8ab298d719843b647e386421f8a5a1c64f168531a612b929c98ab161c3b64aef95de3154884822d1e89315e85b913504da3f125c2cb851e7208b487f4c55847e08a479a4c4f82ce05c40b98f0a8e83059c0b8815b1e090fb6487891310b21fbc3a083ed08b52ac621b87f0815702ac5584c4d89623fc233bc5810ced311e2c0867e988b10e409540938eca024a621c78f0f1245e2500ca01141115be4d8856f160129065358a41185b292c7ac4c2782660ec43ba843f23bd309608e888c983f1e6c3198880902b205468c8c1f185a34246128ad924c634540ec8bdb08aa09fc6134c3788762f6a612c8151849307e40a8d19185a34240f68073144d06f6228809b0379205661b8d170cc2205451385f715b2203460f8d0e986f310c5ed845504fe30dc56c4c43902a289c61681d51a1130de6168d09102a079c5134c1d85de4a6240ac81515b2190c97585870c0e343240ac9d51906190c60e8d15034e498c08b80ad0862016c6878d1d1a2218dc46787190a02243c456851f0a42159c23e8814983b497c66f8c1d256530be35b9218985b30b40808d15239230ba616cad9184a1f446168bdb186e2b640e781d3144e43bc68c4c37820234542fd85eb1a32306468b460b8c161f1a616d1c9185a3462617c5fb1a3130b62118c2d01d23452616cc2d0bfa2b62616c423034e34540798c278bce345a0dbc4290c8620ec00b81b6984b181468c4c238efa377a610c6610fa211243e34c1f8c8619ec6888c1f190608143e68d1c983f497c66f92311a2a30763e687d10cc234746848b1f121e22b460e8bdb08aa09fc2f58d16983b072c0ea8b67144e190c4ea8c830c6619e42b385850b0e34446878d0d0a021c6423f85189833197c95846ab8cc219043e3860b0f9113461198e208987130c2ba92af26590c4e26880290625012635584d100924a5260bd1d107e606a2305c6e70c151cde32f87368cfb18fc2c2867c96d322f43c242db89621a5c2824047808e0b6a514d1e115b628a40ed8b6884a7094c1d0821e962f341463f871919e90b2e58b82cb16992f766b08bdd19e5304e22486d6953b107403490da9537304c54e83c11535304e1e383cd1859298653d8a9d03962982608c2f91939303e6b185eb1ab930360c3838103012c5e6068b1703be29f2606c1cd03a6298a5fdc09b26252fde2288d5697cb199c5224bc58cc21f0a5dcc6650bb52ece33489e2974b0f4c8d74ba380f20a6a4f1c7cf24fd09264f190a5216e092479049e393c63d4c11f913493c7278c11e8f42971b14d41168247224d2e0e9f184068bc735442f1823d048208a488745e3970608ac2f1498387b24b2a3e2c4490f89030611680c09237002448d8982970b421c84d82331e352e0e87f822f22652dee87882352131291604d8a4495170c2c5454b77884611aa5b9c09b278d215e12f885696a7113c33481c126ce0e3c2384b4987a611b24b9c1fd05f2426a4b5c97312d63d423dec3290f792d1e3e78470968b)) (q (ReplayFast.packedGroup 6 0x157c48f494980b603c22afca570abe350c0ea8c028abf350c0f0855f101a2e6a2afcd751f563604102855f086e2d8c05c8c808abf2e6c92f80b918fa157c64c493d927a364a4a3c75b0eb233e249ec93d14ae078c48f89471736295c48f880d1b0232ac1028d74927b252449e891f14ae07845cc8d7f10c2203465482051ae5252652b81ed127b24f448f48c188722302430c42d10c1251e4978b9a927b295c6a081e316e234c449e8c85040a2034695494581024852499c933065124f6918887e927717ec6c5493986162a4248ec90d064246c2047c91d1786023c5fa428b85020a2c2034937926e019c0328b4a926f32640318b86926b24bc48f49338d321a6c59b492f822601fc4ff491f923e2c32347c2ff18c100be017868e924f123c2de491f923e079c52b491f961a247c493492d8c7e198c664492794ae076c5cd49218c661d7c3d4491f910a47246a145b789da16da48ec08b011a331248bc01b003e439a460c437196522ce19088a0910f0b0c5b445738ae635d2442c2151b2520ce07d90d68ef711540c8842517661f3c07c87af25c64d9a035c32500d51aae3ad8c9e8cdb221c0b64657885e1aaa2d2cc4914c1158e2ca874a8a6321cc42d843705e6083c29845218c8a01dc24a935a805f00bc2b181cd12a200bc2b181df12762cbc4c585f10ac5146e212919888f7113c3bd87ca88ef1f540af402f88ee00bc4c841ab885a01e40d5402f805e251223cc4030df500be01785fb131111d6040920888071adc35a890484c7069c1f9827e805f00bc1318403216217c44c6440384c6100c0bac48f02e9100e131860302ea045c4b8801b16850dee32481211065098e302893d0242488a017c47508f218b401782630c92048c302892f0806180c2f88891211a47144998939121e016c216837b115a24b4290893488070484131c605126d00be316879b08f611e4336802f04c6241c442818d0a362034201451b8a3607b4017814f0b32248405689168a3700bc32b8101101a257a131c02f0c5a146c08081a7022e10243d2875307ce16944af896504c617bc4ae45a58a36045c31681a708121e943a983e70b3200bc0f68921015a098c48f451b805e195a201c94d12ee2cbc2f38978805f19c4336862d0f3611d423d8479005e2214455851b00b6249a017c02f0ce2247400d88b2805f19b433888c10c5a24743cd847508f611e4493805b0a3622ac4568885005e1e943a9922108ea251c08a8e0f0b4a100c4aa49478c5a17ec4488958924f17ec9318988918318b43cd847508f611e4483890f110a22b40c6851b00b6498c2fd8927129d22ce87d9263031a18b44608927128e252421690d31165249e22a827f124d23069318955085a3f72459c47508f61d7c58f88c10b51195e4938b2f1166195c2fd894e91672cbc0a7862d0f3611ec23c85fb12ee22cc4ac894f12c62242493c5f112cd247e49385ef123d24864bb892112d301cc9314917901a245a4b3c5fb130d258e0c6906492c301cc87d495b8226256a48ec719123924de2fd893692b704fc0398d0692af1f543e34845919e0bbc422494b87ae04ea4a0c0731261148638c8520927f19a463d493182424232495c01b003e2d0a494c0fb1639158e23b89908a5b083c01f44778ac614b44b38477105718f48e0447788ee25b441585f5130d24962fa82829247161493449198a061a72415c65f1056190c48c491d88ea11e431b904f119d20ae48e852d124620ac4a24923927e076c0e48931165e252a48ec91d0fa23f2c494491d8a5a259a3e9c6410fa619ea48cc67b0a5a25d2415c1db039224ec07989508a5b14b4415897c91c3175c47048b39442048c49b4679a0221f348f1452d916619e44a285ff0c0e17d44c4893b131614b493148c782422c7233cc63f0cc219e42c281e1125122ce23b896e910718fc94286789103046c24a85b890572204976856708ee25bc23a84792056264c31b86071276497c4ad8891121e22b428c851b0e32016c4158956910311dc4b785f508ee251445987cd1326231c49d8985110218e40c5898b11062cbc32e8950918f181c4b748b3a03a22064c4856388ee158a41bcc530bb9158e2ff896e8abf1d6c1e0863715d911de23b85870cc2157c3b689890bd618044c58b2f127511de2b18477118e16044be81e1128a261499d80b9132608144ab4833891e4cd23dfc1430f0220da2b1c5630abe417c4a2456388ee07842b14635864a0f540c4455f8abe25422b1c55f1232198c3b689250c0217ac48b8b2f124d11de23b88c725b211dc2af891d1296161c2b1905f127d158e23b891d0b0e158c80889688ac711dc48e85870abe252c331876d12c618d423a847b0ac624c402887590a7224343df85a901f606042f589228ac711dc48e85870abe252c331876d0c02258a23bc47725b2259a077c7d30c8203ba23bc83312ce261429187310b02159c2af847708f224ac4a6897f239204dc3cd89410112062c31d85631166220432c897901e6076c49a492b8a461cc42b3855f08ea11dc23c892b0c72019428d88ab1162158c044813712a124ae8e48944924704fc4b24833919a259a2afd02b0abd1fae419851a8abf25842c0897d12c2161c2c085671256157c49181d10fd525864b0867e925725842af81cf0cfe161c49549618abe071c4b049758fa2259a4b0c7d10cc2) (q (ReplayFast.packedGroup 6 0x2b64567841706420ec4448875b200a241c07d887d13fe095c03c8ab48aff11242868ae3162618ac3cd8441031a108c0c78acf082e22444838cb5156a095c43e831f0afe101a65ac59d196717ec5834833945a2a4a1ddc7c903be074c1dd8c830c9e2ca21ddc1d318161f240e98cb3196a20cc4ac812317b62ffc5d783bb0eb2083c65b872d177a1c641769111225a11a488342bf887a0afa65bcbdb08461124188807916ee27fc1ac8959175e0d541078947221244941209094906718ac5ed8bd507761f8c190875b17fe20cc8024cb58a1a2b8c0e98bd5196a1cb45de82570e3232dc1758b8d03fa2eba65bcbbd17aa108c5d782b103fa0bb48524cb583a616744a64cb383a632a60ef8b28941735ec99d8b8a857f083c15f4a05962626c48f88ab493f7077c0f489ba93f3282c4fd89f90fc6281264fc99b03ae29f2531c99b03c6298a647ccc7120d323653c81e313652e8e03c8ba3003a27fa640c64f1905225e99d8a19112d31f652e88cf141123b603388ec98ef18145604a8f883a2a3a5b4cb690a092b8e5298ae297f32ad44678b1296d31c4420346558f9e01ba298c3b30a61183e3cd860e862708b4189456b96d2087a1adc56b0ca90d261ad8348936b110c5fc408f8ae6023a438c30b11f502be05380ae898b0f044da43ed881a0fb2023c4d5008d033626280cc886310c44384c61887210ec5e34c1d856e205a60bc60515252c9e12d8504961301d4530829e95a30bbc55a4abb9f92145c8af484b87560c8442549a1881a30723e4cb9903b207ac5498b9903da07ac629932926761f244d040d5982e035449849a18ae626744d0899b134e26cc557c3b510891f265cc81eb18a64cec99480c70cd63004039896f07ba24c456887c9155e17ec57a4aaf955e21142fd8aba8f93199c22a8c01265210b43ea87c8955f17ec5574ad18e5e19ac5688b090eba2c9a629cb99184707ac0f28a76908b10444224c178c92199c0398c16980301cc2148bc3823e068a5ccc60515cd2e1e3028af896df1bbc37d4b43803a00645a14b4988862d223d5c66504a21eaa5b4c81f0ff60e2c2f04b63848e42b23d8c7b1001109361268233224d25c6126823f21e11f263e389710f91195632a8fac9333111c15747b193321ec25a5c6bd06d12cde2248c8c8f63440c117914285cf05ec0bc802280db01b4173471d8f621c7457f40af800a000438a80ae96171d746004ae38f022e924a1c14112852b362c98acc8bbb184c30885dc854323e41504ad38e4a007414f450d8cca1432399c6b90e652b0e22380f326520f7c23549e9802a00442dc42a185421cf2328c66703221f3c113865124dd17e630285f88e9f022c4f445df880e1d3c97285de953344348a5822f21592a4665a8a910472091484c4a91997e43c2547c41716bd2a0e24889ac8c37184430d85468fbb1a443ee46218c421d3a4f4c08d199526b654c829e8bf319ac2fc474f8e9e101a3d4d0dd0f51264e26f84d31eb526462fd8d3c8127191c049498d884e31da4c5c4990d86323a100c7bb04010bde17b82ff185526262fd8b948b37192c2cd42018402308a4c3c593106d2616317862916dd260624a80830a8525fe010829e906f04fc3338837261525f624784fa92f300544bbc01f03010a8612d82a092e31de44b8832907e2308a4b8c6910d2a1a4c194929092df25c468e896e92eb17ec65b49719a3a0f341e08ac2874f066c1d3496f95a60f1c66d496da5f633ac3ac8ce481ef184c07b49678bf628ba4b2c5fb13b5258e2fd860513550e9e19283a68e3f1c8c38f869c929f007c00884fa8bfb17ec5f145738ae617f44a781cd139122861dc88a092bf0eb4190895d841e0dd24a7c573129d25662bd92db182515ce0f185fd0ae6075c594494f8ae6277a28cc501250214622fec94f0bfa15cc4aac9df03a626c22fec5fd129e040499f494f8ae6253c33592dc929f17f408081d70ae625362fd8bfe8bfb15cc2fe894d03b2277a4a6ca330bfb07b42b981d717cd15ce0c893290ae610b404285fd08a2096499d807f0ab2068c00e82a3080e26b4194494785360a7c35a8a8e8bfb17f444ac0a1152d17f644a8b2f0ae610b42fe81eb01d224f62fd89aa8bfb10b44d180e90bfa28ba3f1c3af0fc522562b981ed165e10b407488948b8317ec69f40f981f217022b9c573165e05aa3a6cd03213115ce07985730b8327240ef89b08ae703cc07cc1e303d229da047c935123e35ac07c866b126a295c2af80530ae6163404740f9926a4d9c94386e7123e111c0c8855f084a17041b980f923ee49043a6928f0f6517062af89350cd6170432386ae926f157c48f84250c9e0b3249ac91f0f9e157a047ca57011e028c80445738ae6364a357c8c90d5e2c2a48fc91f2056157a48fcd930abe295c0f681e326762dc2347c68f1616079c6a0468f83da07a4571455f94ae157c496891f0abe0bac43c868e923f295c2af891f125b318417d8caa923f364c48f8a5703c62e6a48fc9350d1f157c52b868f1a85157e6ca855f129a253c52b479f861609642108a610535157e2af893d125a1e7a038ca8300e11e7e3cf894d032624f448f855f14ae1f4443d87df1ad626e44a3872f010e24dc7dd49518c7e47023cfc94d14ae1e7c4a7c1c918051e7e2af893d123e111c33185230f3e30824a6c93d0abe47245cd455f927a) (ReplayFast.packedGroup 6 0x301a557c019002603920accaaf02de05647894aaf9eaa055c837436387a60c941b186fb26e21b845d2406f83222dcc4f193c7265201ba3bdc77b278d299e2c181f28d5f17dc35747438e862abc5b98c068e871d0c6bb9251173a299c0ee8b10955f1d0c6bb884da4a22c22425c1fd175911ee19a847a8e4312542a14041896e01022cdc7210b351d0e22b8507065a4cec0ee8b9c8caf0f545fc432d865a35da04dc30d04b2026a196c32d1a8d14b620a884d0eba1d0a196c1370cae0cb42968b73180e402c584452d8a5a1e8c60343b38a620ecc1798889253114b62968d191b2e18dc4258b08908b0ef43f8452d86e62114603409b97f6114404d4383870614b23d1c7d50f45212e2ce842d016a01e46c6884b1a0121163ea8b0904a2364c2ce880b8bd63632196c6570df232b41968b73180e10ec6cb8637081a202c48987ef16010cb632b8cad026e33541968c0706e634645578d96865b32b466a86571b2e1be409b818d04ae0bbc21c86370f361034422880b171a072c483890f173a21f442c832d25522be46804bf9864a1c1a57cc05b21f51e8e33484550f45195e57c8fef173a195c5b98b878396301a32bccd51fde2e7409b8b87180e4f1c9a98373011204a468c83b5081e195c444929917470bcc6314b879fde2c225c1cc1d21fd294e22791af14a61f2a57cc13714ce2dcc6038af91613072c5ce4af98c9e47948588d011b1a0f043ae8af896030df46314af9995a2be417c8c6295f3193c8f28d01244603ec5b98c07087632b4206845b111647bc41a834294cf33546568631173a072c6038669278e4d4c8ec8089025234641da8b870caf14c4631463180e648221a0c64f23ca42c485e908b01f904de58883410cae04dc31887d12652299c38987df083e2a261ef847094cf197c4cc49a78cbe1f4a318d1c914cd04de09b89a70c62472453681c903ea2a22318c13715ea23342f5855e826f04dc8e48a6703eb198c31e8cc8826f23342af91c91362299c09b808916261e6c53b818b160e164431885230e622c0497c85010cb207d2533d27d136121ae31e81348d47105c20e8a668caf0d049038b108a3f164435143cb8b2618f4090848312610df617c83cb08b50d0657c8ae716220d0405c851f16220d041be84550cae4f1c05c8663032229dc58086390a0221ac57888e10bfe2c1c31e85f5161a01d498785930e6e036c384877916120a7c10386c493cf49c4113486b88aa195c589879b1db22b0421c80b914ee062c33185870eda2c1c3ac8057120e21ac586932900ea2b6402683b513cd21ae32c886a93cf2bb417580ec8a3f4b5c4d8437d974627545c18a9286832c441be834115f226c455a820516010d06588851f06fa3b645738ac115a23b645608af90f422fe421c8af9156a1c6431b890f10b24aa41a089e6970f22244d0451f95f22e1c5888ab515262e0c3218ae708761c642088637119e2434487886d115a2c0428092ed0ace147c02d81a921ce10a407d8acf0eb60f0480d43418d56202c567890f085221641a0883a97474ba44d84b8786fa2c42568cad115cd2e0e57381cb14ed0df68158b12835f0ee4107852d114206bc1be4b6f8876063419084c494c71f3c5314b4b8c6e422257dc30d23e5084e10987ca95c700841514adfa31a13547b646e994d630b2171c6e9246e0b8a56ec4ff0dc613da56ac9ad08022d2a44bc89715b92b261c182be910b0eec33585f3110921de43b88ae94c711242e682889457108c6be42e586420b92341c2ed0d05282e42c827c940b0f4c1a949fb8776232247cc9eb1b210a262118449031e1f3c85e92091f3204ec51588f905121f1420392f125c9278e22a9353278e06442128bb302761ebc5c149a982924d4a172c43d05c926769208226933708c42e78b6e92bb0eec10a47c986222dda19dc3ef06750b961db895c8137026c17243bb970e0a863e486050776199c150845123a2266c580899d040a26a499d8b12935319ac4d788331919267630287c91361266e2b98ab4912f225c56f4995933607b4554489793460814574483397660b548fb425da4e2097428247c98776199c52282a087770eec60b477181f6432a1ddc6050776076457343bb83ae0eec951842301d2258a1ddc605145a17ec1dd8b068cdb2ef438c8c0a84bb0974170465195360f0c3b8457f861e09645d143bb80e6219a150c2a107762be40f48a4687770a843e483bb190215fc9948c01112e01cc4ff80fb0ca22bec56a8ac90eb641f2328c7c9077615fc9948c011432064c1508a0b1a1e33d43f18d6e8aff0a8457c82a103a62fca1ddc2a11716077c57c42a185420eec50a81e915810eee3e482a1077632042b98a050f920a841dd8a1903d2258a1ddc5730afe0eec4fd899d03c629921ddc5730c0a298c1dd8c8c8aff0c5c8fb43bb8c56106c38c87a723e2243c4ca88ad00d205b44d442a18f920eec0c89329152e01bc150828794321814659406f8892199421287cf0276278c03787c7275e1ebc1ef82870f650a863e483bb0cd60a843028b13156a2fe44f38b010e3219b2150c4490cca0704210831124f601d45618207053626b414f8401164e1a4435e83690542049432843bb87762b040e98bc687771f241dd857f1906193c419457f87762a4c1dd88330afe048c659457f8f920eec419857f08820634589862b0f36)))) (q (q (ReplayFast.packedGroup 6 0x1a043bb877f245a1a4c90c8125051616bc1a984fd148207ec5758af3171a2aaa0a1c605278e022422a8669032230041dd814300ee2b9c20f8c7b14ee2c4c2df8ab515b22a9c583853904ae10f41768c8e8b7f19143588593024a125418285bf06960d1c0118cdf08d51a2e5d08b4f16ce2e5459f8257083610f4176820f0d1624020f8c66b077607c43ea806c87a3173c46c42bd8be223aa152c87310b60bd41dc82a507a20af2369c75916710c061dd864d06024c021d3c3a70da61b6e59785f119fd1b4e1d386cd8c0a2b3a341c66b0f4516c619a92710b610e9e23983a7165e25840f2861d8be22e6a1d3c61d077607941d342f385e62cfa30eccc11845096e1dd8b0c80db4d9c94386e708aa1de438f806d04b626322fcc5830bf10e9e3028c010be229ca0f8c3a702860f840f843a78e4a01f45698681003e03d20f8c07d0e4a081c0f841c585de329a0a1c455038a14343c08143074d15e608c813f0ad3012c0c0454f8be22cbc48f454b8be2157a2a1c1e1172914c62f8891e897b048c49e44938be2023a20cc6cd21f50f260f581ed133d0efe00b801101c90e06223819107020e3c23284070f5e089a123c19108aa4a1c9b393c7048e4d4a163c63b0f36104c03482c7119e241c488887d0fda43921c8c321087a201440842698642104c445826923de1f92196c64511010b9620990d506590b1e38c80690da6233a149c423056109a63cd8889111621f48e68268848b2c7c3af810b2405000e6808245061e000c864831100de32b46cb883519aa318c5ce84130c761d6c448890d121e21b442c914f032a1a0a122cd471a0209140378d96848b000c12280851026091418683bf00060a4c21c82c716aa0dcc0ee8abe8527102c17587f108b6222443982e503ba0a4a172c2eb08b6222c8e68889061a4d4c34093c70252022417282b30e2a03d41c8898116090e460948373092a124a172ca7506e60f22149d35302521a0466f866908aa0c340c88b55167a2e4c1728b6508f6106438f8293050a0a3c2e7840707220e042e8449398b2333c2988d1287932d5459e853116c9091612283bf80060bac1e48c63108a0efa1e4c43b180d0efe6038d8d102e072c58880ad17390cb636d82768517150c92984931231090e1218f2521da08ec84a420b9ed23ddc25e8f5e81533d4c0b190348007153c0018cdf00de02a41888b730e5a1be49e38c63041627c49ab89e4815301bc001832d01520f24186866908aa173c1118c630732000c66f854f26a611540c8883f0f760a2c2a5432d80060f241869353065a4eac6498226865b000c9a98cdf0a9e0cb41e48c630ad2050c1df868108aa06442e88021051620fc11393d712d613e46b34569861a337c9a98455032214bc2e8828b107e24ca168c2d10af1153e2a783110c39153e00193530a9e15a2340c0db278d15a60378399065a053c427454fa6a611540c8846908c64f1c9b39287048f1ebc34042458cd2291418a4243848608bc1238f34848744941168f78800701bc425831118c6000c00980dd01c6005441a86f90e5a3e9c00490c70a2635da115c2430a9e091411591228a9f43a411c9090848745bc85b822f2221000e4258311048627c4001806f0e5a1be4187925d13c9090e001806f10960c4437c872d061e318c105c24304161a44111837f8e920dfc11c824f1e610dfe89182371ee9090e1bf854f048609147ba454f9ea6091c8b7437fa16e43a41278f20800701bc42583110df21cb4224830f08d220d400189f106fe035c071809922f601b4349854e86ff1124790854f0d2a1a44349873d0f8a45ec3c2838f07ae418c0ab8136800701bc4258311061e11a441a8c6308c61be439680030026037406b80e3013209441ef805102fa271c4ff91a920923f5c0ca85688007000c224885706fe337410586910d261cf412f92f10f890dfe3fd837f0f8a1c3c96448578006150466692b904161a543498856909b21344c98ade909b133426c84db1eb9212e19688179a8e07446034749a2de3d4c11d91108c2f3db42638f6287930cb40a7861700de1be41df87d507c645f21dfc3c9077e30f23a1c25717191abe5dd884b17a5185e30b861d865a053c1f1461785d601bc30e830d051e1f7430b43c987860f2467346178e2a1f5430b92cf04462a4230ec06f0e59185e6328c3d18663114614426780ea099a069c0d3278d182e6a38ba319a902ee30b861d0c1602ea0ddc14f0d5d01be037865503751cfe46a8ae2894b2c9c31241bb9a8e06ec0ee8816837712940dd806f00a61f3c6a344a580de1954196442f862212920ddc84d11421d0c588806f00962cbc392807d03761cfc10381190046123460785f50bfe36220ddc06f08aa2cbc217872500fa2bec32581bb03221d241f88af9264a046c24a84590b712be639e899c909b1d0c4268c0691432be41b98b108fef143431a87f711412be65c3881691434c9410d873c902f2e747f7806e8e87115c19642e385c612c2241c11b09051c8640b8875114116ee88692db22a515a65c48b8f0ad22df21dfc3bf1865106603b872080df1d0c6a384490f9e01bc94491bd0b7501be3a18d4723ee318c68083c5106a1d0c6a384250f9e206c6568a63173a106422482eb061e335412b806f0ef6208c6038d190a820c841078e3d103101be3a18d4714c62e74588806f038e) (q (ReplayFast.packedGroup 6 0x1a3410e439396e601b21bec21d12c203e413d8347965207945f343338232013c0c34327a73a4db427d42d9881a0df210ec0f904f60cac10e806d0542218c2e181230ec1087607c827b0cd6114c030842924ae048c3ea832704fe0b649e3406188a619ac431827f278e0dcc18e88e3096601843ea8399250e0aec94f824d00261ba2030c863278e0dcc33584b311c60c7408c845304fe0af448f866900c210ac10e8865068e19c42f7891b11ca1634255859b036a0cca1a3c42b10c60af433480610cd60d5c0108209036a0ccc2ae88e4843b12cc18e866908a608744cd432792ca07b42fe40f986560e741c98b7306560d1c1ce8393083e4d4c07c8301064e24540a44393868e09ec60b434786560d1c1c9844700da431413f87a10a950e4e13d83d906560e4c86283a705410e4e25e827b072512f613d873c868f0f6420f84bd24ae048c08a91e513fe1844311844704fe08048ec866f13da1c0c20c83472635188e25e827b24ae302a25ec3d9065612f403690c502762e840f18a5c897b09ec2e68c0a874f170c2f7876123b60144141435f823a1d941af427b835a07340e981d904f60e9c534869902460eec47843a783b20e9c13d81d712c2048c4b343a78c4609ee0e981d704f628b409184bd219227ea13dc44907b247e413d8725022a0e9c4ff472584f61c9419590c505420f640e681ad172a047456b85ef05051c96195827b218a179c150427b83ae09ec395812314a109ee1ec872b17f21cac510811513fe016c0eb872514021cb40c78599089247e417583d90e72282420d87a7121e216413c81fb04f60d9c45c841f04aa101c98d82250dde08ac4fa47398e4a075c52e472b839a075c4e4472583b2074c0d685cd0e4a495c5734725835a1734311c1cd03b22dd22e6c32b089204ec3e783d90b9a0e747cc92a2860b188c18247058be23512349c5f11275192e47688cb176d14962fd8baa8127024c08e814d02fd0876215845109661c1418e821d00261d8c1b3433389fa13ec2c6864b06661ee429293b483e72b7427f86fb0d6e1ad40f9459b8d221a4c2cd471f826204bc5ed46e995322dec6378a988abb1ba45358a4b1491096e442825a8ab7156c4b8855c8ab7452c5b18f488803004c469424d8ab6093441c914a85b311440c8928726ce0b6439d8886864f19a422891d126a607e616481f9029108762008327043a0b82388c6690cdd12ce16e84b304491a361958b7307391a2e2c9872a8d0718b43178a788ae3107c5a443d18bce2c1a1cec5f105430a84341839d00da300c0e981d714ae0f44188931916190f4660181cd03a611040c6841f161a0f641e88cab1b2a2e6c3cd8a21022a43ec6ba805b0ae10f4660181d30e722c32150c683073a01b434583d1039a1a3428382a107b2258422486650c6a04ec8fc923b06221cb459f8b4f16ce3934388468d87a2075c0e689c90a0e0a841ec813b0ae611040c6841f022a43ec02d8a5d14121e6c2b8c2570e910f4628382a107b2107c39283d1062241a21e8c71f0e4a141c15083d912c211248de91f905d61a3408e91db07a22b5c06e82830dfe15c450689031fa11a365de862b04ae2ca40348c0b0d1a2ffa392c73d0a0e0a8492b85730e491d26467841b0e3209f2392c9df177a47c4605471f8a0e1ce4150468b8d060e7438f872503ae07343458a4712c22e2a388c20f07724442345c1d7039a28844e4844923f20c443888a2107b204ec31a81cd0d1602445c847258e3e1a0c39283bb219228b2392c1d303ae26c238fc06d0e3e1c945f9473d9652078c4ef47258e22253238fc68300da1c7c1dd90c90e4732a4549471fa5460e4e091894c84fb241c487887d10b20c7c1c9827c8e23164c196470f8c06349a36dc62d0c5e2caa366c62f0c522c9234cccc106de2884431468380da1a0c36681d918061b340f281d90d322ca2366cbe71a8607345ba8699885201544b083ba8d0701b4335891f0ae60c643ec836f10c6495c51081230e5a1f548a88a0103da075c2fe45f98bf6329a1cec39d196116fe0288cf2873b31dc03685bf073a2f1c0e68b5707b204544ff844916ee0e9e06e8952873b0e9c080839d03ae28522dfcc7700da16fc0ec81e5163202541ce45bf977e07345a8812312e90e9e1d381cd03ae26ea1d3cb1903c627321cec5fb1781094e129839c82873304059406d8b7e050c1d3806d196232e422391f907b2337c08c818682870e9c03685bf196232e422391bd01e6050a2dfc06d18ed0cc60108a8280db0cc403686da8a4f1a643a8447b98fe33d44678d0487a311a40718186868f0aec113433180da1b32152c75916b508062238b7680db0e9c03682010232012c15283d9030d0af691693d7044d0a96025845504fe0a9403a820711a221fc24782bc854b115408c827f03220a2c341842b080e0a941a3887f124e0af2152c1190096061a145d3c70cd2115412f87af238e089a100c06d165e0a2c22a82008517153c03642218eea0a92100d1bd028717c449a406d874e11cc0a1806d042907c6334845510be0f44113406d884e19a40c883bb00da01d40f88c7b0622081c133829b0e4610041008227066a0a2c35881250a4e08841b4428b8ed20da400885f901d9050e9e38669032218140a18b99083e278c4d4832507a626d448a847b06c60cc4529825504be1c4417580d319be) (ReplayFast.packedGroup 6 0x17ac61c45e382360f6c56b45a587b6061a2c1c5830b2b07340b645838c0617c45f68b2f1ac90d1e0b68193039a0d1a10ec5010ac105b615b821d125e0adc10e839d16ce160c210831117421e6c22491f916be2a3c19085f10eb647f45cd8907121a243c079886d115a2ca4866818d087e07ec43e825505360a7402d807d0e2a2e2c0b68b908b070adc32a821d856e08749188991043a0adc918858303b2253210ecb75043a160e15b8861165e1872035c3d500d515065168722848b105412244b380361cfa1b1c41f06c511fe319905a80931444024442f8b824a821fcc40b0c550c062118300874f20cc9e3438997f60e2205dc3f901750e76210842e86fb0cac1ce42a186560a82172c14f1109075e2058ca482eb026c03640f182ea075c32280f10be2320c65542b781e20adc17281cd17790b96078817503ae04045a740f181e2073417243438b2a1daa172c2e503ae05d4080806116be47f4486886d0c3a040423f8b3e83e701442c1848b03e50b960ba81d702022e840eb81750202191c641861c81e305d40eb8101056e03c42e0428998860032078c37d082605d40eb8101056e01843358b29175e18bc0fe8289178e0bb42d283c505ca302c3ad8891121a243c43688590686065407842e5978e2ebc22484250f9e208c5ed854105c90a265d781fd08260c3c8fb8c0b0eb622441e2890d10da0e9c1a18bdb01f60f5c2598ad7051116960eb80610b4912ce187802110ba0064009801d1892187c0768ad70b110a265f686ff141a42d20ebc5f90512075c259428985124cfa23cd2092446193c3e7813b0a3642f40be932500360ab423c84fe8b831cac39e4435886a273c0f18b1a8ad300740098186886b075c0e689bc851305d4030856921920a24397872d052617ec6c88cfd13d610d22b4c4b3039a262223fc75b083607f41e283a7067a2d9c18f83d7031110d662d875b085707f487a42e5841e42620bac2e502ea32221dec47f1a490d6e2fd843482eb0b940ba82b70bfa2f9a0bac2e508560d6c030866b0ad21e842f187190b82188c0ba872f12da0ef2311c969114d1706172835b12d221fa2b4c2e506b615a4318862302ea1702311c2e50c621c3a2f1c2e5085634b22b4c2e50ce21c12292c08d1a6d10d651781d717c5103638c8d4a874f104c0fe862285cb07641d381d9056e0b942f1433b867609d2172c1d906b6103434182b7086a0b9434643bd8e5a1f548df42e5919e24344368719077a15a42fd8bab07821d6c17c81fd05c90ef646789130fde05040399263077a2eac5ec843705b10ef6467890d10da0ef42924569822e15a2346c2b70c62302a21ac631081a1a0c15b8061174e2f5c46789130fde19ac16c8435086e2f24332878112ad18c6318835a881b10ac15b81d917e50ef63af840d05f207f41de833d07d61fc2341c42b06b60adc34981170d0619c42f8908d00b6076460288e9119e243c456816d17e91a0e21582b70be207645f7467186b642c4349462b886e272a314c3c50679188e1d687e48bfb075c51945ef83b2178e0f689de885720341ad43a7856e2ef21adc3a706b610aa2cdc3bd12e512f637f85e289670adc4a6442b839a2dd21d3c2b7068d0df615b806117a90d6e15b821c8047123c2de8c4900450ade1ad82b708550d6e334837d00c219ac1ad90b104c6192408b91d924c6006c2de85b90b2a20741cc435b86b60df4259848f06fa261c15b83a689670df415b811b159a0e9a22cc459245d0d6e03084330cd61f5412342b78be20dcc1be84ab1a2e0df42f88b7300da4d4c09493c7011212ac4b483210b360ec4259843d097a1dec5cd8d95031610543cd91fd120e22c4439887d06ea095c15b8c9906b632822cdcb7300da0df42f8804b023612ac4b48077092a008c0fd83b1097a1dec5cd84151b2a1d6c48e91fc897b2e6c0f28d4289670df42f884ab16e6334a163c25703160b1a255c11b027e28944c3432d948a1864196442b81e60e9e2f8891f0ef6157a1becb2f0d250d7e4de81ed16b10c1e58f843d064231a213dc2ef0d5503e619a87bc812717ac69e406181f218bc314862b00c209ec0498307024633041af81e903a6276a1afca8d03ae26aa183c0f90c5e18a4315806104f6024c183835f0d06074c36d435f8cd62d1405943078c5218bc36681d314e109ee4428a6d02462bd2049c06101f218bc3168093024609ec34689c103d224fc53c427b865601841ce8b7306f9024e03080f9060e0cac1ce86290c5e29c40f48b731381018607c86290c5e18b4313832b23ca09ec4e081d700c201b44318b2b168a2c92030c0f90c4e479413d89c103ae18a4317862d00c2218c5958b2507b21d944e9811d0126004c1b3406181f2189c8f2827b138207b4315862f00c221044738b4516d5018607c862723ca18bc31683a700c20f641af8ba080c303e431391e504f601821d3c0f90c4e479413d89c103da237c49f898484f703e431391e50c5e18b4195827b00da0e9c21584ab168a2e82255c0f90c4e47943178b748857237c2e68984874f03e431391e508ae087213dc0f90c4e479431790c516ea03e48628b730c4e479410ec1d9068d03e607c821d04f605ac091837d110a0eec4ca891f2676225c0f685e713550df6183816a84f708741be888504f61a34549437d865608741ce80f90cd62dcc0a1421d86fa))) (q (ReplayFast.packedGroup 6 0x91e0d3925f00da33a210ac1a724be01b450e412b80a604aa0d3c47300a617ac0d381011b19069e02985eb00da0854214824704b607540d38bfc84b7014c0918a4e848f014c191421580a6339c02982c1143507a60298d0083bf07040ebc3f3059901b6239806c825717ac527409d88aa198c1574045896e0112036c1d7042a498c04e806d0c864bac918811703d204ac3308bc708ae0c6445b87a10656091c4ee81de848f10e4355863717e508560f481ed8bd62ffa0f4c12b03aa0272095c9df03ae198404e806d03d248c422b87d908761e840958a0103d717d444141e98bd629420f2c7a10faa078e0af8a5883b318cc3af8487239a307c2d4850b124102760eb91c91972075c8e48be703ae47240ec808b03ae190c03687a10656198404981172462498c97587d90632077c396809d2002322438c8d2c83bf4c1c4418533014616f47fe870109a63ffa0ecc1d7239228ca0ebc17500a601b43d0815f0faa040440541d380a634620e6c5eb18b105d60298a588287166c4f9406d8286302c0ba81d500d905d60a18a5c82d7014c66a414382860cac038c7cd00e1050e029806d01fb301c02981d514b101b603680fd00a6021421191c90d82365a07ec05300da03f46a48661184a17d469340fd80da014c33c8d4681e317ac6c74071a41242c407e90bd0d7a193c0c7866120224c9410d876f08624a342948bc480db0cac03880f1018e01b40298101014647246bc8c090b1a2004397856d0e9e401a063cff7018d03c66a5902b011f014c6a3407180e2023c19580c700da014c396810123921be46048cd70e5e2004045809d2019031e3e78340811f01c43ec8319011e031c5f48a3519761cb46978c8b0116103404e9000818f014c85880c71a75023e03883190fb20cac2cc808f0e5a34bc645840d12da1cbc8a6408f811e031e3e68340811f014c699407180a634d47fb91c91b0901b602991c914b5018612c8427093d014e0b5806100e2023c0368b7300a61564063407182d6014c33580f100e2050c0e640f182d6018421380530cd61aa407885ef06b505ae047816b072605ac038808f02ea07640f58a8082eb05ac038808f00a62f2c0e98ac482d7023c029816b02ea0adc1e4808f00a605ac0ba82b7142e07a45624175811e014c0428573085a2184172891f01d2179c565416b86be07940f18a1682d30bf45de40f1834e0dba047c08f00a603c40388c5281e3014c04780c78cd61aa42a7816a811f4cec04740bb94a20bf465340b393620bf455a408f8c0a023c05980c7085a02141dd80ba818f014c62940b380a601c404785730a61023e029866b056e031c07881cd011e07640b48b73068e02cc58e875b23fa0f0407d81d705f229ea0b4c1d900a605a415b80530eb647f41e0890d122621b43f7817513422ad20bac5f1039a05d455e8b1d265203ec19f8ab682d318b415b82a1068d03c615b805302d603c40f6889b27b20dec4b140f180a60adc0b5866b1346180c2fd85f115b62b841bd868e818f014c3358ae9073a0cc40f680c70cd24d4c4d98a45039a17c432687d5161e4d9c94382950baa1c32047c2b715ce014e04781cd00a643245b980710a8102ee07488c8811f023c029830b23ee188c047c08f0c0a18c2047c053011e0e9c31180bb05ca077c0f48945139102ee029808f056e0e9c05d8423060203a41e8855e81770adc97080ba811f0cac029866b011e10943e78d6b056e206c29e92a3190242f49048937055a17cc15b80f10ade2712078c2b7193d023e047866b0caa021421740bb856e26c2047c08f0776152a047c493056d014e1438053011e01c40e6837d18f6199456785f319fd023e029806d050e1f3c2e691f7086a05a418b4053850e1f3c22480bb084a0cac10a860501e2014c143807114c629da029c5f1011e0adc12d828718f6014c332893681e30cac14387cf089202ec21280f1042b2ecc49f9367039a1b9c09d91f726a64f1c123838f107e15cc92087b70eee1eca078c28701e2073463d866500e20852078c1930b81014e14387cf0cd6014c07892a4850f1814143862b0c5e19c42f8831100da0cac2108ac3161919c631182868c5719c4315862f25be26c2338c5410c5f0a1c03886238ae6152a143c2b7050e0adc560862f0ce201b415b80610d461e6c55a8a7704ae062c2f88b0d26522b6431191e68ce30adc589462f8c5e18ac32ac2b70cd64b7415b89548c630adc0308ace8c5f0adc2a0462ba1920732311c7ff120d18762c684fe8bfb2b242f1c3ad1165069600c801d03490ad622382b48b07104c2c1405580aa02ca2dfc5eb160d16560a689788b071d7c38c87a8891b11044af42a194fe0a84542439d95d2076454a434794fa0764554433194f2079457442a1887209ea0e6c07112b905d653281e5157105b608d818280e305b40e682b702ea026c4a682b702ea0a8449c85830b7e108412c830d23ee01c403a879e85430a8415b817501362f9a150c1e502d905d62ca8331056e05d42f882a117a90cc62ca82b70b060d1c1888421089211ac1d491f7073a05b4028862f0662123415b8583068e0cc45e345bf862201f42df448d98162ebc5ed91e70eb6083c190843d120e408443980fb204e0dd2198c311084247dc1ce8051165e07c415e84fb00ea123419843478be20d1c1958583165e0dcc2f1893a8bf3) (q (ReplayFast.packedGroup 6 0x34040e891c919d10dbe0298d0106de0d7c5ea436f80a63404321826319fa31e44ad8cf10bd233fa131c26312d20dba1adc0530fa23402131c0531a020df41318bd508ae0d6a131ca1d06f603cc1318ce903c22d7a1bdc0531a0224d40068b5f06f60df63e88ce886f7078450e436f80a6340431e836f17aa31e493489870aaa0854674436f80a634041afc7d106b7014c680835f06de01c4029836f06b634041af864302723414330837524c602b43b6805b19ea11ec58b85670c6e243c8508cf686eb014c6828d010c8604e463f8cfd0d12241c48788ad06ea17ac67f437580a63414319879b031a340498690670ace33dc67a8b170cba14621b7cce903a22b3a1afcce903962d7a1adcce903aa28721a3c5131f9d0cfe19f834183ba071c5f3433f96ea0cc60e88b288647190c8f280ba862f1df426e43018cbe3092033c301165a019c59a430180c6019460a40c780a61b22058c0c7016109c60298c6284df0bac62b826f04e23e72172cb7300a601bc3d14247826620bc439824685b318fc49142af80a62e72156d02b18150aa68158d04842b08540a182ad1b2a014c6c9879b0782102c5cd818b23ce241c48988730fde072c6018fab1db24d4c68b88c119a604a419087ff05520fe2156c05302860ab46cb82ad028619842f58d910eda161c2fa8d68855b08540a182ad055e0ade15b82c196e61e8a15bc053170d0abe15691e70bd6241c43982af1f560adc68a93530eea203a15bc6631f561db49e380d902361692157c2ad039617ac5ff863d25d6161c2fa8bec855b014c5ce825b84b617ac5ca425b98d6161c2fa8b7e842b33fc0298d010cc207943b685870bea33c20f2c5eb19f9075e2c392ea82d32ffc0e58b948287014c815806e8277003449b81d704fd02ee0068937165e096c09d800d126e02ec32181428177003449b813b0c864c3412d81690cbe0abc04e819303ca220c05d896d055a287a05dc21b017608540ea8bdb17fe302c5ea83b51561085652e89df141228745b3843b07820852157c50d192a250a0f2c13b001a24dc32181e5009e096a156c1d5052f0a5c5e8875917ad0a862ff8bfe852f1d6c585421b8bfe34f205dc5ff0175044610d811084b7003449b825b0282044c2d2425b82260602058cf450162400a088c11122e61e3c8db421b8ea61e24088879522e907962c5930c82d301c409dc1cd0faa003449b90b10276100c904864f013a05a448284751c0105a6332818f04361dbc94680810a0904ee09d81cc8287164c4f4413b8faa014c911813b02fa050c495800d126e2cbc0b48d23147a07545f541698b1e213209dc00d126e2cbc09d4143801a24dc9119209165e04ec0be80811256187209dc09d168604ec18e808f0286078c84d81d502d1050e0298a1b0286281a0f1c053052d073602981e282d3014c357415f80a6321c36f8a308277014c4098ce7078a30f204ec92f013903f607e8c5d0eb630c207ec7590eba30d2063c0c9016e3c0204ec0b900a6003449b8b2f01fa023a036c05302bd0036006806d013a0f648f28611088a47e432b92570202170c06391d108320b5445c899c818f003404e83d90cae04544ff85c3029a003c0bf409d813a003492f80c701e3014c23b40c78bd6096a04ed257001b02748e4880d001a0274321858b25d50036063809d001a01c40788169027628720b4c09d1f56044c02785a4827707545eb8bb5179e08145e640f1942e33ac6708ce3040a31d2046c2fb2151003600691c901390036078809d0c8601c4330813b24624bac0f2800d011a0f043ad81cd03aa05a440a8437042a2ef20e6c9df0eb6205461388750bea47344418a0106990236006813b013a190c97581e50cc203c45f38a33102a0c841d88c27106221d404685f5239a220c44886371a51003604e8071001a04ec32192eb03ca073460541e5813a498c08b80710b8620342c5800f057a006c4be85bd0ac626fa0e6c1d514b9003604e80710c8604ec97592632462045c07885c31a1628d46458775039a2fa4406872d1a5e162c00782bd003610344be85bd192e00320e6c3b106421494418413b813a01c4078813b0126064c1e0875b0bd602e405d8b67194e04ae21b821481e302747d580f1025607341569231101a0f0415081e503aa2fca156c1cd01e202747d581d503d90a860ea8bbc839b04ac07880932462322461f880d05f607f43428d2c825704ac078809d00e23eac0ea8c0a827717ac6c8412b813a01c46a540f1813a3eac4ef80c7146603c4504843b07821d6c4fa89fd05b207f43f8888b14a221548f7894924c503c604e807114b9031e05c809d80a6340402980c70f420274080872f1002108c15082b1050e04ac0af81cd05f607f485484691945031e02982a1013a04042e180c70c9a4c04078813b0f9e146c23c817d02be478c99284ad13de28f2078c053020203c2063c05308460ac408080c718ca32bc39686f910021cbc21542a1925e02720e6c05303990a1e0298cac84d3014c6cb42478aae1f5c1ba4215882e116c576860d04d1079617e871900ce0fb4467409d813a014c0f2409d80a60274430933b1a92296c1cc8caf06e64d4c3b982fd1a3604a443b83f8834f014c603409d82ea014c04e8c0903aa352204ec08f2162014c0ea85eb17f901b60d391c9034e02740d3925f00da085412381d517a9) (ReplayFast.packedGroup 6 0x294431f8a4715462824210810b104627d46888a26872b0dfc4d8834b065606b405d853686ff05d40e88a33038e0df68e489c886df23340ba43678bee295a1a5c07106960d24519434b82ea01c40d6845705a214dc92f89b0869305d443d89b10cc21f443008e4914a10c2e0ba865f061628cc3e8841f239221ec4e489b1038e277c3898998861705d422b82d11362497c597853685a305d40ee81b713910b0e06c93c68417082c16184cb097e4652161d1a509ae461a148c3e5106e036c309926884770b6402588e11db209e411c86ff062a08ea13cc04b11c2198c3b686810dfe08ee40484c909be450211cc04b11c23eac37f855d003e262c2d2420988aa064410485b1044d08260c891c70b2e2bfa102c46f1511080646a897e839b1f440e686810cfd073676c8b53021b148c0868c2081a3198c62a40c581a20a42035c16b0616082411d8271050e01ac10281cd018a0c3c18582eb08ea14c403882690d0a0dec10081d30472093e1b9842e847301b4233810e840309a41d68201020219341ba9301045703ec23f4201855e018c7ce800f052101ae102806d08ce0734062830f0616111423a82010e2a1494510842f032229bc035866926a64f1c08c82d105920b541b382c30f961a1c15d85d10ed2003c00a8458840303140e6806d08ce081423a8239061e0c2c2228201085e048c4c181150e0e22e498d90c3049d0806537866926a64f1c08c82d105aa0d9c3e592410d0e0804115424f844a1bbc1154205829e4b74036814f08ce0c2c222819100fe19a49a993c705920b5420387cb072a20fc0a481db06fa106426e82050806180434583c884770f7c104c20902d508e608c8352839b0c3c0e642378c761ea2062c30f018a073623481cc818b0c2c062885d003227c400e8013189208240368467056208dc1388287055e01c4031823902160dd441287350a4908e67c88f8f049e3baa11bc2090616031400989f100322174138837f059e02aa104c30f02e9031618781750a520c3c18582eb018a082421781fb050e016c13481230d0a08dc51092dc846f106c292849304f218cc87b4209818a14a4187830b088a0bac217818f21f627fc90a81370692073c12a847306de23dc23c40c58a52158c20f830b00420c3c222807f018a006413881910c36474416482cf05aa0b0c1a484070aee004c104869d0696187c2e7856f04723ec477a82371f8508e61678239049e08ec7d74239802608e4778456f80260644164840706960d2405e856f04723c2c0ca82ae8adf3c347ae8f79032a169c1e442398472064416482cf080e004c1a587931e6903162928087002603122b1c41f003a00640d1830b0e2a07ec18782eb0a520a1c0ba8269055e018c42182b28a53111420f919a867720a4413885910da0cea1efc7cf00d90e0631f91b284031a44368411f98e21c6466140ff8cda2fca07ccb4f1c9a2e2a04bca0101fe05d203fc38100fe047c223866714322a5c99d894526524724211818f0a4a1cb41ef8be5180201cc0018201034603b400e858901f212dc91d85290e5e43d48a691b91efe025c89443df80fe47240ba438180fe47240ba8447023e03cc9948c0107be1f2203fc11f00fe029c44a407f870201fc053894523920c2c2c6820104950e061c0811f2392251499d8201014e03cc09b85250e5a16342b1904302c63dba1c0d1c9128a4cec10080170a4a1cb4062c0a70b1a158c06280bd1fa50806008800f13fd031677b80c51edd055e7b8815720ed02a6054816f02ca3c3a08fca19023e24dc0068945026e47240dd41a99efe05bc8bc411f888e4724211806f219215bc039811f034606a4308866f0382036c1008803003a0af41c08589128e253a2b7c073088e108c0d181a90c2207040898148823f472421180730346047c008800301d9158e1c9856d06f5155e04289ae8aa718cc2c1454f801a045401689368a970c6c03787d48a8301d44cb43cd834e0abc154c1cb011d05fe025817e84c7022490641e988224152083c4d3113e230c256407183d20aa40f28acf00e217dc67f407183d2098c2a0859904c6079456787a100e22d7c09381070e5e1d64829407180e22f54994859904c607943d081e923921cbc4b783dd0eb24602131c1e5159e01c45ea81e90fa233a420883cd04c633f448089130fde07745af80b918fe079c4d08a1d1db232c2131c1e90fa233a40388bd50f7e07941ee85930c7a2b3c4f48c4f024207745af41e580e22f540f28b2f19fd079613181e486b74724191426380e22f540f48263137101c60388b5f039633a40e48a1d03d20d6c7e54541a1b233f2029c0530c15000e029800280df014c037413780a604da261c053098514f602989c68a67014c2a9453180a620d2294c0531001149602986f88a37014c90f451980a64872285c053131d13760298b9e895b014c304449f80a62d92249c0531ad9121e0298b0488f7014c6c9447980a62fc223bc05317a511d60298b1088e7014c5dd443580a62a92218c05318bd10ae0298c3c8833014c5a6440380a62e221e8c05316b90f260298b928777014c62c43a780a62cf21cec0530ae90e4e0298d8286fb014c5c7437b80a635da1bac0531b190dbe0298c0886bf014c6b3407180a63404321807119fe197c1af867a80e3014c1bd8acf1a0200341b7866100e239241ba437b80a6))))) (q (q (q (ReplayFast.packedGroup 6 0x207c24d865f20ce08ec03881c518c21bfc10e930d109a190400f8979030e05041d482a30fe2072c605421d98c201c4205856706ae0ea422d87f1111222c41568b2916ae2e4432e809104390ab60e582ac86af061c00e85d1175e072c59f42c1842a1bfc0e2855d003e25e41c0818685472e845ab8b67108e2e520e2cbed03962dfa03ec58500fa06ca0d5c1c51ac90176188806f000602d416083cc800f046c003804b061a01d42478541000618f42c381aa800f0dec02e902b000d06ae93481b280bb161429040078096061c1be800706ae0e12003c31106fa0dec025818703020e5437f828300ea06ac00384af029a0f541c5838f042a23fc02e8f651dea3c347bd85c9032a2dc202ec4c9223a3f3c868903d032a08b459840078dfe197c2c9814107b6109c1bf82a30e2a1f7438484b100ba001a1cac68124d10e160108a610b721d1c362438182820f6a1bfc40509490dee037837a86fb191c31e837b8006012c1868311030e0f5437f87d5043e0d5c29a827086df185499e434b81ee4c3213ec41d047618dc3cd8525050e0acc12b806912221dc413e411582ea1e6c037823b21f6045405a805b0a4a0a1c12b88cf083609f2150cb7503da2e6a09cc1c7069604e41b782a1039e04f40e881c70aaa2dd460c8d4282730dbc15081cf027a07440e3837b02723f2c1574139838e0dbc0e882a106f604e48e4847a8273048c0e3836f03a20a841bd81cf027a107c6be81390c860b4209cc23b242604e402d909300de05d4138816b06ea1494143863704ae0bb4356437b96ea023c6a1864321250dbe15081d1038e08ec1b78b75011e350c0918429107634f402d87cd03a2073c09e808f038e2dd44ea8c890c86352c20688cf121e22b41bd85670b0e0ef428e437ba61a023a1b7c1c70fa20d2a1b3c69111e50d2e157832f82460b4630083748543073c09e81d1038e0b442f682a085a3048c1578b750aaa21aa150c3751a7a47245ca423b854234b411d813706f6146c8e48b8b03b63f2c09e42a1847604dc13c81e7027909e61bd82790b0e0a8213cc37b04f231ac6b742a1847604dc3038d5284f308ec300813684770dec13c807124be0b4469682a1070a15e46ba823b03890b461bd827910f601c2150c13d06f609e4038925f17160784696427985422fcc597827908ae0cac6ba82d105e708540c981ec85a309e409e800d03c22e2a150c2790396075409e82a103da35d2150c27908ae06b41c2837b0c86197c33d851906f609e40ea813d08ae06b41c289d5087625a46b78c510c663044355427986f634b4150837b1a5a09e40798bf30392481c09e42a1a3922e2a13cc37b1aea17ac6b786610a36392211dcd2d171608ec1c281e1027a12ac10a423b9a5a0dec31e8b8b070a0784934813d0b0e15e46a985f51ae908e61508bec83db07142fb823903da231c09b4239838a08e44b482ae847307144b481c505a22ca476c80d116ae2dfc179827883db17dc53b41c5838a17dc2df41c5838a053c0e5825a838b170c197834903da198c2f58455057a012c0e28d5f0b0e4c8c27e84910369071676c8cd108ae12dc11d82d9047207121a4c32f069217dc54943498bee0b6409b432f88ae01bc0d38375058217b423a430b8582069a168c5f704b7025412d8095035a190c975858712490ae692f8cc1026d025632d818d055e11d403782690f36104411a91e514420254313837b06ea147c2808392846b01bc22b87d500e2045c0fac5eb06e9045e0378269082210ec0c680ad0b3a045c931837b0a4a1cb4143905100b6233c262890f07de0cbc50541d98cc2419a0bac06f04d104f60ba813d2056297209ec1f514661e840ec89df26a604f45138349148e18dc1a580710616295c2f58a510246272416889b1023a08d4483850f05661d4c15c85bc846b07d4519813d144e10dc1da841103b2277c9a981290692291c1a580710616295c3ba85eb14a20b444d8811d06ce116c31b8873007e0dbc3a987a5121a1fa43cc823513e90dbe0fa8a33027a289c3d081d913be4d4c1a48a47069601c41858a570bd629440ba812313920b444d8811d0cc61db42b385bd08fa0ae451c850114990ae638a82b914010d9e09189c90c6e07d451987a11116473428782b318fa1d4c38a82b90b790d2e5238637025207d451981d913be06440ba836711222944483863d10e641844578a570ee6164c4f38a5e869304f451381d913be4d4c0ba8663069601c41b38a51260e28fc1a481d913be05d43319353027a289c1a5807106ce29449838a3f027e181c4d8436783b2277c2f587e314ae04fc4d8434b869629442f5830b14ad0d2e0ec89df03ea28cc0ba8663260e28fc1a582d113610d2e59783498bea295a09ec1d913be4d4c09e932906ce26c20fac1750fa20d24038875b03ea26c41e381d913be01fc4e481050c760d2c8108a2686970d24038875b03ea26c40ec89df00fe2724082844702ea27dc610838f08da10845048a9d0702291a0fac17503b2277c0798a570bd607d452841d982ea0e541be837f136205d41ca834b031a0eb452b865b07920dbc52e83e50c7e18f45238a510216164455181d9141221d42108d6b104627d450a8a27219e12321b7c36f07290f961e491b302e90f261ca87d102e90eb60ba83950cbe33240ba83950fa20d2c0ba863d072a0dfc4d889a714ba) (q (ReplayFast.packedGroup 6 0x106c159890f10b209dc0fd85eb06a604741ba41b380ee04bc2218b77000625841978474825f01bc04787d50366069c0e881cb04b604ba0d9c08f265211ec0f6819303ba11d41c481b2837711d40ed81e725ba0abc03f808e8273071c09c90c9055d06ce047821526520f320bfc17f027905a61ef813c821739e45c1407782d2023c1eb847500ee4ca42fb847a80ef05a404783d708ea0f4c22781a725ba04f403b8175000605ac0e382af2192489c28d810b0b3a0b420b4c169027a06cc0f38474836705a409e845707aa05fe05d80c682db17dc48f416982d2069c037845702da05fc23a87d504a211ec11a821482ff05a402e416d82d2069c1ea81d108e905a69a9806f08ae0e3c1cc412f84a211ea085c271050e14c4176874281eb2e9c0858b1481d748fc25840d98eba2e5a03bc30f01d211144ec8ed900ee28dc8e487d10f0221e4484866106ba11c41fb867d071a0e3c396813705be03645d78159038e41fc0978b3a81b321e43e880f501b24b62062c04300a2031407540e981d21114187922716e60d740bf40e980ee1e045b9816907ae11940df82af219203a40dd813682d30c3c22280770f762dcc0b48175146e2ddc235888f07ee0b841cd816d02ff11d40d982ae82db14c40f282af048a05b41ba4169946e05fc0f2816882ff05a41878445075211ac1fb847100ee0f143c087bb08620b842f5839b0776046c0bf4169946e14ca03bcc2100de01dc13440f5849a27c407a85b5045233ea03bcb7302d201dc1eb81bf88ea06ce0e381a682d3308403b87a1075228dc15780710afe4324149875b082e14c414385250e5a08ec1a690f50c6e243c39787a910b2219c1f78ff880ef0c3c2258b7708e201dc3e882ae80ef0c3c895842508e201dc3e8826880ef05a4187807722560fdc6ac808908960fd41d0812917ee1024238888f146e1f440d3875b23ce241c486882f10da06cc1f5819a836706e43299266833709c4298862882d328dc0384077861e01dc238409984de09ca03bc30f08962ddc51b912b07ea10841cf82dd155e02643e88077077e09c45b982cb08ea05a40fe83c320320414157416988ee071c1e8407780ee012c07240998fa202620acc23b18361c64633409984e20c3c225912b07ea0e7c16e8421084a149439683a1013221bc1444099955e1494124816901321624028815882d344d48b78241216d02660b48099047a44e20b4c14102b30f3c09b4157800e0c520a9c4130676067a083c1e712d9040e39b883f1fe103d63a6910c81a7168c08340c1884e001c133820715aa0a6a03ec00723f5017e45f819b0f95015688290311f6e083c0ca849e808701442c380ec807b00f426d84d909823d9201ec61709be13248ce4007807a000c21380070622010c02a8137011e01760e881a6808700f40018007061a0c44103805d008610d202ec03d0006109c0698bc3040e0c34188805d0087337c2a592870672324c94f8534807b0c444ea821b036600f4398833f0d02337c9a9822724d613dc0ab86ff148100f60d9821b13aa0c34188804306724a7c01e858704724f1c19f403d80860c3419c929f0366086c4ea80070622055c02f80e301c2161434081691422040c01e8db91eba3bd428b8f75050a0a3c0a9821d0ba1017e18889d50436055c021830d06724a7c0d9805f19be2384520405f86220cfa021c0430366086c4ea80070622017c0ab807d19be2384105407d82ae2844081803d232a3ddc07191ab02b212e425781f10a1a0f848b8405f808606cc10d89d50622161c19f8cdf26a6089c93584f88087198410d89d5000e0c4402181b508aa419c03e40438d6a1aec0d9821b13aa001c18886ff0b0e03d4021821322ba01f41f0871b26a5010e37f85870cc206cc10d830d04c2010c00481bf0b0e12dc053805f1ee2448401480c08087198437f8c55096e086c4ea8007061a0c4403e8cdf26a6089c92e848500850a4619c929e8473035c27f416982d22c840ee8bde82b3133c25c8158842705940b7903b00223d7a0f8c1650022412c995903e837f059c008904482b31bfc8d24043814e010c0b1816f206e444c0938075040e3f1c85c85130625010e1308f331eaa0594788812700ea081c77c8f230a26010a0abcb7f03ba349202fc81f00be12dc37f820a80bf017c1a7815701b6161c501405f82b2087c1cb805f1ee205bc8b4405f81b6161c02f41b3837e2754003831103b206ca0b0c61302c106fe00381910cc6084c07080db0b0a161c8fa81bf038600841fe81f1089a12cc31e81490b26436438e8708842708e416c80210cc60644003831107c20f8c2268427064a007c1f883690a0a1b0c8088213066e16bc45c4239a78e086c06b801f189d08761f088bd07c5086e00381d9026d084e227821283e30fcc2504103820628420d9c13700fb01f40d941c589720d1c24441b386822dd20d5d15b22ce144c7e2416983a2071c5b5407d826e0774198405d885607741d3400780ba001c025830d00fa161c5978fab03e20af427e407d80ba001c2c3804b061a01d40d94007800e0c4403e821b1a4901f600381c5061a012c02e807d131605a425786ff0aba06aa03ec2d900f905a60e2805d13aa001c2bc8169043a17fc5bf421d8af2072c11c41c580ba27540038311042a0a440b4830d05d60c44025800700ba275410a82910582) (ReplayFast.packedGroup 6 0x1bc1d4863b014635f46b583f7050e14c40cd82df046e1f8443480890a4a0994135882f02a614b40dc80fb06ea04a43728c4c814705d403e8071082e01dc0e98321000601ac0328a6f034e0e4c32e843f031a114c332803f0f3601641d487bb0f0e479c1ba8907265e20bc43e8129037209543e0408b80d601945378457079a01bc22b87d500fa01c4035806514de069c0ba8059075201dc0e9900b022e0a1c1ba8b6f08fe24a413c407d80d60194537805907b2022a032c06f00b211ec03e83d9011e0194185407d88f601ac01f8059075201dc0e9807100fa023c05182af015a026c5458263034d02b603b81d300e217ac1ba81750eb6105c190806b00de01641d48531033608dc434852510e60cb461381a6814705d423d807d011e01c43ad807703a61dd4035806f020228ac2bf82930e5e1eec29890fc80fb115c179406b82d61cc402c807703a601ac3b987bb00fa01c41ec827100a6083c0ab85ba812301e4157407d8656000c02c807703a609c41ed85fd24f60a1a035c06b02d600fc0ba806f00b201dc0e987d507b201c4138875b041e01f4597847b06720cd43ba876b225d01f603b81d302d6016403787d504e2083c0ba83d900e21d6c01f81a70726024419c83350ed602947fd406b82d601641d4807703a64d9c0d3806b0cca0e4c23d809100ca483404783d900e101ae3e3844902d600fc03b81d304e2014c031c20f02ae443201fc06300de016403b87fb0af600fc23d86650a921eaa01fc03f011e018c03b852f00ca069a01fc07700c614bc0d3820d03a6256423d8133007d018e03b805900c6074c5b981a7087e083403783a900d61dcc05183d900e20c841bb887523de473403e40a380ee01645b983db011725841e6407d82ea01dc0e980710642105c3ad91e70336402c157406b8cca0c5c41088b508a61f1c93385e50faa119416b83d90c41018e5b981a7041a11ec031803f82ea01641d4807703a61dd4032803f011e21d41ec91cd00e2479c58f82af02020dd2031c07703a604a409981bd034d016603e806b02d6016409e8063011e2dcc0d3800303962584157406b80ee074c031808f086e016409e807d00060b940d3818d00d60abc2148cc1022901ae03182a880cb072c0f6406380fa016409e8077061e087c03181a7031a01dc0e9807d00d6016409e8271041e000c1dc8449000e0a1c12b843d083e0c3c0ba841b0f3601bc1758e6510320c7c38382af04fa0c1403286650d620dd41b387590d124454483925910b621cc887878b035d0196224807d00b204f4001841f061e001c03b81d300d609c410782eb02ea1e6c03181a7050e106c12b83b910320c7c21e806f031a1c1c157827d060a11ec3ba85eb15ee0dd415d86eb0e520792031c07703a601f40358059027a09c410780030772001c1438257087a107c224830f02ea106c3cd8191165e0a2c10f847b080e398c3ba831f0e41016603e807703a601b4051826901e2118403582a700b208ec8f8828704e20ee4107806301e601fc334821f08f60abc3ba806515ee3ebc15d828d001e06d42e84063814603c403e806b04d2016411d91f1050e1e6c05381a7085e06342ac808a80b301f405180f100d609a405380ad025e01f405180f100d60a1c12b8269083601b403b81d3087a0a9c23384610f360bac0c8807f05164f1c15784070112062c31d8063063e016443e873110a6241c11382750f4a14e497281fb0ea614241ba412f8f36069c217818d1442022a056c06d014603c403e806b054e118413480a700ee074c0428271055e0ee4107841d0c7610bc0798669043e4f1c23d80890eea088488b85eb120e0aec1ba91e70f4a06d40388753221e0c2429e40a380da029c3e780a280fb01f405680a701d303c4051c0a302fd02b603e813d00de02b4047807703a61f541f440ad80fa02b45b98052815b02b403e83cc815b02b44b08070815b01f4047817508221e6c03b81d3086e0c841d580e9055e01e414380ad120e2434489886d0fde0fe44d0816b08a62dcc0d3818d10fa09540ce82470ea61d7c23d83e706e901e60ba807703a601e42ce842d034608ac1ba40e9811e0cac0c98215165e0f3203ec07703a611245a38b7704d20abc20e80e9027a01f48fc80710642479c3ad890d10da066a074c44916ee029c03680e9126a03cc21740e988922ddc1578b4704d247e403891e7120e21cc03b81d301d204bc21e816a825f01dc0e9877506420ec410b837901f607da074c07703a611245bb82af168e09a447d807106420ec410b80fb0bea061c027835e815b05d44678b1f04f202b41ba40a3a4ae031a045c071082e01dc0e98101013a0dd4183828680ef06cc03880e9027a06ec097842f013a0a1c209817f00ee110c5bb806b04ae04041ba875d034e110404582a705d601b40068935031a028c0c4850d0fee0c7c3988dff00b106ce074813d037601dc2a7824e81d303a40d3812fa65211ec1b985f708e903a60ba81b3055e01dc097844300fa0a1c074816b0882071c23a81bf00e2000c23583f503120b1c23d823b0bd60dd40f985f506bd06fe0d982af038e11d409780e902d611040c6817500ee110c03e806f064a107c13e8635060a11ec0df871503ea079608e864506c21a9c0108546837f18d423d812f08862454175841f02ea06cc15780e902d601dc03e828704ae))) (q (ReplayFast.packedGroup 6 0x17626a805c82ff134c02e417589b601720b6c5f500b905ae265805c82d3132402e415f898e01720abc4c100b9054e25d805c8273137c02e41338dea0172098d23f0969014e1e98052812f1c5404b41038cbe040a009c0a7002504be00d82008253053c328412588ae0852017c373005d048e053835a822f029c19141158baa165a085c665062d0416266805c82030c54003831a81e32dd40e48be681d32f7c0e48b6a81ab2da431240ab8e5a056405540c78c7e000a059c0b315cd031617f82f5197102d60c38c4f026d02b602e85db23fe157202dc18100b5028e028805d0396283a04ed3250961026e42684ff00b9025628a83fe81231904001408d893a017201ec4fd007a0172045c1ab1f7e14447e040798aba0172031c60700bb0174692835f0fa23f2c031828301de157c2fb807880c70d7c90382830cce1f440314089919a000a03cc07915e101f686c800280f301e4079828280f3000c03b86610506073403140778fa2000a037d1c9000501b6815800280d74044001406581720c72031c88319dd01760318af100ba115c0b6805d0506000c22b8063145202e45c081b7158e4cec99483cb07ba1cbc5ee831d226d017603182830006198c5228af103ba2dfc0db933b017233c46b48cbd00ca3244994805d05de34344238d5e80cb06b44a083491ac9018e141800300c601ac0328b7e80d7198c5228b2f0c8625a4406820880cb0a0c9e380630006198c5228fab1a1a4d4c0948089081e32f41d98c4a80c7000c1418b2f0cc6115c191891f16fe07842f58a3b0eda1f9c4dc405d81aa4c3a02dc741026d01660b085da80af015c332838b0ad60c5c1124057a4560e2c29d88bf044e4db402c84fd00ae0a0a02cc38b1445015e9b6838b144600f202ac24b08d220f2029c3250886094a01fc41f140900c62c380c4805f2dcc297401383c6057a001c02f000609a40ba81688007004c03b81d30062069c017800308ea0ebc3f183750376071c09e82af2192108c32491c5047603ec5a54031805e00fc0368031027a0664143403f800611d4009802f00fe0abc082807703a60ebc19087cf042e09a2018c02f00fe0abc0c5807703a6000c23a8013075e01b49b3813d0ee605d40188b730f360e440b5402f807e05ac017813d16e6023c001805d08e900fe01f807703a6023c001847500260ebc017813d03ba024201fc08f00ee074c009800308ea0a1c1d789a11112216c445808f00ee074c009800308ea0a1c17781d1034e1154334840b086e0ebc190832b007e07fc97b403f854e14bc398928707ba1f5403783191cfa042a009c00308ea01c4017813d0026023c0ee8c01055d004e001847500ee074c038802f027a04e40d38271076e00c45b9816b002606649b38295050e00fc375401380a611a402b807703a601c4017813d000611d409c81a704e22dcc0b5820f0a5e01fc02c804d0026005400782c30dfe0d7c470853d211e446c3d8860100aa3ec413681c480b3015c03b81d300e200bc09e800308ea04e40d3827116e605ac107852f00fe0abc02c8163032a3ca477682ed00ea0a1a02cc07703a6083c8148f0705da08fc14382072029015e03b8071005e04f400184750272069c5b9852f00a609c420f817506aa0d641a28401024a2bbc3ac837480a7000c23a807703a601c4017813d0272069c2238271076e107c895846b02d6087c66f820f02e23caa01fc4490cca45ec3e387310ee60e0c15f4031800611d403b81d3025204b409881a7056a11ea017c1bb00070164001813d005e11ec006803100e20f640634031800604f4017847b001a031c01f803104d100fe017847b00ee074c3ba8003001a0abc20a832100b20ea43ad91e7120e2434439886d0fd209c4613833d0f32069c117836b26a500be001813d00da016401783d908d211940388271007e09a43ad8053013a040415882870a621cbc0464053805e03cc001842e807f00bc018c00302d100be00180e90279000e03b81d3005e01c4190800302ea015c157841d0316019401f879b0062275c0d38453087e0b8412a887d058900c60b5802f00e205d402b82af00de479c483887300620adc0474031805e01c4032807703a609c42f187730eea304c23d402f80ae019401f806f00b201dc0e983d90faa09c4029802f00c605aa017c07703a601641ec808f086e05d402b82af083a01bc1d4803f00ca014c31d90550e2a2bb43ab87550ea6016c1ba82710faa142c153806b050e149438b8a670a7a1bfc8da9127042200bc477803080d701641ec805701360f32029c2eb00a6275c1e6405b80ee074c02c83d9011e10dc03787d502ea015c157863b00ca0ea42f58b0308f62144029405782ea01bc02c83a900d601c41ec80b50246330487d8271011e0a1c1ba852500b6015c17c83ec80d701ac4b4837480d701641d4807d00f201aa03ec07d02d601641d48079011e01dc0e9843d02ea18cc13d828680fb0cac001819300ca00fc037814f2016275c0d3806b011e1f5404a885108f501ae0ba875f0c66105c03b81d306420cac03780590752432429885250f5101960ba8059075201dc0e9806b00fa01c4190808b011e019415790c9020215fc11d8375050e14c42a9406580b2022c047817500fa01c43ad841700ee074c190800300d6019453781a70726197421f818d0e76114c332803f0f36) (q (ReplayFast.packedGroup 6 0x9e01380410069009e0138041822e000a013c0a7018a033c06180b705d600cc047845114de198c0e0891f004e30fc5ba8d3505f61964644825900c2109c10385450036020c14e823b0e2a18e42808203115622c42b285610e62023490083270665009e05380c5006629bc48f808f1f560f6c2f580270236061c01dc04f02d900d617f81e1167d00ce0d980f103c22ca2013cd3d05fe316a004c0351e32009c09c817502d201748518009213e42743719304804f009c01a8f1902e200ca013c0351e32009c014802b20ae421484f804121364db4851878b0075010601a8f1900524214015909f0de2009c82b87950f1e42a492d90aa8067000c02b90a3019a016484f86e309c6139c84e8009029204dc019834b096900ce01a8f19019a42ac3c7909b006605e480b85a30196066c93080408293015c85184e309ce1b8c31f92cf06de14fa02cc0cd21561e248548057214600cc01a8f1900b204dc2c0800910de429c2a8830115f903ee2c08002819b033402b90a30e66427c01a8f1903f64272066c057214600cc01a8f1909c6427406690a91fd61684069c899118a066a066c0570d0e428a02bc0350de61e5c3c5909b2156015c0c6879121521e2c85587972136015c47e9057215a00cc01a8f19019a138484e80d31092405c3fa8359242e284c852890b002e3e6a066c79121521e2c85587450de600cc01a8f1901361b0c02287f9118a066c2cc800320221da202bc6f3006a3c6484f803d00b207dc001403ba4d642aa01ac035019a015c01d814909e2428c3c8878b21524d8c8554057806a05cc84d40358076052427890a3040200d482b803b0292139484f84f1214603ec00481d300ae04dc8428507006e07d4856878b0f7642aa01ac03b0292139484f84f121461b3c01980fb001200d43c888a521522314361819b0f1616648558003202248620a4c03b029613ac851879121521e2c8558797213600cc84e88fd20ae0524069c15501a5052e84f803b01f613d40a58033001205ec85385510316228c45d909d01f6002401d81890a26003c7cd41958602000a0bdd09f007603ec27a814b213a00cc004854d214a05ec85487950f12120484d90ab1126394c9499085006e064a0bdc0fb007621bc27a414b8db21b5436e90ab214e4214729909b0f2a21bc85440fb807613cc851820101f60526008901681f700ec0e980030b02059c09b40cd82ce405a01dc0cd213e055c004815f0076428a066c4b10dc61bb4851878b215500ce2e1816d0bee033485190ad032a1e2c3c88797215642a484d803303a64edc84287bb026e141c2c08009245a427c01b81f48067170c06690a30f1642ac3cb909b032a17dc0b685eb0066121c09b848b01f6415c2e5909f0dda13a415540fb871e0522066c00302da170c0a581ff01f6415c2e5909f09d6033478c40fb8dc203ec78c817b21361e5492c90a88297170c0ce85c30296415c2e58196829705b42fb81370b0218fc2e1820921521e5484d838f24d2052a104c6e10b021d1435b869d2022140c61784a7053107fe2e1819da15617240cbd317213d065678c85f702da17ac2e190a30f161e443cb90ab2152426c9db90850b6600a4019813715420654245909c831b4e7c2d94033831a415c2e5909f0dda428c2e18791215a1e5c85487bb213649049db90a706da0f5484286cb03a6284c01985b3214a086435088d711b606720c6d0a3031a1bb484f80591e32074c100418d8b86428c3c887972152495484d40cd80b2427c06681972139033607d9057004e016484f86e3029e01742739259001242a406580cd1fd503ee02c926b213d016602c8168819b22743fe804080b300e40ff909d00b2033407d85cb20ae22fc39985b281f7033402c81ff213a00e407d85b3117e25da07dc05903fe4274015814f09da002407d88bf210a1b740c988a90ffa032c02040fb807206040ff801f2139033602c81ff213a00ac0a78e3f1c8603342b384ed2146000c36785870b02082436180450fe64a4c0c9818d0b8a171c006902b243204f46338b3f047616ac05e80fa841303340ff909d09da0dc485140cd8012016485687bb214e032c06642018f2e426a02cc00303fe4274855878b214613b42e490ad0936016449a801b0085016632f805883ff126c01c814f08fa13dc001858703fe42ac2e48fed114a1e3c85688c5213624d40cd85e10b4605e480b41ff829e07ee24d803908fa13ec37086870df642a42d08feb113223140cd87950b86172c84d82bb071e415a0cac6a5109204dc3fa8507032907de2c0813683eb429c2a884c2832b485c0ca41f3a40e000a0f8c643001a274449b41ed9816072c5d041e58d36097a0f1c41d08362d3a07dc41d0c6e140430787eb105a11f40cf80fb27b5074e02781c78346000c4a880030346481c0d180030fa233bc00140f781ee27420d3c6610005068e0d381a3038e073459481d516e906fe0df8b14839b012c09e41c7834e068c025813d03c203c2074c9c303c203a20e2c0e903aa2c820dfc9b703aa2cc20dec1bd02ae054c8c741bda31204148cf41bb85424a5c0e58b328373076400141b383aa03c20d7cbe103c22c8a0d3c00300960c8a062cc3f018a04f20d1c17b26a5067625b86f6833712dc2564199896e393a0cac4b72529064e25b84a8831b12dc963418b896e128a0c4c4b70739) (ReplayFast.packedGroup 6 0x417c00140eba61e000a074d2690005039e291800281c7197c00140e18c7a000a06ec67f0005034633d8002817719d400140b98ce6000a054c6430005026608291548127060c0e981808117000c22a808b04fe02043008d3d01a2018a045c0031a86022c001863d0125022e63c816c80ff1d2c2db407ba0661724817407989f601e2039c7dd259d019679082332121017e880822d1e75017600380c480a303a40e2402d80a2074c008802c80a305040c0801f0dfe01e42eb850c806b04e402e919680271f446c3400f800600d403f8065001e288405d400f806a043c01a806500a210a403f83e3006a019403f801300fe00d4032800f07e60fdc0e184290cc6070482f8581014203ac02f86ff01c608c454d4065800e161403d8b1d002203b201ac0350006190c09d811300e6439a01ac003036e00d2028c07f00c900d601a80b9000604dc03f83e300e611543319353278e017c03f81292676190c3968007034a439c498801f04761cbc008808b00a2161c25e80fc806b02e40018643034a198c09b807f001e039c99d93c708aa0c7439683e302520b3402f80350342026405487d901c102a603f823b0c860b340d083f526761cb422a80e70cc604dc0c7825d0c4a048400f872f022a0e7c028810713f100d6396831d01ba02a401a8a0081cf190c33181de81c744c479c816b2265003e008800f21cd03865c281592269037606e816f02ca3c2206ecf3902c640b205cc0b90005036e2c2800281af161c00140b3816605cc0af9184819f00cc09e40cd823e31ca034c06902d201748c540699ed6054c7b0400780d20524003406b8006161c0314007800e033c0f9833e80d3018c0034051957606a2011d2090e59001e00181d903e6001c001813700d201ac07080510046161c07180db0202033409284af00f2008406b816d1909035e0388c3f026607f486881691e3d03360a08181003e01e491b84b10bae1e0c3c6402380a2008c06e801b0135008e0f9810101ce014406b82cf013600f40118979000e014404d8021007a000c07081f30282049425a8155100e033466e402381ae000c003930f0236008c25740e78096039a028c12300a20374001867f0dfe006c99181410a1a1eec1a5405183e6048c08086ff00a2039c16a850d03e6000c091810101c21bfc02880e70592112c991801f181a40ac0f9800708663274085412394aa000a070c0030c860384085c00314aa4baa070c04b0006048c00181f3122e026c03c80e101b648dc41d810107e60fdc2eb82e880d704dc025813700d601a2056c6ff00f101ae1ea812a80d301ac00180690572028e0f983da80d30bac067806b0752000c056810b0b0e4c343138641014601a40f681e9086e30da034c0ad0216000c2c3930d0c82028c00386270cbe315406781f31a961e6c0f187a7120e243c48888ad0fda08ec5ba8c8900d208ec69e8b751a6a2f9c4d2819e8217000c81580ad00d604dc00380a30e5a042a06cc0d916c1042e0f981a302021bfc085817582ea057c09c8f668217042c258414b8cbe22d43e18aac815b01ac09b814b0159033681580cc82eb3dd40b491a2815b07cc06781c7015905366358002829701ac09b81f3019e01440564117a5d6000a056c14d030204641ed40a3819e001c08b406b826e02b40a5806b000e1cb402886ff03e6038c00180cf25d6190c31e8015095e06ec0b980cd014603e20b9c0b3232501ae071806a82ab17e461d414b826e061405680cf0299052600181238c86075a08bc0cd01e3048c07f40ad800604dc06781f3000e04040a480f10b0e038c0c280b512f6007c37f85690cbe40ac085872d0e5e089425886c70ba202b42ea811681e307cc08080030cbe114c0258185016a03c400b86ff036a1ae407384f705aa17649334149826e012c095c1190169048e0e580f8822f1cb40ac828881e302d400f809a819f07cc5b98100812b018c040408b8356025404540cd83e6001c064cc89081a08ea062c01b002a03b2059c17f02a6468a042c69b06520fc2040c137000618fc8e08003026e020453b8fcd018902060648ae7000604dc99d81b7010a2c4c0388ab507821d6c06680b302562b649948b0d01022b942f58121160d03365738003019206dc03883c126762c4c09b808516e6231c5608b0708722b443f840c9800604dc97480c583b204f2009c0130279023e16c80028027009c05380c50026155c09b81e7011d031601380c5006a079c0ed80b916e9031655382ff15cd030e61c8759188102de7be817f1ec1023659881c91751020e01380c9016e030c03780cd011a03140078082818b1bfc02c8f88811b033406780c3016e03240468ee91f0e074c27992051f0902360538003019202dc067806f019a0bac062808c819b009c63640c580060bac0e991dc811b3bec2c08879010d020e37f80591df901864158002801b003449b4059966604cc02bc1c9167d01060d781d503922db2013c0270082029c17b80c48083009c020805718e20bec615405785e20bd460d404180060bac43c4027804e000a01dc63d0236123c2dc83430b7900d601d82ff05f63222013c035004d00ee60d82fd187d00d6175887914de24b433181eb14de24b409180a7010e0bac01a803b049500d609180a7010e114433180c301920bac2c5804f004e47e43e9872d1dee17ac47c811b0045)))) (q (q (ReplayFast.packedGroup 6 0x26605381ab00fa026202bc0b707b2062c079846900de01f402b8099852e072405c4057831602dc1ec846900fa1cbc04280571ef202f400d8fd880af03cc05b806f07b2021401083d708d20624309814b031601f4397824301ba01642708a9f02f2026402b80f517fd0216042809b013f000409e4085817e02cc0c080b7031601e41eb806507b20314543809b000222d4079806f013e11a4231845d034203dc9728407016202ac1428281010a1b1c59b40ab810e007412180aa8163000499b409f8136000405980b707ae02fc0c0818b07b2031454380f3013e02c205fc0b707ae0f64062809b0002062c0798297143e02ee0e4806f017303643ad82a4816f061405280b380f217640b440a5803e061a020c11f01c200b408e80b30b7a1d9c0d38041014a02dc22a82bd036a013c27d40b78252033a059c48f0149010608e80a5091e0102052c0b3092a047402081a90c3200540b680a4816700542c5814c8063001c0188014815b18045ff40a5923e05cc2af40038842000a051c0c903ba03e204cc79120a502561a8812680cf019c0f7408b8e3e345c0968c0280d71e7492c83d9013101a66b5803d8522039a01ac0bd0279008e000858a802b008c0dc8001029a0052017c0c7022d00b6000811680471bfc00080690135001606e8001800a008400081230216001c01a803d0102008c5b9808b03ba0b0c0078223167e23745ab40238246000401a803d0102042c0bd833e800b000401a812300f20b0c06b80db005e02040858005005a008c19f403581ae12c2016c0d701b600bc040810b000a02540594001824601ac06d8697000a001c025850501ae00bc2578001005a038c348811900b6174c0d7807d093200d204ac33f2412028a034c04b0129001606b80050036037c07180a5249e02e403440a5800a02e40524005800a035c37f80bb014b006c06f80d7006b00d405b4005800a037c00d80d7015a036c06b82da80d701ac040400582460012051c0db0146041c19f4005800a006c06f807901b602942e9801700b5029600d80df00f2035c25740058c4a03440a1807500ee001c002819101b603fc0c780f90396032201ec0db01ae00ba011c107004500569328499002a1a44258803c814703fc0e880c88133476c45c408d8dc205a2024c4f302fd011e0248077008d0126025804901b9011e025804680cb031c0d2405f80de068a028c07708e101260c480c70b15011e59781a3019d004e0ac80671f71002e02886e316f218d402886e3044a2cbc37f805109d6138c371819d00261bec92c869f0016001c067400b81c62cbc090809102de002c0ce85c3029e2bbc08c80bf008e002402f85a101a60662023c0f100c9004e0718b2f0242024437f816f00a213ac37180eb0016067402482eb0df6496434f8013023202fc0ac81511efe44a4023904c80932cbc09080910dfe014427584e30dc603ac005819d0092001c080831d000e06fc29581e10119012692c814f00263d148a69145227a032c024406580ca08fc1148f30808f00a4023405181c605842ed87330dfe013c27b40418b2606a2005c1210122031c03980eb0016007c06e809b02fa05dc0cb93a902fe4d4c04d804b0242031c0ce805100824592028c1cd01350106028856d0081002e04c80dd01d60484063800a8133028c0e981830242031c00a809100e6029427a80990f2a06f2052c5d90221028e09080c7012206040c381410146008435f80a5007a176406080dd01d6002c47a83fb0dad030609080c701221cb435f801b004203741ed8469084226b2052c0a301d6048435f80c711aa058407184e30fb5028e09080c7012201cc04d409d81ba062427385dc8027030c00986d30eb2072c5ff402d8096030401780e3009600b400380a3027e174c04e80e100fa046c052848301c9046e00382e303620b6c0d7409d805e0b4c04e816907b60442051c04b01460612062c07d00ee0f6a060c007018a026a05ac1a70f9500be036804b00f200bc00f80b4805f054c0258079004200f4003802f025e03840ab80b902d606cc002817512f2046c24b801b0e1223d43ee88210e4e03944d680c10b261c2c1f9812505c2022c05241b3800e008438a801b053d05ae03b8157800e012c03c802f025e03360d3816a805f012c03c8021000e1cb40ba81590ab6054c025803d0e5a05d40ac80bb005e0694025872d02ea01e4066815301e303c406440cd827e25e2017c04b007a02ec396817500f20084003815707b203240788b73005e16cc46e82f90199055e025872d02ea04940d280c882a7012c0bd80788133054c0ab809882a7455c0a9916080272ec40e58b408007004c00141af9486000a0a5c14b000506ae0f88002807700ec00140f781ee000a0d4d3db000506968e0800283470c8c00141a19566000a0cfc6770005040e0818002833b33b400140318062000a077c0ef0005065e1a58002831b0f2c001418b934e000a0b0c1610005010e021800283132744001410d821a000a0bfd2d9000505ee48b800282e71f4c001416f984a000a0b5ce49000505a6610800282cb1cdc0014163988e000a0afcc9b0005055643c800282932234001413b99b2000a09ac9f7000504ce3da8002825727840014129a4be000a090d30d0005047e43d8002822b04d4001410f9212000a085c5550005041e4ea8002820b) (q (ReplayFast.packedGroup 5 0x1d7c084832b0e5e000c093807720a5002e0458012800f056c0094005827a000600280770016020400080a90059000619f808f000205fc00a804d001604dc000800701da005c03a817100560244396800b026e008c05181671e1d00ae00080e880470004082401d80060202009c02b2026008c78a801320f6010c83c801d09de41cc3cb907103a604dc44f8893252613a483a86cf0bee1e2c0c99083006e394c836402b8046004478a4023802641ec0219079007200d200ec043004641e2009c04320f200040098f15008641e4000858b02e2010c83c84ed20e6139c09b800300560114370868721023fac2d088990f2a231400e86fb20e2066c35d85c320d61e14116838d20d9011683a804320f20004023402b808641e4276907309ce41d401583a3008a42043f9868725263fb48414047a10617842e4891e8087159c06e40359e2a04e40008f1501f6016c00b80351f2d00f60d386248063038c0cf4021923e04cc2af400d81f60032009c4f30b15002e0008007002a010c18180150016024c00380170085002e00080310006004c0a0800b07b5004e0258001002a017498f400d818e0452001c17f0006012c0d280c7009e162a001c00d007a000c02381a702e601bc07381a502fe05548b580c700020084043853b027a020c2d98012808f0f5c01e8050800701dc001800d00f200f423883d70892043c08683f7026100f603b8007007a0e94388403d801a00f403c804707ae0292023c00d007a01e40018594807b05a4001922c803f001c16480a0803b1a5437e400d801a05a200dcf47017a005c7de400d808e006c0bf80010dfe03ec01e83d7030a0e6c0c3894b06e6000c006888f06c601ac039801d003e021c4f2807700ce04ac07e8fda808f000c42f401b82fe1b84982400380361bfc00d818b0006038402080eb0b26139c276807f17721d140af400383e6006c00183d9008e27c403b81950356037404e808709da0b9a023c01b00ee01a2001c01b011a006c37d86bb009206140a0822503160654039806b030e03cc1998113002e000c00f89e501fa019c7ed401f812e03e40e480fe8037006c02780470037006c04f817e8037021405b83a9003e037400d8054803f062c05b83d9010a020c02b8099003e451c39792f30a4e13440b2401f831602dc1ec80850106015c04c80f300ca3d1400f872f25e604ec0b284e100b101960c580b707b2021404180570132019405780f300de02f402c84e100fa1cbc00d8fba80fb038c070859300fa040c232845f01a902663a9806500ae02bc05b83d707b202140c580f30132119422f809b01760a5a04dc0e3029216b40bc8f810bbd) (ReplayFast.packedGroup 4 0xd4594400780020202002c01d00030004002814f002600440a28740800b00540058007001e0004077813b000a01c2005c00f000e4ca409a871101de0644000814f083e0f4c01f8325122a26d40fc820703ca0d92003c0030159000600780770002053c00380cd024d001e037800e8003003c0378007002e0d64000800f07a6018c3d6813500160034007401780c6058c0a7800f083e167c0038147002e21c4029810c802f001c0a78017001e107c2cf81470112000c008804d01fe1cb47ca8ef702ba3f12003c063019a003c20f814f000e007c2cf85710289007e0a7800f083e0f4c0a281910e22111c1c3801f0129001e0188006802b01840074011801e004409d80230027003c0b48077088e04d438880430fbe11c41c78014801f003c019818d0025003e00180ad001e00ce01c803716e9008e00180391651004e2fb804a8007004c0238081000606b4019402180460202009c06f004606b4024400580260012000c0010041006e00d8004804f009c002403380660012026c64b0009012e000891e80934ba40024047839e0012022c0bd0009010e00080a08073076c002403783ce001201ac1e1000900b60d3845513ce471c282402b800a038405485431a79002e2e1800a8047000402f401580060812009c01303b62e82009c1db172a))) (q (ReplayFast.packedGroup 2 0x1b400082bb0b2e010401d4001800600140088007001e0004153804b02da013c2f593c708aa02d42be82d52216006c7a3807b004a00a402291491f7a13b400c913f001208b43594011800e0dcc001400f800e009c001400d8006001401780fb000e2cbc0b6804a80170644001c003000a2f9c00080210006) (q (ReplayFast.packedGroup 1 0x2cbc0034001800a00040258775002200145b380351a110006002800d000e002c00193c7009617ac01580e9057a00b401e8043000a0044003804b02da) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38293 : (runProg 6 (evenMask 217) (s38293,get4 s38293 0) p38293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h56 h60 h64 h66 h80 h84 h103 h108 h120 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38293 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,Z7113,(R u1 Z8 1)⟩,⟨(R Z906 u2 2),Z4804,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u93 Z1493 93),Z5296,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6162,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩⟩,⟨⟨(R u66 Z291 66),Z3593,(R Z7396 u64 64),(R u66 Z291 66)⟩,⟨Z1122,Z4924,Z1122,Z1122⟩,⟨Z1733,Z5448,Z1733,Z1733⟩,⟨(R (R Z2487 u80 80) u108 108),Z6458,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z466,Z3861,Z7568,Z466⟩,⟨Z1222,(R (R (R Z5032 u56 56) u103 103) u120 120),Z1222,Z1222⟩,⟨(R u45 Z1873 45),(R (R Z5643 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6745,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4623 u103 103),(R Z7731 u64 64),(R (R Z613 u80 80) u108 108)⟩,⟨Z1389,Z5155,Z1389,Z1389⟩,⟨Z2067,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2067,Z2067⟩,⟨(R u127 Z3044 127),Z6876,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3418,Z7209,(R u66 (R u65 Z71 65) 66)⟩,⟨(R (R Z984 u81 81) u84 84),(R Z4841 u103 103),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u93 Z1528 93),(R Z5330 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z6237,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z3644,Z7504,(R (R (R Z349 u67 67) u69 69) u103 103)⟩,⟨Z1145,(R Z4945 u84 84),Z1145,Z1145⟩,⟨Z1772,(R Z5482 u103 103),Z1772,Z1772⟩,⟨(R u49 Z2523 49),Z6534,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u66 Z503 66),Z4015,Z7608,(R u66 Z503 66)⟩,⟨(R u29 Z1255 29),Z5064,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1949,Z5711,Z1949,Z1949⟩,⟨Z2777,Z6801,Z2777,Z2777⟩⟩,⟨⟨Z714,Z4739,(R Z7775 u64 64),Z714⟩,⟨Z1409,(R (R Z5188 u56 56) u120 120),Z1409,Z1409⟩,⟨(R u44 Z2150 44),Z5939,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3158,Z6950,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3495,Z7266,(R Z163 u2 2)⟩,⟨Z1002,(R Z4868 u103 103),Z1002,Z1002⟩,⟨(R u29 Z1567 29),(R Z5371 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2358 109),Z6354,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z366,Z3710,Z7522,Z366⟩,⟨Z1171,(R (R Z4975 u56 56) u120 120),Z1171,Z1171⟩,⟨(R u44 Z1823 44),Z5552,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2555 113),Z6610,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z548,Z4155,Z7654,Z548⟩,⟨Z1331,(R Z5086 u84 84),Z1331,Z1331⟩,⟨Z1972,Z5738,Z1972,Z1972⟩,⟨(R u49 Z2895 49),Z6823,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z773 u80 80),Z4758,(R Z7848 u64 64),(R Z773 u80 80)⟩,⟨(R u60 Z1426 60),Z5228,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2188 u108 108),Z6022,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3246 127),Z6984,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨Z257,Z3546,Z7314,Z257⟩,⟨Z1095,(R Z4905 u84 84),Z1095,Z1095⟩,⟨Z1641,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1641,Z1641⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6402,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z395,Z3800,Z7542,Z395⟩,⟨Z1196,Z5005,Z1196,Z1196⟩,⟨Z1845,Z5599,Z1845,Z1845⟩,⟨(R u113 Z2603 113),(R Z6698 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u44 Z575 44),(R Z4523 u103 103),Z7697,(R u44 Z575 44)⟩,⟨Z1354,Z5125,Z1354,Z1354⟩,⟨Z1999,Z5772,Z1999,Z1999⟩,⟨Z2979,(R Z6847 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z791 16),(R Z4784 u84 84),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5260 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R Z2239 u108 108),Z6094,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3326,Z7054,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,(R Z7151 u64 64),(R u1 Z15 1)⟩,⟨(R u66 Z929 66),(R (R Z4809 u56 56) u120 120),(R u66 Z929 66),(R u66 Z929 66)⟩,⟨Z1500,Z5305,Z1500,Z1500⟩,⟨(R u44 Z2264 44),Z6182,(R u44 Z2264 44),(R u44 Z2264 44)⟩⟩,⟨⟨Z300,Z3614,Z7491,Z300⟩,⟨Z1131,Z4928,Z1131,Z1131⟩,⟨(R Z1737 u2 2),(R (R Z5460 u56 56) u120 120),(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨(R u49 Z2493 49),Z6478,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z475,Z3874,Z7575,Z475⟩,⟨(R Z1227 u56 56),Z5040,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1925,(R (R Z5659 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u113 Z2713 113),Z6752,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z618,(R (R Z4659 u56 56) u120 120),Z7738,Z618⟩,⟨Z1393,Z5160,Z1393,Z1393⟩,⟨(R (R Z2077 u103 103) u120 120),Z5838,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6895,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,Z7215,(R u1 Z91 1)⟩,⟨Z990,Z4849,Z990,Z990⟩,⟨(R u93 Z1532 93),(R Z5335 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z6246,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z354,Z3651,Z7509,Z354⟩,⟨Z1149,Z4955,Z1149,Z1149⟩,⟨Z1789,Z5494,Z1789,Z1789⟩,⟨(R u49 Z2527 49),Z6554,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z512,(R (R Z4035 u56 56) u120 120),Z7624,Z512⟩,⟨(R (R Z1304 u73 73) u81 81),(R (R Z5069 u56 56) u120 120),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z1954,(R Z5717 u103 103),Z1954,Z1954⟩,⟨(R Z2782 u120 120),Z6806,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4743 u103 103),Z7803,(R Z721 u80 80)⟩,⟨Z1413,(R Z5197 u84 84),Z1413,Z1413⟩,⟨Z2161,Z5966,Z2161,Z2161⟩,⟨Z3183,Z6955,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R Z167 u2 2),Z3501,Z7278,(R Z167 u2 2)⟩,⟨Z1006,(R Z4877 u103 103),Z1006,Z1006⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5377 u84 84),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2362 109),Z6365,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u16 Z370 16),Z3735,Z7527,(R u16 Z370 16)⟩,⟨Z1177,Z4982,Z1177,Z1177⟩,⟨(R u44 Z1827 44),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2575,Z6658,Z2575,Z2575⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4203,Z7676,(R (R Z562 u67 67) u73 73)⟩,⟨Z1341,(R Z5094 u103 103),Z1341,Z1341⟩,⟨Z1976,Z5745,Z1976,Z1976⟩,⟨(R u113 Z2928 113),(R Z6828 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4764 u56 56) u120 120),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1430,Z5235,Z1430,Z1430⟩,⟨(R u44 Z2197 44),Z6038,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6989,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z267,Z3563,Z7318,Z267⟩,⟨Z1102,Z4910,Z1102,Z1102⟩,⟨Z1650,Z5420,Z1650,Z1650⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6414,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z402,Z3816,Z7552,Z402⟩,⟨Z1200,Z5010,Z1200,Z1200⟩,⟨Z1851,(R (R Z5604 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u113 Z2613 113),Z6713,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z579,Z4547,Z7708,Z579⟩,⟨Z1358,Z5138,Z1358,Z1358⟩,⟨Z2031,(R (R Z5784 u56 56) u120 120),Z2031,Z2031⟩,⟨(R Z2993 u124 124),Z6852,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4789 u84 84),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1472 29),Z5266,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u44 Z2244 44),Z6114,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3333,Z7085,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3386,Z7174,(R u66 (R u65 Z63 65) 66)⟩,⟨Z945,(R Z4818 u103 103),Z945,Z945⟩,⟨(R u29 Z1504 29),(R Z5316 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2313 109),Z6194,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z320,Z3620,Z7496,Z320⟩,⟨Z1135,Z4932,Z1135,Z1135⟩,⟨(R u66 Z1754 66),(R (R Z5469 u56 56) u120 120),(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u113 Z2506 113),Z6494,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z485 u2 2),Z3878,Z7583,(R Z485 u2 2)⟩,⟨Z1241,(R (R Z5047 u56 56) u120 120),Z1241,Z1241⟩,⟨Z1936,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1936,Z1936⟩,⟨(R u113 Z2726 113),Z6760,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4695 u56 56) u120 120),Z7746,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1400,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1400,Z1400⟩,⟨(R u45 Z2084 45),(R (R Z5848 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6911,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3463,Z7232,(R u1 Z101 1)⟩,⟨Z994,Z4854,Z994,Z994⟩,⟨(R u93 Z1536 93),(R Z5345 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2334 45),Z6274,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u16 Z358 16),Z3680,Z7513,(R u16 Z358 16)⟩,⟨Z1156,Z4960,Z1156,Z1156⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z5517 u56 56) u120 120),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R u49 Z2531 49),Z6570,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z522,Z4079,Z7634,Z522⟩,⟨Z1318,(R Z5077 u84 84),Z1318,Z1318⟩,⟨Z1962,(R Z5726 u103 103),Z1962,Z1962⟩,⟨Z2787,Z6813,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4747 u56 56) u120 120),Z7810,(R u16 Z732 16)⟩,⟨(R u60 Z1417 60),(R Z5206 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2180,Z5986,Z2180,Z2180⟩,⟨Z3198,Z6965,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z185,Z3512,(R Z7286 u64 64),Z185⟩,⟨Z1013,(R (R Z4885 u56 56) u120 120),Z1013,Z1013⟩,⟨(R u93 Z1593 93),(R (R (R Z5386 u56 56) u84 84) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2381,Z6370,Z2381,Z2381⟩⟩,⟨⟨Z380,Z3741,Z7533,Z380⟩,⟨Z1181,Z4989,Z1181,Z1181⟩,⟨Z1831,(R (R Z5568 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u49 Z2579 49),Z6674,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4239 u56 56) u120 120),(R Z7681 u64 64),(R u16 Z566 16)⟩,⟨Z1345,Z5104,Z1345,Z1345⟩,⟨Z1983,Z5755,Z1983,Z1983⟩,⟨(R Z2942 u125 125),Z6833,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u16 Z783 16),Z4772,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1434,Z5240,Z1434,Z1434⟩,⟨Z2229,Z6058,Z2229,Z2229⟩,⟨(R u127 Z3300 127),Z7010,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R Z273 u2 2),Z3569,(R Z7352 u64 64),(R Z273 u2 2)⟩,⟨Z1111,Z4914,Z1111,Z1111⟩,⟨(R Z1657 u80 80),(R (R Z5427 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6434,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨(R u1 Z414 1),Z3823,(R Z7556 u64 64),(R u1 Z414 1)⟩,⟨Z1204,(R (R Z5017 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1860,(R (R Z5613 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z6720,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4583,Z7719,(R u44 (R u16 Z583 16) 44)⟩,⟨Z1369,Z5142,Z1369,Z1369⟩,⟨Z2041,Z5800,Z2041,Z2041⟩,⟨(R Z2998 u124 124),Z6859,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z799 16),(R Z4793 u84 84),(R u16 Z799 16),(R u16 Z799 16)⟩,⟨(R u29 Z1483 29),Z5280,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6130,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3341,Z7090,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3410,Z7204,(R u66 (R u65 Z67 65) 66)⟩,⟨Z960,Z4831,Z960,Z960⟩,⟨(R u29 Z1508 29),(R Z5320 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),Z6214,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z325,Z3637,(R Z7500 u64 64),Z325⟩,⟨Z1141,(R Z4938 u84 84),Z1141,Z1141⟩,⟨(R Z1759 u97 97),Z5475,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2512 113),Z6514,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u66 Z499 66),Z3983,(R Z7587 u64 64),(R u66 Z499 66)⟩,⟨(R Z1251 u120 120),Z5059,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1945,(R (R Z5698 u56 56) u120 120),Z1945,Z1945⟩,⟨Z2754,Z6794,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z686 16),(R Z4735 u84 84),Z7760,(R u16 Z686 16)⟩,⟨Z1404,Z5178,Z1404,Z1404⟩,⟨Z2136,Z5883,Z2136,Z2136⟩,⟨(R (R u60 Z3074 60) u64 64),Z6946,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3488,Z7251,Z141⟩,⟨Z998,(R Z4860 u103 103),Z998,Z998⟩,⟨(R u29 Z1555 29),(R Z5366 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2338 45),(R Z6290 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u16 Z362 16),Z3690,Z7518,(R u16 Z362 16)⟩,⟨Z1165,Z4968,Z1165,Z1165⟩,⟨Z1819,(R (R Z5538 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2551 113),Z6590,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z536,Z4099,Z7641,Z536⟩,⟨Z1327,(R Z5081 u84 84),Z1327,Z1327⟩,⟨Z1968,Z5732,Z1968,Z1968⟩,⟨(R u127 Z2828 127),Z6818,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z750,Z4753,Z7843,Z750⟩,⟨(R u60 Z1422 60),Z5216,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2184 u108 108),Z6006,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3209 u125 125),Z6977,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3531,Z7309,(R u1 Z207 1)⟩,⟨(R u93 Z1070 93),(R (R Z4894 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u16 Z1623 16),(R Z5398 u84 84),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2393 45),Z6386,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z386,Z3767,Z7537,Z386⟩,⟨Z1190,(R (R Z4998 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u44 Z1835 44),(R (R Z5582 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2589 49),Z6683,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z571 16),Z4443,Z7691,(R u16 Z571 16)⟩,⟨Z1349,Z5116,Z1349,Z1349⟩,⟨Z1989,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1989,Z1989⟩,⟨(R u60 Z2958 60),Z6839,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4776 u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1451,Z5251,Z1451,Z1451⟩,⟨Z2235,Z6078,Z2235,Z2235⟩,⟨Z3318,Z7024,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z287,Z3577,(R Z7376 u64 64),Z287⟩,⟨Z1118,Z4919,Z1118,Z1118⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5434,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6449,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z429,Z3837,(R Z7560 u64 64),Z429⟩,⟨Z1212,(R (R Z5025 u56 56) u120 120),Z1212,Z1212⟩,⟨Z1867,Z5632,Z1867,Z1867⟩,⟨(R (R Z2675 u120 120) u124 124),Z6727,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z594,Z4599,Z7724,Z594⟩,⟨Z1383,(R Z5149 u103 103),Z1383,Z1383⟩,⟨(R Z2053 u56 56),Z5809,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u127 Z3037 127),Z6871,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4800,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1487 93),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2253 44),Z6150,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3355,(R Z7094 u64 64),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3375,Z7115,(R u1 Z9 1)⟩,⟨(R Z907 u2 2),(R Z4805 u103 103),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R u93 Z1494 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z6166 u64 64),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩⟩,⟨⟨(R u66 Z292 66),Z3594,(R Z7397 u64 64),(R u66 Z292 66)⟩,⟨Z1124,Z4925,Z1124,Z1124⟩,⟨(R Z1734 u2 2),(R (R Z5450 u56 56) u120 120),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u49 Z2490 49),Z6462,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z469,Z3866,Z7570,Z469⟩,⟨(R Z1224 u56 56),Z5036,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u109 Z1905 109),Z5645,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,(R Z6747 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4625 u103 103),Z7735,(R (R Z614 u80 80) u108 108)⟩,⟨Z1390,(R Z5157 u103 103),Z1390,Z1390⟩,⟨Z2069,(R (R (R Z5828 u56 56) u103 103) u120 120),Z2069,Z2069⟩,⟨Z3045,Z6887,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),Z3422,Z7211,(R u66 Z87 66)⟩,⟨(R (R (R Z985 u67 67) u81 81) u84 84),Z4843,(R (R (R Z985 u67 67) u81 81) u84 84),(R (R (R Z985 u67 67) u81 81) u84 84)⟩,⟨(R u93 Z1529 93),(R Z5331 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2326 109),Z6238,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3645,Z7506,(R (R Z350 u69 69) u103 103)⟩,⟨Z1146,(R Z4946 u84 84),Z1146,Z1146⟩,⟨Z1786,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1786,Z1786⟩,⟨(R u49 Z2524 49),Z6538,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z504,(R Z4019 u103 103),Z7618,Z504⟩,⟨(R u29 Z1260 29),(R Z5065 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1950,Z5712,Z1950,Z1950⟩,⟨Z2779,Z6802,Z2779,Z2779⟩⟩,⟨⟨(R Z718 u80 80),Z4740,Z7782,(R Z718 u80 80)⟩,⟨Z1410,(R Z5193 u84 84),Z1410,Z1410⟩,⟨(R u44 Z2151 44),Z5954,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3180 u64 64),Z6951,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3496,Z7267,(R Z164 u2 2)⟩,⟨Z1003,Z4869,Z1003,Z1003⟩,⟨(R u93 Z1580 93),(R Z5373 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2359 109),Z6355,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u16 Z367 16),Z3726,Z7523,(R u16 Z367 16)⟩,⟨Z1172,Z4979,Z1172,Z1172⟩,⟨Z1824,(R (R Z5555 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2556 113),Z6614,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z557,(R Z4159 u103 103),Z7661,Z557⟩,⟨Z1333,Z5088,Z1333,Z1333⟩,⟨Z1973,(R (R Z5739 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2916,Z6824,Z2916,Z2916⟩⟩,⟨⟨(R Z774 u80 80),Z4759,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1427,Z5229,Z1427,Z1427⟩,⟨Z2189,(R Z6026 u64 64),Z2189,Z2189⟩,⟨(R u127 (R Z3258 u125 125) 127),Z6986,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z261,Z3547,Z7315,Z261⟩,⟨Z1096,Z4906,Z1096,Z1096⟩,⟨Z1643,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1643,Z1643⟩,⟨(R u109 Z2412 109),Z6405,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z398,Z3810,Z7543,Z398⟩,⟨Z1197,Z5006,Z1197,Z1197⟩,⟨Z1847,(R Z5600 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z6702,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z576 16),Z4527,Z7699,(R u16 Z576 16)⟩,⟨Z1355,Z5132,Z1355,Z1355⟩,⟨Z2000,Z5774,Z2000,Z2000⟩,⟨Z2990,Z6848,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z792 16),(R Z4785 u84 84),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5261,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2240 u108 108),(R Z6098 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3327,Z7082,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R Z7162 u64 64),(R u1 Z16 1)⟩,⟨(R (R Z931 u81 81) u84 84),Z4811,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u29 Z1501 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),Z6186,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z308,Z3615,Z7492,Z308⟩,⟨Z1132,(R Z4929 u103 103),Z1132,Z1132⟩,⟨Z1749,Z5462,Z1749,Z1749⟩,⟨(R u49 Z2494 49),Z6482,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z478,Z3875,Z7576,Z478⟩,⟨Z1229,Z5042,Z1229,Z1229⟩,⟨Z1930,Z5661,Z1930,Z1930⟩,⟨(R u113 Z2714 113),Z6753,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4679 u56 56) u120 120),(R Z7740 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1394,(R (R Z5161 u56 56) u120 120),Z1394,Z1394⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5839 u56 56) u120 120),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6896,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,Z7221,(R u1 Z92 1)⟩,⟨Z991,Z4850,Z991,Z991⟩,⟨(R u93 Z1533 93),(R (R (R Z5336 u56 56) u84 84) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z6254,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u16 Z355 16),Z3671,Z7510,(R u16 Z355 16)⟩,⟨Z1151,Z4956,Z1151,Z1151⟩,⟨Z1799,(R (R Z5495 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u49 Z2528 49),Z6558,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z513,Z4043,Z7625,Z513⟩,⟨Z1307,Z5071,Z1307,Z1307⟩,⟨Z1956,Z5719,Z1956,Z1956⟩,⟨(R Z2783 u120 120),Z6807,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z722,Z4744,Z7804,Z722⟩,⟨Z1414,(R Z5201 u84 84),Z1414,Z1414⟩,⟨Z2170,Z5974,Z2170,Z2170⟩,⟨Z3195,Z6957,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3505,Z7279,(R u66 Z178 66)⟩,⟨Z1007,(R Z4878 u103 103),Z1007,Z1007⟩,⟨(R u93 Z1590 93),(R (R (R Z5378 u56 56) u84 84) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),Z6366,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u16 Z371 16),Z3737,Z7528,(R u16 Z371 16)⟩,⟨Z1178,Z4984,Z1178,Z1178⟩,⟨Z1828,(R Z5564 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z6662,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z563 u67 67),Z4211,(R Z7677 u64 64),(R Z563 u67 67)⟩,⟨Z1342,Z5096,Z1342,Z1342⟩,⟨Z1978,(R (R Z5748 u56 56) u120 120),Z1978,Z1978⟩,⟨(R u113 Z2933 113),Z6829,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4768 u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u60 Z1431 60),Z5236,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u44 Z2198 44),Z6046,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6995,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3564,(R Z7319 u64 64),(R Z268 u2 2)⟩,⟨Z1105,Z4911,Z1105,Z1105⟩,⟨(R Z1653 u80 80),Z5421,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2435,Z6418,Z2435,Z2435⟩⟩,⟨⟨(R Z404 u80 80),Z3817,Z7553,(R Z404 u80 80)⟩,⟨Z1201,Z5012,Z1201,Z1201⟩,⟨Z1854,Z5606,Z1854,Z1854⟩,⟨(R u113 Z2614 113),Z6714,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u44 Z580 44),Z4553,Z7709,(R u44 Z580 44)⟩,⟨Z1359,Z5139,Z1359,Z1359⟩,⟨Z2032,(R (R (R Z5792 u56 56) u103 103) u120 120),Z2032,Z2032⟩,⟨(R Z2994 u124 124),(R Z6855 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4790 u84 84),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1473 29),Z5272,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6118,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3335,Z7086,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3388,(R Z7187 u64 64),(R u66 (R u65 Z64 65) 66)⟩,⟨Z957,Z4819,Z957,Z957⟩,⟨(R u29 Z1505 29),(R Z5317 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),Z6198,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z321,Z3632,Z7497,Z321⟩,⟨Z1136,(R (R Z4933 u56 56) u120 120),Z1136,Z1136⟩,⟨Z1755,Z5471,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z6498,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u66 Z496 66),Z3879,Z7584,(R u66 Z496 66)⟩,⟨(R Z1248 u84 84),(R (R Z5052 u56 56) u120 120),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1937,Z5688,Z1937,Z1937⟩,⟨(R Z2731 u125 125),Z6775,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z671,(R (R Z4715 u56 56) u120 120),Z7754,Z671⟩,⟨Z1401,Z5173,Z1401,Z1401⟩,⟨(R u109 Z2110 109),(R (R Z5853 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3067 60),Z6918,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3469,Z7236,(R u1 Z102 1)⟩,⟨Z995,(R (R Z4855 u56 56) u120 120),Z995,Z995⟩,⟨Z1552,(R Z5347 u84 84),Z1552,Z1552⟩,⟨(R u45 Z2335 45),Z6278,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z359,Z3682,Z7514,Z359⟩,⟨Z1158,Z4961,Z1158,Z1158⟩,⟨(R (R Z1815 u67 67) u97 97),Z5526,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u49 Z2532 49),Z6578,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z531,Z4083,Z7637,Z531⟩,⟨Z1321,(R Z5078 u84 84),Z1321,Z1321⟩,⟨Z1963,(R Z5727 u103 103),Z1963,Z1963⟩,⟨(R (R Z2808 u56 56) u63 63),Z6814,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u16 Z733 16),Z4749,Z7835,(R u16 Z733 16)⟩,⟨Z1418,Z5208,Z1418,Z1418⟩,⟨Z2181,Z5990,Z2181,Z2181⟩,⟨(R Z3206 u125 125),Z6971,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z3527,(R Z7291 u64 64),(R (R Z192 u67 67) u84 84)⟩,⟨Z1015,Z4887,Z1015,Z1015⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5391 u84 84) u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2382,Z6371,Z2382,Z2382⟩⟩,⟨⟨Z382,Z3756,Z7534,Z382⟩,⟨Z1182,Z4991,Z1182,Z1182⟩,⟨(R u44 Z1832 44),(R (R Z5573 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2586 49),Z6678,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z567,Z4333,(R Z7687 u64 64),Z567⟩,⟨Z1346,(R Z5107 u103 103),Z1346,Z1346⟩,⟨Z1984,(R (R Z5757 u56 56) u120 120),Z1984,Z1984⟩,⟨Z2946,Z6834,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z784 16),Z4773,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1440,Z5242,Z1440,Z1440⟩,⟨Z2230,Z6062,Z2230,Z2230⟩,⟨Z3306,Z7011,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3572,(R Z7361 u64 64),(R u66 Z284 66)⟩,⟨Z1114,Z4915,Z1114,Z1114⟩,⟨(R Z1658 u80 80),Z5429,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2469,Z6438,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z415 1),Z3824,Z7557,(R u1 Z415 1)⟩,⟨Z1206,Z5019,Z1206,Z1206⟩,⟨Z1863,Z5615,Z1863,Z1863⟩,⟨Z2628,Z6723,Z2628,Z2628⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z4589 u103 103),Z7720,(R u44 (R u16 Z584 16) 44)⟩,⟨Z1380,Z5143,Z1380,Z1380⟩,⟨Z2045,Z5802,Z2045,Z2045⟩,⟨Z2999,(R Z6862 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z802 16),(R Z4794 u84 84),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u93 Z1484 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2249 44),Z6134,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3351,Z7091,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3412,Z7205,(R u66 (R u65 Z68 65) 66)⟩,⟨Z962,Z4833,Z962,Z962⟩,⟨(R u29 Z1509 29),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2319 109),Z6218,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z334,Z3639,Z7501,Z334⟩,⟨Z1142,(R Z4939 u84 84),Z1142,Z1142⟩,⟨Z1765,Z5476,Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z6518,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u66 Z500 66),Z3991,Z7591,(R u66 Z500 66)⟩,⟨(R (R Z1252 u84 84) u120 120),Z5060,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1946,Z5700,Z1946,Z1946⟩,⟨(R Z2757 u56 56),Z6795,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z688,Z4736,Z7761,Z688⟩,⟨Z1406,(R (R Z5179 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u44 Z2138 44),Z5899,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6947,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z147,Z3489,Z7253,Z147⟩,⟨Z999,Z4861,Z999,Z999⟩,⟨(R u29 Z1556 29),(R Z5367 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2339 45),Z6350,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z363,Z3691,Z7519,Z363⟩,⟨Z1167,Z4972,Z1167,Z1167⟩,⟨(R u44 Z1820 44),Z5540,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2552 113),Z6594,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z537,(R (R Z4107 u56 56) u120 120),(R Z7642 u64 64),Z537⟩,⟨Z1328,(R Z5082 u84 84),Z1328,Z1328⟩,⟨Z1969,Z5733,Z1969,Z1969⟩,⟨(R u127 Z2831 127),Z6819,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z768,Z4754,Z7844,Z768⟩,⟨(R u60 Z1423 60),Z5217,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2185 u108 108),Z6010,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3242 127),Z6979,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨Z247,Z3536,Z7310,Z247⟩,⟨(R u93 Z1077 93),Z4896,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1628 u64 64),(R (R (R Z5399 u56 56) u84 84) u120 120),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2395 45),Z6390,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z389,Z3793,(R Z7538 u64 64),Z389⟩,⟨Z1192,Z5002,Z1192,Z1192⟩,⟨(R u44 Z1836 44),Z5587,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2590 49),(R Z6686 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4455 u56 56) u120 120),Z7692,(R u44 (R u16 Z572 16) 44)⟩,⟨Z1350,Z5120,Z1350,Z1350⟩,⟨Z1994,Z5768,Z1994,Z1994⟩,⟨(R u60 Z2959 60),Z6840,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z788 16),Z4777,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5254 u56 56) u120 120),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2236 u108 108),Z6082,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3319,Z7028,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z288,Z3585,(R Z7387 u64 64),Z288⟩,⟨Z1119,(R Z4921 u84 84),Z1119,Z1119⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5436,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6450,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z459,Z3854,Z7562,Z459⟩,⟨Z1213,Z5027,Z1213,Z1213⟩,⟨(R Z1868 u108 108),Z5633,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6740,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z599,(R (R Z4605 u56 56) u120 120),Z7725,Z599⟩,⟨Z1384,Z5150,Z1384,Z1384⟩,⟨(R Z2054 u56 56),(R (R Z5812 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u127 Z3038 127),Z6872,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z883,Z4801,Z883,Z883⟩,⟨(R u93 Z1489 93),Z5292,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6154,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3357,Z7104,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3376,(R Z7127 u64 64),(R u1 Z11 1)⟩,⟨(R Z908 u2 2),Z4806,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u93 Z1496 93),Z5301,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6170,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩⟩,⟨⟨Z293,Z3595,Z7489,Z293⟩,⟨Z1125,Z4926,Z1125,Z1125⟩,⟨(R Z1735 u2 2),Z5458,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u49 Z2491 49),Z6470,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z471,Z3868,Z7572,Z471⟩,⟨(R Z1225 u56 56),Z5037,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R Z5648 u56 56) u120 120),(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨(R u49 Z2682 49),Z6748,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z4635 u56 56) u103 103) u120 120),Z7736,(R (R Z616 u80 80) u108 108)⟩,⟨Z1391,Z5158,Z1391,Z1391⟩,⟨Z2071,(R Z5830 u103 103),Z2071,Z2071⟩,⟨(R Z3049 u124 124),Z6890,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3427,Z7213,(R u1 Z89 1)⟩,⟨(R (R (R Z986 u67 67) u81 81) u84 84),Z4844,(R (R (R Z986 u67 67) u81 81) u84 84),(R (R (R Z986 u67 67) u81 81) u84 84)⟩,⟨(R u93 Z1530 93),(R (R Z5332 u84 84) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6239,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z3647,Z7507,(R (R (R Z352 u67 67) u69 69) u103 103)⟩,⟨Z1147,(R Z4947 u84 84),Z1147,Z1147⟩,⟨Z1787,Z5488,Z1787,Z1787⟩,⟨(R u49 Z2525 49),Z6546,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u66 Z505 66),Z4023,Z7620,(R u66 Z505 66)⟩,⟨(R u93 Z1281 93),Z5066,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1951,(R (R Z5713 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2780,Z6803,Z2780,Z2780⟩⟩,⟨⟨(R Z719 u80 80),Z4741,Z7783,(R Z719 u80 80)⟩,⟨Z1411,(R Z5194 u84 84),Z1411,Z1411⟩,⟨(R u44 Z2152 44),Z5958,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3181 u64 64),Z6953,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3498,Z7268,(R Z165 u2 2)⟩,⟨Z1004,Z4870,Z1004,Z1004⟩,⟨(R u93 Z1581 93),(R (R Z5374 u84 84) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2360 109),Z6358,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u16 Z368 16),Z3729,Z7525,(R u16 Z368 16)⟩,⟨Z1173,Z4980,Z1173,Z1173⟩,⟨Z1825,(R Z5560 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2557 113),Z6618,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z4175 u56 56) u120 120),Z7664,(R (R Z559 u67 67) u73 73)⟩,⟨Z1336,Z5089,Z1336,Z1336⟩,⟨Z1974,Z5741,Z1974,Z1974⟩,⟨(R u113 Z2921 113),Z6826,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z776,(R Z4760 u103 103),Z776,Z776⟩,⟨(R u60 Z1428 60),Z5230,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u44 Z2191 44),Z6030,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6987,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z262,Z3550,Z7316,Z262⟩,⟨Z1099,Z4907,Z1099,Z1099⟩,⟨Z1645,(R Z5410 u84 84),Z1645,Z1645⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6406,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z400 u80 80),Z3811,Z7544,(R Z400 u80 80)⟩,⟨Z1198,Z5007,Z1198,Z1198⟩,⟨Z1848,Z5601,Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R Z6706 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z577 16),Z4531,Z7706,(R u16 Z577 16)⟩,⟨Z1356,Z5133,Z1356,Z1356⟩,⟨Z2001,(R (R Z5775 u56 56) u120 120),Z2001,Z2001⟩,⟨Z2991,Z6850,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z793 16),(R Z4786 u84 84),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1470 29),Z5263,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z6102,Z2241,Z2241⟩,⟨Z3328,Z7083,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3384,Z7164,(R (R u1 Z18 1) u2 2)⟩,⟨Z936,Z4815,Z936,Z936⟩,⟨(R u29 Z1502 29),(R Z5313 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2301 45),Z6190,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z309,Z3616,Z7493,Z309⟩,⟨Z1133,Z4930,Z1133,Z1133⟩,⟨(R u66 Z1751 66),Z5464,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u49 Z2497 49),Z6486,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z481 u2 2),Z3876,(R Z7577 u64 64),(R Z481 u2 2)⟩,⟨Z1230,(R (R Z5043 u56 56) u120 120),Z1230,Z1230⟩,⟨Z1931,(R (R Z5668 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z6758,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4687,Z7742,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1395,Z5163,Z1395,Z1395⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z5843 u56 56) u120 120),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u60 Z3061 60),(R Z6900 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3458,Z7227,(R u1 Z99 1)⟩,⟨Z992,(R Z4851 u103 103),Z992,Z992⟩,⟨(R u93 Z1534 93),(R Z5341 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2332 45),Z6258,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z356,Z3675,(R Z7511 u64 64),Z356⟩,⟨Z1154,Z4957,Z1154,Z1154⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5499 u56 56) u120 120),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2529 49),Z6562,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z518,Z4063,(R Z7626 u64 64),Z518⟩,⟨Z1309,(R Z5073 u84 84),Z1309,Z1309⟩,⟨Z1957,(R (R Z5721 u56 56) u120 120),Z1957,Z1957⟩,⟨(R Z2784 u120 120),Z6810,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z724,Z4745,Z7805,Z724⟩,⟨Z1415,(R Z5203 u84 84),Z1415,Z1415⟩,⟨Z2171,Z5978,Z2171,Z2171⟩,⟨Z3196,(R Z6958 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3506,Z7284,(R u66 Z180 66)⟩,⟨Z1008,(R (R (R Z4879 u56 56) u103 103) u120 120),Z1008,Z1008⟩,⟨(R u93 Z1591 93),(R (R Z5382 u84 84) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2364 109),Z6367,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z372,Z3738,Z7529,Z372⟩,⟨Z1179,Z4985,Z1179,Z1179⟩,⟨(R u44 Z1829 44),Z5566,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2577 49),Z6666,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4219,Z7679,(R (R Z564 u67 67) u73 73)⟩,⟨Z1343,Z5097,Z1343,Z1343⟩,⟨Z1981,(R Z5753 u103 103),Z1981,Z1981⟩,⟨(R u113 Z2934 113),Z6830,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z781 16),Z4770,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u60 Z1432 60),Z5238,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u44 Z2199 44),Z6050,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u127 Z3293 127),Z6999,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3566,(R Z7331 u64 64),(R Z269 u2 2)⟩,⟨Z1107,Z4912,Z1107,Z1107⟩,⟨(R Z1655 u80 80),Z5422,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6426,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨(R Z405 u80 80),Z3818,Z7554,(R Z405 u80 80)⟩,⟨Z1202,(R Z5013 u103 103),Z1202,Z1202⟩,⟨Z1856,Z5608,Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z6718,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u44 Z581 44),Z4563,Z7710,(R u44 Z581 44)⟩,⟨Z1360,(R Z5140 u103 103),Z1360,Z1360⟩,⟨Z2034,Z5797,Z2034,Z2034⟩,⟨(R Z2995 u124 124),Z6857,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4791 u84 84) u103 103),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1474 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2246 44),Z6122,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3337,Z7087,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3390,Z7202,(R u66 (R u65 Z65 65) 66)⟩,⟨Z958,(R (R Z4822 u56 56) u120 120),Z958,Z958⟩,⟨(R u29 Z1506 29),(R Z5318 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),Z6202,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z322,Z3633,Z7498,Z322⟩,⟨Z1137,Z4935,Z1137,Z1137⟩,⟨(R u66 Z1756 66),(R Z5473 u103 103),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u113 Z2508 113),Z6502,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z497,Z3881,Z7585,Z497⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5057 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1940,(R (R Z5689 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2734,(R Z6778 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z682 16),Z4733,Z7755,(R u16 Z682 16)⟩,⟨Z1402,(R (R Z5174 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u109 Z2115 109),(R (R Z5858 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6927,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3471,Z7243,(R u1 Z103 1)⟩,⟨Z996,Z4857,Z996,Z996⟩,⟨Z1553,(R Z5350 u84 84),Z1553,Z1553⟩,⟨(R u45 Z2336 45),Z6282,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z360,Z3684,Z7516,Z360⟩,⟨Z1160,(R (R Z4962 u56 56) u120 120),Z1160,Z1160⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5527,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u113 Z2549 113),Z6582,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z533,Z4087,Z7638,Z533⟩,⟨Z1322,(R Z5079 u84 84),Z1322,Z1322⟩,⟨Z1966,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1966,Z1966⟩,⟨(R (R Z2809 u56 56) u63 63),Z6815,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z741,Z4751,(R Z7839 u64 64),Z741⟩,⟨(R u60 Z1420 60),Z5209,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2182,Z5994,Z2182,Z2182⟩,⟨(R Z3207 u125 125),Z6974,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3528,Z7307,(R u1 Z195 1)⟩,⟨Z1042,Z4889,Z1042,Z1042⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5392 u84 84) u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2384 45),Z6378,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z383,Z3763,Z7535,Z383⟩,⟨Z1184,Z4993,Z1184,Z1184⟩,⟨(R u44 Z1833 44),(R (R Z5577 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2587 49),Z6681,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u44 Z569 44),Z4343,Z7688,(R u44 Z569 44)⟩,⟨Z1347,Z5110,Z1347,Z1347⟩,⟨Z1986,(R Z5762 u103 103),Z1986,Z1986⟩,⟨(R u60 Z2947 60),Z6835,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u16 Z785 16),Z4774,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1442,(R (R Z5243 u56 56) u120 120),Z1442,Z1442⟩,⟨Z2231,Z6066,Z2231,Z2231⟩,⟨(R (R Z3316 u120 120) u124 124),Z7014,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3574,(R Z7369 u64 64),(R u66 Z285 66)⟩,⟨Z1116,Z4916,Z1116,Z1116⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5432,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2475,Z6442,Z2475,Z2475⟩⟩,⟨⟨(R u1 Z420 1),Z3825,Z7558,(R u1 Z420 1)⟩,⟨Z1207,Z5022,Z1207,Z1207⟩,⟨(R Z1865 u108 108),(R (R Z5621 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u60 Z2648 60),Z6725,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4591 u103 103),Z7721,(R u44 Z585 44)⟩,⟨Z1381,(R (R Z5144 u56 56) u120 120),Z1381,Z1381⟩,⟨(R Z2051 u56 56),(R (R Z5803 u56 56) u120 120),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u60 Z3009 60),Z6869,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z803 16),(R (R (R Z4795 u56 56) u84 84) u120 120),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u93 Z1485 93),(R Z5286 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6138,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3352,Z7092,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3413,Z7206,(R u66 (R u65 Z69 65) 66)⟩,⟨Z980,(R (R Z4834 u56 56) u120 120),Z980,Z980⟩,⟨(R u29 Z1510 29),(R Z5327 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2321 109),Z6226,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3641,Z7502,(R (R Z347 u67 67) u69 69)⟩,⟨Z1143,(R Z4941 u84 84),Z1143,Z1143⟩,⟨Z1770,(R (R Z5477 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6522,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z501,Z4007,Z7599,Z501⟩,⟨(R (R Z1253 u84 84) u120 120),Z5062,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1947,(R (R Z5703 u56 56) u120 120),Z1947,Z1947⟩,⟨Z2769,Z6798,Z2769,Z2769⟩⟩,⟨⟨Z689,Z4737,Z7770,Z689⟩,⟨Z1407,(R (R Z5183 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2145,Z5907,Z2145,Z2145⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6948,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨Z161,Z3491,Z7259,Z161⟩,⟨Z1000,Z4863,Z1000,Z1000⟩,⟨(R u29 Z1564 29),(R Z5368 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z6351,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u16 Z364 16),Z3696,Z7520,(R u16 Z364 16)⟩,⟨Z1169,Z4973,Z1169,Z1169⟩,⟨Z1821,(R (R Z5547 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2553 113),(R Z6598 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z544,Z4115,Z7649,Z544⟩,⟨Z1329,(R Z5083 u84 84),Z1329,Z1329⟩,⟨Z1970,(R (R Z5734 u56 56) u120 120),Z1970,Z1970⟩,⟨(R (R Z2836 u103 103) u120 120),Z6820,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z771 u80 80),Z4755,Z7846,(R Z771 u80 80)⟩,⟨Z1424,(R (R Z5218 u56 56) u120 120),Z1424,Z1424⟩,⟨(R Z2186 u108 108),Z6014,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3244 127),Z6980,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨Z255,Z3540,Z7311,Z255⟩,⟨(R u93 Z1083 93),(R (R Z4899 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1637,(R Z5401 u84 84),Z1637,Z1637⟩,⟨(R u45 Z2397 45),Z6394,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z391,Z3794,Z7540,Z391⟩,⟨Z1193,Z5003,Z1193,Z1193⟩,⟨Z1837,Z5593,Z1837,Z1837⟩,⟨(R u49 Z2591 49),Z6690,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z573,Z4515,Z7693,Z573⟩,⟨Z1352,Z5122,Z1352,Z1352⟩,⟨Z1996,Z5769,Z1996,Z1996⟩,⟨(R u60 Z2962 60),Z6842,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z789 16),Z4779,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1462 u124 124),Z5258,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2237 u108 108),Z6086,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3320,Z7029,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z289,Z3589,Z7390,Z289⟩,⟨Z1120,Z4922,Z1120,Z1120⟩,⟨Z1712,Z5437,Z1712,Z1712⟩,⟨(R Z2485 u80 80),Z6451,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z460,Z3856,Z7564,Z460⟩,⟨Z1215,(R Z5030 u103 103),Z1215,Z1215⟩,⟨(R Z1869 u108 108),(R (R Z5634 u56 56) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6742,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z605,(R (R Z4607 u56 56) u120 120),(R Z7726 u64 64),Z605⟩,⟨Z1385,Z5152,Z1385,Z1385⟩,⟨(R Z2055 u56 56),(R (R (R Z5819 u56 56) u103 103) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u127 Z3042 127),(R Z6873 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z894,Z4802,Z894,Z894⟩,⟨(R u93 Z1490 93),Z5293,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2255 44),Z6158,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3359,Z7108,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3378,Z7149,(R u1 Z12 1)⟩,⟨(R u66 Z926 66),Z4808,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5303 u56 56) u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6178,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩⟩,⟨⟨(R Z297 u69 69),Z3613,Z7490,(R Z297 u69 69)⟩,⟨Z1128,Z4927,Z1128,Z1128⟩,⟨(R Z1736 u2 2),Z5459,(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R u49 Z2492 49),Z6474,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z472,Z3873,Z7573,Z472⟩,⟨(R Z1226 u56 56),(R (R Z5038 u56 56) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1924,Z5658,Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z6751,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4651,Z7737,(R (R Z617 u80 80) u108 108)⟩,⟨Z1392,Z5159,Z1392,Z1392⟩,⟨Z2074,(R (R (R Z5833 u56 56) u103 103) u120 120),Z2074,Z2074⟩,⟨(R u60 Z3054 60),Z6893,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,(R Z7214 u64 64),(R u1 Z90 1)⟩,⟨(R (R Z988 u67 67) u81 81),(R (R Z4845 u56 56) u120 120),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u93 Z1531 93),(R Z5333 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,Z6242,Z2329,Z2329⟩⟩,⟨⟨Z353,Z3649,Z7508,Z353⟩,⟨Z1148,(R (R (R Z4948 u56 56) u84 84) u120 120),Z1148,Z1148⟩,⟨Z1788,(R (R Z5490 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u49 Z2526 49),Z6550,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z508 u73 73),Z4027,(R Z7622 u64 64),(R Z508 u73 73)⟩,⟨(R u93 Z1287 93),Z5068,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1953,Z5715,Z1953,Z1953⟩,⟨(R Z2781 u120 120),(R Z6805 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z720 u80 80),Z4742,Z7789,(R Z720 u80 80)⟩,⟨Z1412,(R Z5195 u84 84),Z1412,Z1412⟩,⟨Z2156,Z5962,Z2156,Z2156⟩,⟨(R Z3182 u64 64),Z6954,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z166,Z3500,Z7270,Z166⟩,⟨Z1005,(R (R Z4872 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u93 Z1582 93),(R Z5375 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2361 109),Z6362,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z369,Z3733,Z7526,Z369⟩,⟨Z1175,Z4981,Z1175,Z1175⟩,⟨(R u44 Z1826 44),(R Z5561 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2574,Z6654,Z2574,Z2574⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4195,Z7675,(R (R Z560 u67 67) u73 73)⟩,⟨Z1337,Z5093,Z1337,Z1337⟩,⟨Z1975,(R (R Z5743 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u113 Z2927 113),Z6827,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z778 16),Z4763,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u60 Z1429 60),(R (R Z5231 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u44 Z2194 44),Z6034,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z6988,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨Z263,Z3551,Z7317,Z263⟩,⟨Z1101,Z4908,Z1101,Z1101⟩,⟨Z1647,(R (R (R Z5413 u56 56) u84 84) u120 120),Z1647,Z1647⟩,⟨(R u109 Z2421 109),Z6410,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z401 u80 80),Z3813,(R Z7545 u64 64),(R Z401 u80 80)⟩,⟨Z1199,(R (R Z5008 u56 56) u120 120),Z1199,Z1199⟩,⟨Z1850,Z5603,Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R Z6710 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z4539 u56 56) u120 120),Z7707,(R u44 (R u16 Z578 16) 44)⟩,⟨Z1357,(R (R Z5134 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2030,(R (R Z5779 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2992,Z6851,Z2992,Z2992⟩⟩,⟨⟨(R u16 Z794 16),(R Z4788 u84 84),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1471 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 Z2243 44),Z6106,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3331,Z7084,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3385,Z7165,(R u66 (R u65 Z62 65) 66)⟩,⟨Z941,Z4816,Z941,Z941⟩,⟨(R u29 Z1503 29),(R Z5314 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2312 45),Z6193,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z310,Z3619,Z7495,Z310⟩,⟨Z1134,Z4931,Z1134,Z1134⟩,⟨(R u66 Z1753 66),Z5466,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u49 Z2505 49),(R Z6490 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z483 u2 2),Z3877,Z7582,(R Z483 u2 2)⟩,⟨Z1235,Z5045,Z1235,Z1235⟩,⟨Z1935,(R (R Z5676 u56 56) u120 120),Z1935,Z1935⟩,⟨(R u113 Z2720 113),Z6759,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4693 u56 56) u120 120),Z7745,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1396,(R Z5167 u103 103),Z1396,Z1396⟩,⟨(R (R Z2081 u103 103) u120 120),Z5845,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6906,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,Z7229,(R u1 Z100 1)⟩,⟨Z993,Z4852,Z993,Z993⟩,⟨(R u93 Z1535 93),(R Z5342 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2333 45),Z6270,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z357,Z3677,Z7512,Z357⟩,⟨Z1155,Z4959,Z1155,Z1155⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z5501,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨(R u49 Z2530 49),(R Z6566 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z519,Z4071,Z7630,Z519⟩,⟨Z1315,(R Z5074 u84 84),Z1315,Z1315⟩,⟨Z1960,Z5723,Z1960,Z1960⟩,⟨(R Z2786 u120 120),Z6812,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u16 Z729 16),Z4746,Z7806,(R u16 Z729 16)⟩,⟨Z1416,(R (R (R Z5204 u56 56) u84 84) u120 120),Z1416,Z1416⟩,⟨Z2179,Z5982,Z2179,Z2179⟩,⟨Z3197,Z6960,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3508,Z7285,(R u66 Z182 66)⟩,⟨Z1009,Z4884,Z1009,Z1009⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5383 u84 84),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2365 109),Z6369,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u16 Z373 16),Z3739,Z7531,(R u16 Z373 16)⟩,⟨Z1180,(R (R Z4987 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1830,Z5567,Z1830,Z1830⟩,⟨(R u49 Z2578 49),(R Z6670 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z565,Z4227,Z7680,Z565⟩,⟨Z1344,(R (R Z5098 u56 56) u120 120),Z1344,Z1344⟩,⟨Z1982,Z5754,Z1982,Z1982⟩,⟨(R u113 Z2939 113),Z6831,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z782 16),Z4771,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u60 Z1433 60),(R Z5239 u103 103),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2209,Z6054,Z2209,Z2209⟩,⟨(R u127 Z3294 127),Z7003,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3568,Z7349,(R Z270 u2 2)⟩,⟨Z1108,(R Z4913 u103 103),Z1108,Z1108⟩,⟨(R Z1656 u80 80),(R Z5423 u103 103),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u16 Z2444 16),Z6430,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨(R u1 Z408 1),Z3820,Z7555,(R u1 Z408 1)⟩,⟨Z1203,Z5016,Z1203,Z1203⟩,⟨Z1857,Z5610,Z1857,Z1857⟩,⟨(R u113 Z2616 113),Z6719,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4575 u56 56) u120 120),Z7718,(R u16 Z582 16)⟩,⟨Z1368,Z5141,Z1368,Z1368⟩,⟨Z2039,(R (R Z5798 u56 56) u120 120),Z2039,Z2039⟩,⟨(R Z2996 u124 124),Z6858,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z798 16),(R Z4792 u84 84),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R u29 Z1477 29),Z5279,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2247 44),Z6126,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3339,Z7089,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3405,Z7203,(R u66 (R u65 Z66 65) 66)⟩,⟨Z959,Z4827,Z959,Z959⟩,⟨(R u29 Z1507 29),(R (R Z5319 u84 84) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2317 109),Z6210,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z323,Z3635,Z7499,Z323⟩,⟨Z1140,(R Z4937 u84 84),Z1140,Z1140⟩,⟨(R u66 Z1758 66),Z5474,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R u113 Z2511 113),Z6510,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z498,Z3975,Z7586,Z498⟩,⟨(R (R Z1250 u84 84) u120 120),Z5058,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1943,(R (R Z5694 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2743,Z6793,Z2743,Z2743⟩⟩,⟨⟨(R u16 Z685 16),Z4734,(R Z7758 u64 64),(R u16 Z685 16)⟩,⟨Z1403,Z5176,Z1403,Z1403⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z5864 u56 56) u120 120),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z6931 u64 64),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3472,Z7244,(R u1 Z104 1)⟩,⟨Z997,Z4859,Z997,Z997⟩,⟨(R u29 Z1554 29),(R Z5358 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2337 45),Z6286,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u16 Z361 16),Z3689,Z7517,(R u16 Z361 16)⟩,⟨Z1161,Z4967,Z1161,Z1161⟩,⟨Z1818,Z5535,Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z6586,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z534,Z4095,Z7640,Z534⟩,⟨Z1323,(R (R Z5080 u84 84) u103 103),Z1323,Z1323⟩,⟨Z1967,(R Z5730 u103 103),Z1967,Z1967⟩,⟨(R Z2810 u56 56),(R Z6817 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z742,(R Z4752 u84 84),Z7840,Z742⟩,⟨Z1421,Z5213,Z1421,Z1421⟩,⟨(R Z2183 u108 108),Z5998,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3208 u125 125),Z6976,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3530,Z7308,(R u1 Z206 1)⟩,⟨(R u29 Z1044 29),(R (R Z4890 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1606,(R (R (R (R Z5393 u56 56) u84 84) u103 103) u120 120),Z1606,Z1606⟩,⟨(R u45 Z2386 45),Z6382,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z385,Z3765,Z7536,Z385⟩,⟨Z1187,Z4997,Z1187,Z1187⟩,⟨Z1834,Z5579,Z1834,Z1834⟩,⟨(R u49 Z2588 49),Z6682,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4355 u56 56) u120 120),Z7689,(R u16 Z570 16)⟩,⟨Z1348,(R (R Z5111 u56 56) u120 120),Z1348,Z1348⟩,⟨Z1987,(R Z5763 u103 103),Z1987,Z1987⟩,⟨(R u60 Z2957 60),(R Z6838 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u16 Z786 16),Z4775,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1445,Z5245,Z1445,Z1445⟩,⟨Z2232,Z6070,Z2232,Z2232⟩,⟨Z3317,Z7022,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3575,Z7373,(R u66 Z286 66)⟩,⟨Z1117,(R (R Z4917 u56 56) u120 120),Z1117,Z1117⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5433,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u108 108),(R Z6446 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u1 Z421 1),Z3830,Z7559,(R u1 Z421 1)⟩,⟨Z1209,Z5024,Z1209,Z1209⟩,⟨(R Z1866 u108 108),(R (R (R Z5628 u56 56) u103 103) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2651 u56 56),Z6726,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z593,Z4595,(R Z7722 u64 64),Z593⟩,⟨Z1382,Z5148,Z1382,Z1382⟩,⟨Z2052,(R (R Z5807 u56 56) u120 120),Z2052,Z2052⟩,⟨(R Z3025 u63 63),Z6870,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4799,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1486 93),(R Z5287 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6146,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3353,Z7093,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3417,Z7207,(R u66 (R u65 Z70 65) 66)⟩,⟨(R (R (R Z983 u67 67) u81 81) u84 84),Z4836,(R (R (R Z983 u67 67) u81 81) u84 84),(R (R (R Z983 u67 67) u81 81) u84 84)⟩,⟨(R u93 Z1527 93),(R Z5329 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),(R Z6230 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),Z3642,Z7503,(R (R (R Z348 u67 67) u69 69) u103 103)⟩,⟨Z1144,(R (R Z4944 u84 84) u103 103),Z1144,Z1144⟩,⟨Z1771,Z5479,Z1771,Z1771⟩,⟨Z2522,(R Z6530 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u66 Z502 66),Z4011,Z7606,(R u66 Z502 66)⟩,⟨Z1254,Z5063,Z1254,Z1254⟩,⟨Z1948,Z5710,Z1948,Z1948⟩,⟨Z2770,Z6800,Z2770,Z2770⟩⟩,⟨⟨Z696,Z4738,Z7773,Z696⟩,⟨Z1408,Z5185,Z1408,Z1408⟩,⟨(R u44 Z2147 44),Z5935,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6949,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3493,Z7261,(R Z162 u2 2)⟩,⟨Z1001,(R (R Z4864 u56 56) u120 120),Z1001,Z1001⟩,⟨(R u29 Z1565 29),(R (R (R Z5369 u56 56) u84 84) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),Z6353,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z365,Z3708,(R Z7521 u64 64),Z365⟩,⟨Z1170,Z4974,Z1170,Z1170⟩,⟨Z1822,(R Z5551 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2554 113),Z6606,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z545,Z4147,Z7650,Z545⟩,⟨Z1330,(R (R (R Z5084 u56 56) u84 84) u120 120),Z1330,Z1330⟩,⟨Z1971,Z5736,Z1971,Z1971⟩,⟨Z2893,Z6821,Z2893,Z2893⟩⟩,⟨⟨(R Z772 u80 80),Z4757,(R Z7847 u64 64),(R Z772 u80 80)⟩,⟨Z1425,Z5224,Z1425,Z1425⟩,⟨Z2187,Z6018,Z2187,Z2187⟩,⟨(R u127 Z3245 127),Z6982,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩,⟨⟨⟨Z256,Z3545,Z7312,Z256⟩,⟨(R (R Z1091 u69 69) u81 81),Z4904,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1639,(R Z5403 u84 84),Z1639,Z1639⟩,⟨(R u109 Z2409 109),(R Z6398 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z392,Z3799,Z7541,Z392⟩,⟨Z1195,(R Z5004 u103 103),Z1195,Z1195⟩,⟨(R u44 Z1838 44),(R (R Z5594 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2602 113),Z6694,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u44 Z574 44),Z4519,Z7694,(R u44 Z574 44)⟩,⟨Z1353,(R (R Z5123 u56 56) u120 120),Z1353,Z1353⟩,⟨Z1998,(R (R Z5770 u56 56) u120 120),Z1998,Z1998⟩,⟨Z2965,Z6844,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4780 u56 56) u120 120),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5259,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2238 u108 108),Z6090,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3323,Z7039,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3591,(R Z7391 u64 64),(R u66 Z290 66)⟩,⟨Z1121,Z4923,Z1121,Z1121⟩,⟨Z1723,(R (R Z5439 u56 56) u120 120),Z1723,Z1723⟩,⟨(R (R Z2486 u80 80) u108 108),Z6454,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z462,Z3860,Z7567,Z462⟩,⟨Z1218,(R Z5031 u103 103),Z1218,Z1218⟩,⟨(R Z1870 u108 108),(R (R Z5639 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6743,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4615,Z7730,(R Z612 u80 80)⟩,⟨Z1388,(R (R Z5153 u56 56) u120 120),Z1388,Z1388⟩,⟨(R Z2056 u56 56),(R Z5823 u103 103),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u127 Z3043 127),Z6875,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z904 u2 2),Z4803,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u93 Z1491 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6159,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3372,Z7112,Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38293 ok38293)
