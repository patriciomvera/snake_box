import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s37138 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248936127) (lf 8560226095687728234544) (lf 57349)) (node (lf 1540236) (lf 1008895937332641822) (lf 1540236) (lf 1540236)) (node (lf 94905178124558540946620442) (lf 7379562415175108132908) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804116066455) (lf 1153012773601722382) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 40133852209159) (lf 3309863) (lf 9076689904751377694788) (lf 40133852209159)) (node (lf 11879637129) (lf 1135030262339436640) (lf 11879637129) (lf 11879637129)) (node (lf 1630403) (lf 9298167919530025418806) (lf 1630403) (lf 1630403)) (node (lf 123710025179345) (lf 7969876226739257507860) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1140973581) (lf 3539279) (lf 8707908156658962727000) (lf 1140973581)) (node (lf 91277957880799342247591950) (lf 109956397858832) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595147913) (lf 6494001586253917896712) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 9076843001849941131286) (lf 15638257863) (lf 15638257863))) (node (node (lf 118207768879251) (lf 107212987154448) (lf 118207768879251) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 1134990677303214104) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535523155985) (lf 1153056753664835592) (lf 44535523155985) (lf 44535523155985)) (node (lf 1657385143260282928) (lf 8781695104366632828964) (lf 1657385143260282928) (lf 1657385143260282928)))) (node (node (node (lf 1335435) (lf 3219847) (lf 8781713125362212110384) (lf 1335435)) (node (lf 6510092319) (lf 1008900885470511148) (lf 6510092319) (lf 6510092319)) (node (lf 12953559213) (lf 7084360467899201519662) (lf 12953559213) (lf 12953559213)) (node (lf 5973286937) (lf 8707691943194918322190) (lf 5973286937) (lf 5973286937))) (node (node (lf 1138699) (lf 3375413) (lf 9076843027138708570180) (lf 1138699)) (node (lf 1044936280432230564) (lf 810734797835190288) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 47834058006599) (lf 963880277192065096) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925349) (lf 6125057705276382412822) (lf 1925349) (lf 1925349))) (node (node (lf 5435957257) (lf 3318163) (lf 9003074085033454960744) (lf 5435957257)) (node (lf 8781442908838841073806) (lf 6641539518842936737816) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262142083443753096) (lf 7305739390291907379208) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 1153012775078117412) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551489900690) (lf 5235040272) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730989123407757334) (lf 7895990176750040891422) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159329734856) (lf 9076536751577721241612) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980549875) (lf 7969822193439333613606) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 10000343173) (lf 3178765) (lf 8707755016679445807160) (lf 10000343173)) (node (lf 1400995) (lf 1008905279020490804) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 9298122879135705120814) (lf 12953575607) (lf 12953575607)) (node (lf 761883) (lf 8781587005880947834894) (lf 761883) (lf 761883))) (node (node (lf 9887797121270329483268) (lf 3350935) (lf 8707836089169320017990) (lf 9887797121270329483268)) (node (lf 1417261) (lf 963864884028997648) (lf 1417261) (lf 1417261)) (node (lf 1035945575395639430) (lf 1108015258960576620) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 7674638250666331865110) (lf 7852597349) (lf 7852597349))) (node (node (lf 1243006692703223812) (lf 3408241) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11879702701) (lf 7084333434206809341976) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114947084) (lf 9076680864566774104072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824868412175078228012) (lf 8560118002699601379364) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3825410069) (lf 864774695634100248) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 7527136360068471586846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443400341) (lf 8560181039900245147660) (lf 16443400341) (lf 16443400341)) (node (lf 16577650871) (lf 9076734924254977064998) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4764852231) (lf 3440927) (lf 1153040264211398712) (lf 4764852231)) (node (lf 56628540203047) (lf 1135012667535679552) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197744817) (lf 8265105214304626065460) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338135) (lf 6493929535256949604372) (lf 6510338135) (lf 6510338135))) (node (node (lf 43433863536651) (lf 3260743) (lf 8707836094666878156880) (lf 43433863536651)) (node (lf 130303739125901) (lf 963869282075574288) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166948361) (lf 1152999579059339272) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547845) (lf 8560172038198548529174) (lf 16443547845) (lf 16443547845))) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 9297978751853001097240) (lf 29140480991253) (lf 29140480991253)) (node (lf 1062962225558880396) (lf 1153035862943596552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503516619794991923246) (lf 9002902910864219226148) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 101715094446217) (lf 1134990677303123992) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526455) (lf 8265105202209998159902) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038939215151174) (lf 1153003977508569102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007723) (lf 7969876242132420296752) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 548869) (lf 140753999085758) (lf 9076734929752535203888) (lf 548869)) (node (lf 86441664369572064459407374) (lf 1134993975838007326) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 9076770979996205891734) (lf 7969786151448175050766) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 79791760533807327459983364) (lf 3440941) (lf 8707800059272789360708) (lf 79791760533807327459983364)) (node (lf 15637733513) (lf 783709901133381648) (lf 15637733513) (lf 15637733513)) (node (lf 11953940561512800755778) (lf 8265042170506912530496) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1153045214564909264) (lf 7969885233938512265236) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 26939175854089) (lf 3408215) (lf 1153049062452035672) (lf 26939175854089)) (node (lf 97318524477583) (lf 112155421147152) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906181) (lf 1153012773199069192) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911015) (lf 1153052356557783062) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615582834823) (lf 98966985670672) (lf 100615582834823) (lf 100615582834823)) (node (lf 1499191) (lf 6420241643651337650206) (lf 1499191) (lf 1499191)) (node (lf 6510223439) (lf 7969633027961332547596) (lf 6510223439) (lf 6510223439)) (node (lf 7986913395) (lf 9003074047650059616292) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1153055656837546032) (lf 1089541)) (node (lf 6510092305) (lf 864786790463569966) (lf 6510092305) (lf 6510092305)) (node (lf 1548469) (lf 7084369475098456277038) (lf 1548469) (lf 1548469)) (node (lf 14564384921) (lf 7969876223440722624526) (lf 14564384921) (lf 14564384921))) (node (node (lf 9597722763) (lf 3408183) (lf 1153051260133146692) (lf 9597722763)) (node (lf 1044936280432214152) (lf 918821190502694928) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 47834057990151) (lf 8265105227498765598796) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925351) (lf 7305649325995941199894) (lf 1925351) (lf 1925351))) (node (node (lf 1204243) (lf 3490145) (lf 1153056760107286632) (lf 1204243)) (node (lf 1450033) (lf 7526983234382605828120) (lf 1450033) (lf 1450033)) (node (lf 5302214667) (lf 8707691939896383438856) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 7674638258362913259556) (lf 15906726059) (lf 15906726059))) (node (node (lf 1253401) (lf 123158389325840) (lf 1253401) (lf 1253401)) (node (lf 135802505339063) (lf 7379508364282998194206) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159329734856) (lf 7674638245168773726220) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135041812513980596) (lf 7674728331454972461094) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11074117765) (lf 3293453) (lf 7969930289725995352120) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 1008906378532118582) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292335) (lf 9297978767246163886132) (lf 12819292335) (lf 12819292335)) (node (lf 1007699) (lf 8707836058382994440206) (lf 1007699) (lf 1007699))) (node (node (lf 11610988677) (lf 3473729) (lf 1153040265150922822) (lf 11610988677)) (node (lf 33538393350181) (lf 819750793317302288) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259987013) (lf 6789032397843495747592) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 9076590800270807924758) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268876947) (lf 3506545) (lf 10268876947) (lf 10268876947)) (node (lf 105564995961004) (lf 9297942723055982067736) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306155323595) (lf 8560181037701221892104) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590573) (lf 1153022670682914852) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 48932092846101) (lf 900803493189935128) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655861) (lf 9298023791147809767454) (lf 3825655861) (lf 3825655861)) (node (lf 16443285653) (lf 1153035863212032012) (lf 16443285653) (lf 16443285653)) (node (lf 7986913337) (lf 9076843010646034153510) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 9597689991) (lf 3244321) (lf 9003074058645175894072) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 1135017068199903304) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197695665) (lf 7527136373262611120182) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376054815) (lf 6789140490831622602772) (lf 6376054815) (lf 6376054815))) (node (node (lf 81605370723237347941498886) (lf 3408201) (lf 1153040265822011472) (lf 81605370723237347941498886)) (node (lf 6936768500368374268044) (lf 900819985864507408) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 1153002877594271752) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 8560181045397803286550) (lf 1892455) (lf 1892455))) (node (node (lf 47830836387863) (lf 3391869) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325255864341) (lf 7896071238244798824472) (lf 64325255864341) (lf 64325255864341)) (node (lf 61028331806735) (lf 9002983960264349253640) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976937) (lf 8560226089090658467876) (lf 7449976937) (lf 7449976937))) (node (node (lf 828746454143238280) (lf 810737553727979550) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 7084333445201925619756) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038939215052822) (lf 7231862345302922264590) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020088513050138345532) (lf 9002893910262034235440) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1138821) (lf 17249050849) (lf 8781623053369664536624) (lf 1138821)) (node (lf 122056462221454) (lf 864785690951942188) (lf 122056462221454) (lf 122056462221454)) (node (lf 1548349) (lf 7896125292435443646508) (lf 1548349) (lf 1548349)) (node (lf 53332287348809) (lf 9002803819577788989454) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 9740205143287027277828) (lf 3359023) (lf 1153035866970128452) (lf 9740205143287027277828)) (node (lf 12416491657) (lf 900803493189845008) (lf 12416491657) (lf 12416491657)) (node (lf 11953940561512599404548) (lf 8265060184905422045248) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 140752589619408) (lf 8560226080294565445652) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 44533509398543) (lf 3539287) (lf 1153051261475323992) (lf 44533509398543)) (node (lf 96218744414351) (lf 117653516173328) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013001) (lf 7969786148149640167432) (lf 119311039013001) (lf 119311039013001)) (node (lf 1908841) (lf 6789149506826970382372) (lf 1908841) (lf 1908841))) (node (node (lf 118208171532435) (lf 105557613084688) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508503) (lf 7379472335485979164702) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223437) (lf 6125057699778824273932) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 7231916401692590342182) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 7969876246530466807864) (lf 4630585349)) (node (lf 10625756967207314849808) (lf 864790095440904244) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 2072765) (lf 7527136368864564609070) (lf 2072765) (lf 2072765)) (node (lf 15101272265) (lf 7674737325460087685134) (lf 15101272265) (lf 15101272265))) (node (node (lf 13624270987) (lf 3522871) (lf 7969930297422576746566) (lf 13624270987)) (node (lf 7181017131) (lf 1134993975837704208) (lf 7181017131) (lf 7181017131)) (node (lf 98531217821732469624815622) (lf 1135024762163740750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 8781388851895389683734) (lf 1990891) (lf 1990891))) (node (node (lf 10134659219) (lf 3342691) (lf 1153055660864077932) (lf 10134659219)) (node (lf 35737416622097) (lf 9297870665461944008728) (lf 35737416622097) (lf 35737416622097)) (node (lf 1679437) (lf 1153022668803866632) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 8781442902787499622436) (lf 1941613) (lf 1941613))) (node (node (lf 48929945346069) (lf 711652308504789016) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418983) (lf 8264952079822667284510) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990867) (lf 7231952416195958210572) (lf 1990867) (lf 1990867)) (node (lf 7986798679) (lf 7969885243834116915238) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221798021) (lf 3457297) (lf 9002947957855609290808) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 918839888039215168) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564847) (lf 7896071253637961613364) (lf 1564847) (lf 1564847)) (node (lf 1827027) (lf 1153040261392826382) (lf 1827027) (lf 1827027))) (node (node (lf 918828891447050372) (lf 3195205) (lf 1153049061244076102) (lf 918828891447050372)) (node (lf 33538124849165) (lf 963865983540641808) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120453641) (lf 9002641686692668473352) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 7969822184643240591382) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268876933) (lf 3252619) (lf 10268876933) (lf 10268876933)) (node (lf 12148170899) (lf 7527082313574408159256) (lf 12148170899) (lf 12148170899)) (node (lf 130305886871693) (lf 9076689871766028861448) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 8560172045895129923620) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 48932092846089) (lf 918817891968114712) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953542169) (lf 8265042151815214858270) (lf 35737953542169) (lf 35737953542169)) (node (lf 134154513055892) (lf 9076861010750892507148) (lf 134154513055892) (lf 134154513055892)) (node (lf 7852597337) (lf 7305739412282139934768) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 10134610055) (lf 3227941) (lf 1153055657374416952) (lf 10134610055)) (node (lf 15503581351) (lf 1135019267223158860) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620231151792) (lf 9298023804341949300790) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101321375) (lf 8560027921910960783380) (lf 15101321375) (lf 15101321375))) (node (node (lf 96217938911367) (lf 3375437) (lf 1153049061915164752) (lf 96217938911367)) (node (lf 8707709974640019669132) (lf 1008906378532012048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125765) (lf 8781325793804024987656) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274535) (lf 8560226081394077073430) (lf 7047274535) (lf 7047274535))) (node (node (lf 47832447049751) (lf 3506557) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593222676) (lf 8265042148516679974936) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100948774286038799349235726) (lf 1153049057083326472) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449944113) (lf 9076734923155465437220) (lf 7449944113) (lf 7449944113))) (node (node (lf 972878684850667656) (lf 864777994370547742) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516157) (lf 7379508371979579588652) (lf 516157) (lf 516157)) (node (lf 122610110881991) (lf 8560027918612425900046) (lf 122610110881991) (lf 122610110881991)) (node (lf 140754468897004) (lf 7969885249331675054128) (lf 140754468897004) (lf 140754468897004))))) (node (node (node (node (lf 1204359) (lf 141304157438144) (lf 8707908134668730171440) (lf 1204359)) (node (lf 4362330137) (lf 918828887084392492) (lf 4362330137) (lf 4362330137)) (node (lf 4094074925) (lf 8265105209906579554348) (lf 4094074925) (lf 4094074925)) (node (lf 48934106505241) (lf 7305739393590442262542) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 110511187370117) (lf 3178801) (lf 9002983993249698086980) (lf 110511187370117)) (node (lf 15637881009) (lf 1008889885857349648) (lf 15637881009) (lf 15637881009)) (node (lf 15369609413) (lf 1135012667535769664) (lf 15369609413) (lf 15369609413)) (node (lf 843843) (lf 1153049057888632852) (lf 843843) (lf 843843))) (node (node (lf 3288473613) (lf 3359067) (lf 9076897081329353392216) (lf 3288473613)) (node (lf 131404458746023) (lf 1135024762163740688) (lf 131404458746023) (lf 131404458746023)) (node (lf 7969930299079227113608) (lf 9002803816279254106120) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257865) (lf 7969741127546529169444) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782210711) (lf 109964249595920) (lf 118209782210711) (lf 118209782210711)) (node (lf 93694038668630720082395158) (lf 9297933719155262193694) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5436416017) (lf 7674584201973245181964) (lf 5436416017) (lf 5436416017)) (node (lf 7852679221) (lf 8707655927592038826022) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 2483200005) (lf 3260681) (lf 1153029269094957112) (lf 2483200005)) (node (lf 352291) (lf 918833290969448500) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 9298023799943902789678) (lf 4362592287) (lf 4362592287)) (node (lf 1008925627905540248) (lf 1153030365788028942) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 42334217707533) (lf 3359035) (lf 9002947965552190685254) (lf 42334217707533)) (node (lf 15772000427) (lf 864785690750451728) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575462789314) (lf 1062946277337956400) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990819) (lf 7969741119849947774998) (lf 1990819) (lf 1990819))) (node (node (lf 14161207443) (lf 3342701) (lf 14161207443) (lf 14161207443)) (node (lf 4362477613) (lf 7527046284777389129752) (lf 4362477613) (lf 4362477613)) (node (lf 59928551661581) (lf 8560172030501967134728) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501005) (lf 7231952429390097743908) (lf 8389501005) (lf 8389501005))) (node (node (lf 31337759301641) (lf 783709901133471768) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 7896026205547059920926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443449555) (lf 7305793435686459179020) (lf 16443449555) (lf 16443449555)) (node (lf 16577880279) (lf 8560226090190170095654) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2617319431) (lf 3162391) (lf 8707836081472738623544) (lf 2617319431)) (node (lf 12148056197) (lf 1008911880586788928) (lf 12148056197) (lf 12148056197)) (node (lf 4362575921) (lf 8265060178308352278580) (lf 4362575921) (lf 4362575921)) (node (lf 6510321741) (lf 1153051256509267982) (lf 6510321741) (lf 6510321741))) (node (node (lf 43432789811215) (lf 3342661) (lf 1153052359779008582) (lf 43432789811215)) (node (lf 90673421238059478307651596) (lf 864790088797028368) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933703852101) (lf 7231763262812585050120) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241445) (lf 1153022669743390742) (lf 15638241445) (lf 15638241445))) (node (node (lf 12147957909) (lf 3424633) (lf 12147957909) (lf 12147957909)) (node (lf 16308920467) (lf 9297969744653746339864) (lf 16308920467) (lf 16308920467)) (node (lf 130305886822541) (lf 8707800026287440527368) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 7969885242734605287460) (lf 7449960495) (lf 7449960495))) (node (node (lf 119307280507029) (lf 1008889885857701912) (lf 119307280507029) (lf 119307280507029)) (node (lf 11511056563710617616408) (lf 9298077834343338311710) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 48934106488855) (lf 6051207674188580175886) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338862694456) (lf 9002839867066505691184) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13355901063) (lf 3162407) (lf 8560181070686570725444) (lf 13355901063)) (node (lf 12416508069) (lf 138546787237955) (lf 12416508069) (lf 12416508069)) (node (lf 581699) (lf 963870381587415094) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 8707691946493453205524) (lf 1843297) (lf 1843297))) (node (node (lf 95668115988618) (lf 3539277) (lf 1153051260938453072) (lf 95668115988618)) (node (lf 61026184060967) (lf 105558351282192) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035271) (lf 7674584199774221926408) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 8560262110191096102934) (lf 7986798631) (lf 7986798631))) (node (node (lf 84023517546404981246148614) (lf 83567380201488) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 8265060162915189489688) (lf 101716973625493) (lf 101716973625493)) (node (lf 100949364644899552838074382) (lf 1153051256106614792) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315529777) (lf 8781623046772594769956) (lf 7315529777) (lf 7315529777))) (node (node (lf 12684796045) (lf 900827138461597726) (lf 12684796045) (lf 12684796045)) (node (lf 1007677) (lf 9297969755648862617644) (lf 1007677) (lf 1007677)) (node (lf 135804250415255) (lf 1153011674090078222) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249001711) (lf 9002902917461288992816) (lf 17249001711) (lf 17249001711)))))) (node (node (node (node (node (lf 90117) (lf 16577847519) (lf 8707800048277673082928) (lf 90117)) (node (lf 12617678988) (lf 1008893184392585246) (lf 12617678988) (lf 12617678988)) (node (lf 1564861) (lf 7527136367765052981292) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061571270) (lf 7231916388498450808846) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 40133315338245) (lf 3326247) (lf 1153030369411907652) (lf 40133315338245)) (node (lf 15637815463) (lf 1135030259721961539) (lf 15637815463) (lf 15637815463)) (node (lf 1663171) (lf 7527172407557188288576) (lf 1663171) (lf 1663171)) (node (lf 141302345490649) (lf 8560172037099036901396) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 26939175854093) (lf 3178833) (lf 8781695132953935151192) (lf 26939175854093)) (node (lf 91277957943850287122169870) (lf 963880277192015888) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311039013061) (lf 7231871349203642138632) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257831) (lf 1153049058022850582) (lf 15638257831) (lf 15638257831))) (node (node (lf 87421443301511) (lf 94568939094032) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424759972) (lf 8265105198911463276568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750412361) (lf 6051171644292049518604) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657385142991847472) (lf 9003056033251550101540) (lf 1657385142991847472) (lf 1657385142991847472)))) (node (node (node (lf 1597579) (lf 3227907) (lf 9003074054247129382960) (lf 1597579)) (node (lf 4362280977) (lf 1008900880973979692) (lf 4362280977) (lf 4362280977)) (node (lf 1581245) (lf 7896017207143898185774) (lf 1581245) (lf 1581245)) (node (lf 12691792317210438467608) (lf 1153022669206519822) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 1006739467) (lf 3391797) (lf 1153049061109858372) (lf 1006739467)) (node (lf 1044931881714614408) (lf 819741997224149008) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 56630687899719) (lf 1008916274136858696) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990885) (lf 6493992586751244533782) (lf 1990885) (lf 1990885))) (node (node (lf 44533509398537) (lf 3375457) (lf 9076861061328427384936) (lf 44533509398537)) (node (lf 8781505959783715651726) (lf 6715326495137909162008) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663051) (lf 7674674271766769500168) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 6789194542823244169252) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7896026202252887867526) (lf 117653516083216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 8264925058224903012382) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027423944) (lf 1153011673955860492) (lf 14027423944) (lf 14027423944)) (node (lf 16980549861) (lf 8707691956389057855526) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11074084997) (lf 3195149) (lf 9002902921859335503928) (lf 11074084997)) (node (lf 1466531) (lf 1135006070465912884) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 7084369478396991160372) (lf 12953575599) (lf 12953575599)) (node (lf 778323) (lf 9002947934765865107470) (lf 778323) (lf 778323))) (node (node (lf 11610988683) (lf 3375425) (lf 8781623065464292442182) (lf 11610988683)) (node (lf 26941055131685) (lf 1008900880973791248) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 140753327054956) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 7969786155846221561878) (lf 7047258181) (lf 7047258181))) (node (node (lf 1243022086067363858) (lf 3441009) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 106114751783085) (lf 7379481339386699038744) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939107644646129676) (lf 1153029265873731592) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639757) (lf 8707691955289546227748) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5972893717) (lf 864780748853870616) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 864777995108745246) (lf 1515577) (lf 1515577)) (node (lf 16443449541) (lf 8707754992490189996044) (lf 16443449541) (lf 16443449541)) (node (lf 1112522164304265398) (lf 1153035864956862502) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617434119) (lf 3473695) (lf 9003056044246666379320) (lf 2617434119)) (node (lf 10846928735012479320070) (lf 918844280247222339) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115557171377) (lf 9298122882434240004148) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338127) (lf 7969669061156398088212) (lf 6510338127) (lf 6510338127))) (node (node (lf 43433863667727) (lf 3293511) (lf 8781623070961850581072) (lf 43433863667727)) (node (lf 103915728511117) (lf 1008905279020367888) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259970569) (lf 5534689829625983565832) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 1153029266813255702) (lf 16443547813) (lf 16443547813))) (node (node (lf 17044108140563) (lf 3187075) (lf 17044108140563) (lf 17044108140563)) (node (lf 64324987412517) (lf 7379562404179991855128) (lf 64324987412517) (lf 64324987412517)) (node (lf 1062963875027648652) (lf 8560262102494514708488) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16040943791) (lf 9076689887159191650340) (lf 16040943791) (lf 16040943791))) (node (node (lf 119307280490633) (lf 774708756708950046) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719513) (lf 9298122870339612098590) (lf 106115288719513) (lf 106115288719513)) (node (lf 103366625961301253300994070) (lf 6125057700878335901710) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072701) (lf 8560172052492199690288) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 155659) (lf 140753998954686) (lf 1153035865627951152) (lf 155659)) (node (lf 105014031999119) (lf 810742501865848876) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564843) (lf 9298023798844391161900) (lf 1564843) (lf 1564843)) (node (lf 9076798002144061472918) (lf 8560081961807954444302) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 9740205138888510980100) (lf 3457325) (lf 8781587035567761784900) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 810731499300257808) (lf 12416589989) (lf 12416589989)) (node (lf 11953832472922519257092) (lf 9298059838636526469184) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709958062288) (lf 8560181044298291658772) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 44531361898505) (lf 3424599) (lf 8781713147352444665944) (lf 44531361898505)) (node (lf 131403519221927) (lf 963882476215304208) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502109321) (lf 7231916385199915925512) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 1153055655092715542) (lf 16577781959) (lf 16577781959))) (node (node (lf 118207768879239) (lf 98960543219728) (lf 118207768879239) (lf 118207768879239)) (node (lf 34638441930791) (lf 6641602572536254922782) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750412305) (lf 6493929530858903093260) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 9076861023945032040484) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 872488965) (lf 3449251) (lf 1153056756349190192) (lf 872488965)) (node (lf 1297071879068254224) (lf 95662746656814) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 16980091061) (lf 7379517380278345973806) (lf 16980091061) (lf 16980091061)) (node (lf 123709622509769) (lf 8560172033800502018062) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 11476770955) (lf 3424567) (lf 1153052359644790852) (lf 11476770955)) (node (lf 1400875) (lf 86866653331472) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848834) (lf 9298122895628379537484) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990887) (lf 7674584207470803320854) (lf 1990887) (lf 1990887))) (node (node (lf 1543675923) (lf 3514795) (lf 9076870070726705397868) (lf 1543675923)) (node (lf 35737416622125) (lf 711652309242986520) (lf 35737416622125) (lf 35737416622125)) (node (lf 15772262603) (lf 8781478916191355863048) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 7969786163542802956324) (lf 16040943819) (lf 16040943819))) (node (node (lf 1677910037) (lf 138549404860432) (lf 1677910037) (lf 1677910037)) (node (lf 101717107859607) (lf 7527082316872943042590) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 7969786150348663422988) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7969876236634862157862) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 3162383) (lf 8560226100085774745656) (lf 13221601413)) (node (lf 10773348927599370608674) (lf 900825489529700416) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292319) (lf 7379562419573154644020) (lf 12819292319) (lf 12819292319)) (node (lf 1007691) (lf 8781623034677966864398) (lf 1007691) (lf 1007691))) (node (node (lf 13758472325) (lf 3522881) (lf 8707908146763358076998) (lf 13758472325)) (node (lf 26941055082509) (lf 864786790262095888) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 7674476113383164837896) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 1153018271696814102) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268876947) (lf 3178869) (lf 10268876947) (lf 10268876947)) (node (lf 3691421747) (lf 6715425574329711493144) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082829) (lf 8707754990291166740488) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 7305793448880598712356) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3825410057) (lf 900809545872900120) (lf 3825410057) (lf 3825410057)) (node (lf 35737953558553) (lf 7527172388865490616350) (lf 35737953558553) (lf 35737953558553)) (node (lf 134154915823812) (lf 8560262104693537964044) (lf 134154915823812) (lf 134154915823812)) (node (lf 7986815065) (lf 9076861025044543668262) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 10134560903) (lf 3277089) (lf 9076861034940148318264) (lf 10134560903)) (node (lf 88859811120685952352403462) (lf 1135017065582231619) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 869299194305118384) (lf 864791189248278582) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6375989279) (lf 7305649324896429572116) (lf 6375989279) (lf 6375989279))) (node (node (lf 81605370723245044590043142) (lf 3424585) (lf 8707908152260916215888) (lf 81605370723245044590043142)) (node (lf 8707709976289488486564) (lf 918834384642424848) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745161) (lf 6789077433839769534472) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944167) (lf 9076689879462610255894) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832447000599) (lf 3416479) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987297813) (lf 8265006119719660945432) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232104501263) (lf 9076770936559321677832) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449976913) (lf 8707800041680603316260) (lf 7449976913) (lf 7449976913))) (node (node (lf 972861642219094152) (lf 810734798842003486) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416622745) (lf 8264925065921484406828) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748167) (lf 7305649321597894688782) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224719085) (lf 9076680886557006659632) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1204357) (lf 17249050817) (lf 9002983982254581809200) (lf 1204357)) (node (lf 122058542669974) (lf 900814494413422636) (lf 122058542669974) (lf 122058542669974)) (node (lf 4362575925) (lf 8265060173910305767468) (lf 4362575925) (lf 4362575925)) (node (lf 6510288983) (lf 9076590795872761413646) (lf 6510288983) (lf 6510288983))) (node (node (lf 10268778631) (lf 3457327) (lf 8560262135479863541828) (lf 10268778631)) (node (lf 15637880997) (lf 918817891967762448) (lf 15637880997) (lf 15637880997)) (node (lf 13758963909) (lf 9298077853035035983936) (lf 13758963909) (lf 13758963909)) (node (lf 843877) (lf 9076734914359372414996) (lf 843877) (lf 843877))) (node (node (lf 1140957193) (lf 3178841) (lf 9003083083436616695896) (lf 1140957193)) (node (lf 131403384971431) (lf 123151745400848) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035209) (lf 8560081958509419560968) (lf 128107132035209) (lf 128107132035209)) (node (lf 860263) (lf 7231871364596804927524) (lf 860263) (lf 860263))) (node (node (lf 118209782145171) (lf 107215269134352) (lf 118209782145171) (lf 118209782145171)) (node (lf 30239992635415) (lf 7527046288075924013086) (lf 30239992635415) (lf 30239992635415)) (node (lf 53331750395921) (lf 6493992581253686394892) (lf 53331750395921) (lf 53331750395921)) (node (lf 16309182643) (lf 7305703377987562766374) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1409392645) (lf 3178761) (lf 8560172056890246201400) (lf 1409392645)) (node (lf 1297089473536000016) (lf 864790088998453300) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 1564735) (lf 864786791201767470) (lf 1564735) (lf 1564735)) (node (lf 15101272217) (lf 7969885230639977381902) (lf 15101272217) (lf 15101272217))) (node (node (lf 13624500363) (lf 3178809) (lf 8560226107782356140102) (lf 13624500363)) (node (lf 7181033515) (lf 783720896249823248) (lf 7181033515) (lf 7181033515)) (node (lf 98531217821735768159698950) (lf 1135030259721961550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925315) (lf 9002749780780306956310) (lf 1925315) (lf 1925315))) (node (node (lf 12013707411) (lf 3359083) (lf 1153056760375722092) (lf 12013707411)) (node (lf 4362477615) (lf 6641602569237720039448) (lf 4362477615) (lf 4362477615)) (node (lf 59928820162629) (lf 7305793433487435923464) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 9002803831672416895012) (lf 7315742797) (lf 7315742797))) (node (node (lf 1677910025) (lf 878288798956634136) (lf 1677910025) (lf 1677910025)) (node (lf 135801968418967) (lf 9297969747952281223198) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728659) (lf 7674674273965792755724) (lf 1728659) (lf 1728659)) (node (lf 7986667575) (lf 9002902911963730853926) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1105927) (lf 3522833) (lf 9076734934150581715000) (lf 1105927)) (node (lf 12148121765) (lf 918839882200670272) (lf 12148121765) (lf 12148121765)) (node (lf 1564831) (lf 8265006135112823734324) (lf 1564831) (lf 1564831)) (node (lf 1827019) (lf 9076842997451894620174) (lf 1827019) (lf 1827019))) (node (node (lf 1171471) (lf 3227973) (lf 9003074066341757288518) (lf 1171471)) (node (lf 59926403915789) (lf 1008901980485435408) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 1152998479547695112) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 8560117995003019984918) (lf 15906709733) (lf 15906709733))) (node (node (lf 12147957909) (lf 3277175) (lf 12147957909) (lf 12147957909)) (node (lf 16308936883) (lf 810731501045317656) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323589) (lf 1153030365385375752) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930401964) (lf 8707745998485074772004) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 84628054252196339615170568) (lf 83568118751256) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362543157) (lf 9298059819944828796958) (lf 4362543157) (lf 4362543157)) (node (lf 134154915709076) (lf 1153051256375050252) (lf 134154915709076) (lf 134154915709076)) (node (lf 7852597305) (lf 7674674293757002055728) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11208351879) (lf 3260709) (lf 1153056756886061112) (lf 11208351879)) (node (lf 12282290311) (lf 1135019264605519939) (lf 12282290311) (lf 12282290311)) (node (lf 1153027620231119024) (lf 900819986267308086) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1827031) (lf 8707655917696434176020) (lf 1827031) (lf 1827031))) (node (node (lf 783713206178758790) (lf 3391821) (lf 8781713142954398154832) (lf 783713206178758790)) (node (lf 8707709976289488437388) (lf 1135007169977434128) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147973) (lf 1153003977105915912) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 8781587010278994346006) (lf 7449927751) (lf 7449927751))) (node (node (lf 47832446984199) (lf 3539325) (lf 47832446984199) (lf 47832446984199)) (node (lf 101716973740181) (lf 9298059816646293913624) (lf 101716973740181) (lf 101716973740181)) (node (lf 100949364581849158054887438) (lf 8781713103371979554824) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449747505) (lf 1153035864822644772) (lf 7449747505) (lf 7449747505))) (node (node (lf 972878684850651272) (lf 878307491057238046) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499763) (lf 7527082324569524437036) (lf 499763) (lf 499763)) (node (lf 122610110881943) (lf 8781388847497343172622) (lf 122610110881943) (lf 122610110881943)) (node (lf 140754468896956) (lf 8560181059691454447664) (lf 140754468896956) (lf 140754468896956))))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 8781695110963702595632) (lf 1335431)) (node (lf 6509813785) (lf 94568939372588) (lf 6509813785) (lf 6509813785)) (node (lf 8389107765) (lf 9298122878036193493036) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 7674674275065304383502) (lf 5973401625) (lf 5973401625))) (node (node (lf 13490004101) (lf 3211569) (lf 9076770969544670511172) (lf 13490004101)) (node (lf 15637815433) (lf 1134990677302771728) (lf 15637815433) (lf 15637815433)) (node (lf 13758931077) (lf 8265105220901695832128) (lf 13758931077) (lf 13758931077)) (node (lf 942187) (lf 9003074038853966594068) (lf 942187) (lf 942187))) (node (node (lf 5435957261) (lf 3391835) (lf 1153055659521900632) (lf 5435957261)) (node (lf 131403384938639) (lf 1135030259721961488) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 9076590792574226530312) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 8560036937906308562980) (lf 15638241481) (lf 15638241481))) (node (node (lf 118209782145159) (lf 112155286593552) (lf 118209782145159) (lf 118209782145159)) (node (lf 93696104730989123407855654) (lf 6641611579735509680158) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510223377) (lf 7969732107153134878732) (lf 6510223377) (lf 6510223377)) (node (lf 8389566517) (lf 1153018272770555942) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 4630683653) (lf 3293449) (lf 7674737348549831868472) (lf 4630683653)) (node (lf 417827) (lf 918833285130903604) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 1008901980485697582) (lf 4228309039) (lf 4228309039)) (node (lf 778333) (lf 7969930266636251168782) (lf 778333) (lf 778333))) (node (node (lf 9887652990688889487364) (lf 3391803) (lf 9076734941847163109446) (lf 9887652990688889487364)) (node (lf 11745452171) (lf 900814488306286608) (lf 11745452171) (lf 11745452171)) (node (lf 963880284776317062) (lf 140749836845083) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8929278100447367282850) (lf 1153012774138593302) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161436819) (lf 3162479) (lf 14161436819) (lf 14161436819)) (node (lf 3288702993) (lf 7895981166252251250712) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114947140) (lf 8707745983091911983112) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389500973) (lf 7305739405685070168100) (lf 8389500973) (lf 8389500973))) (node (node (lf 48929945346057) (lf 810737553325326360) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 8264961087021922041886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564352149) (lf 7969876222341210996748) (lf 14564352149) (lf 14564352149)) (node (lf 16577880247) (lf 8707800042780114944038) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4764803079) (lf 3277079) (lf 8781623057767711047736) (lf 4764803079)) (node (lf 99517413499013) (lf 1008911876090257472) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362543153) (lf 9298077846437966217268) (lf 4362543153) (lf 4362543153)) (node (lf 8389402717) (lf 1153055654555844622) (lf 8389402717) (lf 8389402717))) (node (node (lf 43433863553039) (lf 3162439) (lf 1153055658313941062) (lf 43433863553039)) (node (lf 90673421238059478307602444) (lf 900818886352863248) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 7674485120582419595272) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 7305793441184017317910) (lf 16443613413) (lf 16443613413))) (node (node (lf 12147925125) (lf 3449251) (lf 12147925125) (lf 12147925125)) (node (lf 8929043885775664726162) (lf 7084369463003828371480) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1062963875027697860) (lf 8781587002582412951560) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7449927727) (lf 8560181053094384680996) (lf 7449927727) (lf 7449927727))) (node (node (lf 101715094462601) (lf 1008913529116033048) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 963857187447881758) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426915254295) (lf 6493929531958414721038) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693418338057388088) (lf 1153022671488221232) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 8707755023276515573828) (lf 13356032135)) (node (lf 11208532105) (lf 1008923970718318659) (lf 11208532105) (lf 11208532105)) (node (lf 614467) (lf 1008906378532208694) (lf 614467) (lf 614467)) (node (lf 6510338137) (lf 1153022669609173012) (lf 6510338137) (lf 6510338137))) (node (node (lf 95668115988614) (lf 3359055) (lf 9076870055333542608976) (lf 95668115988614)) (node (lf 61026184060943) (lf 963875879145439248) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614601) (lf 7969732104954111623176) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 8707836062781040951318) (lf 6912794663) (lf 6912794663))) (node (node (lf 84023517546408279848181766) (lf 107212584452112) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702591025301) (lf 9298077831044803428376) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 1153052355618258952) (lf 1712209) (lf 1712209)) (node (lf 7047094321) (lf 9076770951952484466724) (lf 7047094321) (lf 7047094321))) (node (node (lf 12617678988) (lf 918821190502998046) (lf 12617678988) (lf 12617678988)) (node (lf 516147) (lf 7084369473998944649260) (lf 516147) (lf 516147)) (node (lf 135804116164807) (lf 7231871352502177021966) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001695) (lf 9076689893756261417008) (lf 17249001695) (lf 17249001695)))))) (node (node (node (node (node (lf 155653) (lf 16577847487) (lf 8781587024572645507120) (lf 155653)) (node (lf 1302559) (lf 1008913529518686238) (lf 1302559) (lf 1302559)) (node (lf 1548467) (lf 864785691690139692) (lf 1548467) (lf 1548467)) (node (lf 8191327264458147414166) (lf 7305703364793423233038) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 40133852274697) (lf 3375405) (lf 7969930296323065118788) (lf 40133852274697)) (node (lf 12416508041) (lf 711652306021711888) (lf 12416508041) (lf 12416508041)) (node (lf 1728707) (lf 900825483825446976) (lf 1728707) (lf 1728707)) (node (lf 141302345490641) (lf 1153029266679037972) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 44531361898509) (lf 3244369) (lf 9003056061838852423768) (lf 44531361898509)) (node (lf 91277957943850287122137102) (lf 1008916274136809488) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035269) (lf 7674593206973476683784) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 9076861016248450646038) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615985504407) (lf 94562496643088) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002839869819446395028) (lf 9298122867041077215256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436465225) (lf 6493893502061884063756) (lf 5436465225) (lf 5436465225)) (node (lf 1657384043480219696) (lf 9076843009546522525732) (lf 1657384043480219696) (lf 1657384043480219696)))) (node (node (node (lf 1335443) (lf 3293443) (lf 9076861030542101807152) (lf 1335443)) (node (lf 6509764625) (lf 1135001675037114412) (lf 6509764625) (lf 6509764625)) (node (lf 16980123837) (lf 8264952088618760306734) (lf 16980123837) (lf 16980123837)) (node (lf 15101272279) (lf 7305793436785970806798) (lf 15101272279) (lf 15101272279))) (node (node (lf 2885804043) (lf 3424565) (lf 9003074065242245660740) (lf 2885804043)) (node (lf 1044936279761125512) (lf 864777994168942608) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 47833655336967) (lf 1008918473160114252) (lf 47833655336967) (lf 47833655336967)) (node (lf 1876163) (lf 6789140491931134230550) (lf 1876163) (lf 1876163))) (node (node (lf 5436219409) (lf 3408225) (lf 9076897090125446414440) (lf 5436219409)) (node (lf 8781505959783715618958) (lf 7084261376612771282968) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5302231115) (lf 7969822176946659196936) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 7231916400593078714404) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026205551489900678) (lf 123156241842192) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669491) (lf 9297942726354516951070) (lf 135802102669491) (lf 135802102669491)) (node (lf 15034097868) (lf 7231916387398939181068) (lf 15034097868) (lf 15034097868)) (node (lf 16980549813) (lf 1153022670817132582) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13221568645) (lf 3244301) (lf 9076689898154307928120) (lf 13221568645)) (node (lf 1351717) (lf 900819991971561526) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 819754093462863924) (lf 12953575583) (lf 12953575583)) (node (lf 778315) (lf 1153035863346249742) (lf 778315) (lf 778315))) (node (node (lf 13758472331) (lf 3408193) (lf 9002983994349209714758) (lf 13758472331)) (node (lf 24741897609229) (lf 1135001672419213328) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 5239505895649074839560) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 8707655918795945803798) (lf 7047258149) (lf 7047258149))) (node (node (lf 10182836929063844724740) (lf 3457393) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953460911) (lf 783709903281045528) (lf 12953460911) (lf 12953460911)) (node (lf 100344827939109294114897932) (lf 7674737322161552801800) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 8781478931584518651940) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 31337759285257) (lf 864774695835664408) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558581) (lf 7896071241543333707806) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564237461) (lf 8560226075896518934540) (lf 14564237461) (lf 14564237461)) (node (lf 7986913385) (lf 8560262118987189125158) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4764917767) (lf 3490079) (lf 9076843020541638803512) (lf 4764917767)) (node (lf 10847144912193109418018) (lf 109956397858883) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 141300197728441) (lf 9298167918430513791028) (lf 141300197728441) (lf 141300197728441)) (node (lf 6510338079) (lf 1153003977911222292) (lf 6510338079) (lf 6510338079))) (node (node (lf 81604190059559036492267526) (lf 3342663) (lf 9002983999846767853648) (lf 81604190059559036492267526)) (node (lf 130304007577741) (lf 1135006070465789968) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333810761) (lf 6789068426640514777096) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369543845) (lf 7674737329858134196246) (lf 15369543845) (lf 15369543845))) (node (node (lf 47830433718291) (lf 3219847) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339638464533) (lf 7527136356769936703512) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028331806791) (lf 8707836055084459556872) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911023) (lf 1153030367264423972) (lf 16040911023) (lf 16040911023))) (node (node (lf 119309428007061) (lf 774706001822973982) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639129) (lf 9298167906335885885470) (lf 12416639129) (lf 12416639129)) (node (lf 103367511432038939215151126) (lf 6493992582353198022670) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675347516) (lf 8707746005082144538672) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140753462083774) (lf 8560262124484747264048) (lf 77978150488493595035746308)) (node (lf 122606218043535) (lf 810742495423397932) (lf 122606218043535) (lf 122606218043535)) (node (lf 1466539) (lf 9298059827641410191404) (lf 1466539) (lf 1466539)) (node (lf 9076798001593970114710) (lf 8707655914397899292686) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 9740205143286557491204) (lf 3506477) (lf 9002947964452679057476) (lf 9740205143286557491204)) (node (lf 11879620745) (lf 819738698689216528) (lf 11879620745) (lf 11879620745)) (node (lf 97926681079912863791333380) (lf 918839882334961728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589668568) (lf 9076689878363098628116) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 3288473615) (lf 3473751) (lf 9003074076237361938520) (lf 3288473615)) (node (lf 105015240155279) (lf 1008918473160097808) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595131529) (lf 7305703361494888349704) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1153056754604359702) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782161559) (lf 100066497314832) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772698647) (lf 6715389548831227346974) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436465169) (lf 7969669056758351577100) (lf 5436465169) (lf 5436465169)) (node (lf 16443662515) (lf 1153051257985663012) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 7305793459875714990136) (lf 1409359877)) (node (lf 1297089471254298640) (lf 1135002771931029550) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 1548461) (lf 7896026214343152943150) (lf 1548461) (lf 1548461)) (node (lf 123709622509721) (lf 9002893891570336563214) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 13624254603) (lf 3473719) (lf 1153055658179723332) (lf 13624254603)) (node (lf 3154485291) (lf 963857187447488528) (lf 3154485291) (lf 3154485291)) (node (lf 98530627489893313900199942) (lf 9298167931624653324364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892547) (lf 7969732112650693017622) (lf 1892547) (lf 1892547))) (node (node (lf 3422724115) (lf 3162467) (lf 1153052362329145452) (lf 3422724115)) (node (lf 26941189365777) (lf 7895918115857467949080) (lf 26941189365777) (lf 26941189365777)) (node (lf 13758980235) (lf 9002839845076273135624) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 8560081973902582349860) (lf 16040943787) (lf 16040943787))) (node (node (lf 13745439023113) (lf 138546787147792) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 810734799580200990) (lf 135802102669479) (lf 135802102669479)) (node (lf 7718232147) (lf 8707655913298387664908) (lf 7718232147) (lf 7718232147)) (node (lf 7986896983) (lf 1153029267886997542) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 8707800052675719594040) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 900825483422752832) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564855) (lf 7527136372163099492404) (lf 1564855) (lf 1564855)) (node (lf 614427) (lf 9002983963562884136974) (lf 614427) (lf 614427))) (node (node (lf 112711552835717) (lf 3547567) (lf 9003056051943247773766) (lf 112711552835717)) (node (lf 59926672416805) (lf 900815587817930768) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933703852103) (lf 7969624018563054534664) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564549) (lf 7305739397988488773654) (lf 7852564549) (lf 7852564549))) (node (node (lf 12147925139) (lf 3195253) (lf 12147925139) (lf 12147925139)) (node (lf 7717969971) (lf 7084360455804573614104) (lf 7717969971) (lf 7717969971)) (node (lf 130305886871749) (lf 8781541966586139164680) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 7674728330355460833316) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5972893705) (lf 900803493190197272) (lf 5972893705) (lf 5972893705)) (node (lf 4362543159) (lf 900806792127774750) (lf 4362543159) (lf 4362543159)) (node (lf 118761350267028) (lf 8707836057283482812428) (lf 118761350267028) (lf 118761350267028)) (node (lf 7986815033) (lf 1153051258119880742) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 1153051259327840312) (lf 11208302727)) (node (lf 12282355879) (lf 112155421147203) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933595545776) (lf 7896071254737473241142) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321431) (lf 7674584206371291693076) (lf 15101321431) (lf 15101321431))) (node (node (lf 81605370723245044522893318) (lf 3457353) (lf 8781695128555888640080) (lf 81605370723245044522893318)) (node (lf 8707655931444491223180) (lf 100060793061392) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99135754527527676485877828) (lf 7674521149379438624776) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986815079) (lf 1153030366324899862) (lf 7986815079) (lf 7986815079))) (node (node (lf 47830836371475) (lf 3441021) (lf 47830836371475) (lf 47830836371475)) (node (lf 93091568025198314593337380) (lf 9298023787849274884120) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61028197523471) (lf 1153040260990173192) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449976881) (lf 8781587017975575740452) (lf 7449976881) (lf 7449976881))) (node (node (lf 972878684850667668) (lf 864777994168983582) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953526425) (lf 6715425585324827770924) (lf 12953526425) (lf 12953526425)) (node (lf 135804250415315) (lf 7674584203072756809742) (lf 135804250415315) (lf 135804250415315)) (node (lf 141304224653501) (lf 1153029268558086192) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1335429) (lf 17248821441) (lf 9076770958549554233392) (lf 1335429)) (node (lf 122058542669966) (lf 900814488306475052) (lf 122058542669966) (lf 122058542669966)) (node (lf 4362575917) (lf 1008900880974069804) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348761) (lf 1153018271159943182) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 13490004103) (lf 3506479) (lf 8707836088069808390212) (lf 13490004103)) (node (lf 15637717129) (lf 83568118398992) (lf 15637717129) (lf 15637717129)) (node (lf 15369576645) (lf 963875879145553984) (lf 15369576645) (lf 15369576645)) (node (lf 827459) (lf 8560262109091584475156) (lf 827459) (lf 827459))) (node (node (lf 26939175837705) (lf 3211609) (lf 9076870059731589120088) (lf 26939175837705)) (node (lf 131403384971407) (lf 138546787237904) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906121) (lf 8707655911099364409352) (lf 128107668906121) (lf 128107668906121)) (node (lf 860261) (lf 7305658340891777351716) (lf 860261) (lf 860261))) (node (node (lf 100615985488007) (lf 109962102112272) (lf 100615985488007) (lf 100615985488007)) (node (lf 34638307581975) (lf 7895981169550786134046) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436448785) (lf 6789140486433576091660) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 7674638259462424887334) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483134469) (lf 3211529) (lf 8707746009480191049784) (lf 2483134469)) (node (lf 303139) (lf 900818892459933748) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 7896071250339426730030) (lf 4362592311) (lf 4362592311)) (node (lf 14564270233) (lf 8560181040999756775438) (lf 14564270233) (lf 14564270233))) (node (node (lf 909820592747806859) (lf 3277113) (lf 8707800060372300988486) (lf 909820592747806859)) (node (lf 11745468587) (lf 810742494416699408) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 9298167937122211463254) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925283) (lf 9076536757075279380502) (lf 1925283) (lf 1925283))) (node (node (lf 14161191059) (lf 3391851) (lf 1153055660998295662) (lf 14161191059)) (node (lf 3288719377) (lf 7084324427007554584600) (lf 3288719377) (lf 3288719377)) (node (lf 44535388872717) (lf 7674728314962298044424) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 9076590807967389319204) (lf 7315742765) (lf 7315742765))) (node (node (lf 3825410071) (lf 774708756306296856) (lf 3825410071) (lf 3825410071)) (node (lf 135802505322663) (lf 7084369466302363254814) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134419) (lf 7969822179145682452492) (lf 14430134419) (lf 14430134419)) (node (lf 65428660084791) (lf 1153030367398641702) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 1006706695) (lf 3195157) (lf 1153035866164822072) (lf 1006706695)) (node (lf 11611185285) (lf 105558351306816) (lf 11611185285) (lf 11611185285)) (node (lf 1581121) (lf 9298023803242437673012) (lf 1581121) (lf 1581121)) (node (lf 1728715) (lf 1153049057485979662) (lf 1728715) (lf 1728715))) (node (node (lf 25839664226315) (lf 3260741) (lf 9076861042636729712710) (lf 25839664226315)) (node (lf 90673421238059478307651620) (lf 1135002771930857488) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964745) (lf 6493893499862860808200) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443580645) (lf 8781478923887937257494) (lf 16443580645) (lf 16443580645))) (node (node (lf 1253525) (lf 3375481) (lf 1253525) (lf 1253525)) (node (lf 12282388627) (lf 7896017195049270280216) (lf 12282388627) (lf 12282388627)) (node (lf 114912724033677) (lf 7969930263337716285448) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413527748780) (lf 1153029267752779812) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 84122774184073) (lf 963853888912908312) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639449) (lf 7896125284738862252062) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 1153055654421626892) (lf 1761367) (lf 1761367)) (node (lf 7852466233) (lf 7969822198936891752496) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 7674737355146901635140) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 117653516173379) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620096901296) (lf 9298059833138968330294) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 14967038111) (lf 1153018271562596372) (lf 14967038111) (lf 14967038111))) (node (node (lf 86871016292486) (lf 3457357) (lf 9003074071839315427408) (lf 86871016292486)) (node (lf 1433647) (lf 900825483422728208) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 6493992579054663139336) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 9076734915458884042774) (lf 7449927719) (lf 7449927719))) (node (node (lf 84022336846697872777953286) (lf 3383707) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702322573461) (lf 918817892102406168) (lf 134702322573461) (lf 134702322573461)) (node (lf 100949364644900102929465358) (lf 9003074032256896827400) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315726417) (lf 8560262117887677497380) (lf 7315726417) (lf 7315726417))) (node (node (lf 253979) (lf 900809546275553310) (lf 253979) (lf 253979)) (node (lf 499755) (lf 7896017206044386557996) (lf 499755) (lf 499755)) (node (lf 135804250415303) (lf 9002749776382260445198) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754468831420) (lf 8707755012281399296048) (lf 140754468831420) (lf 140754468831420))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 9076843016143592292400) (lf 1597575)) (node (lf 4362330129) (lf 94563235029036) (lf 4362330129) (lf 4362330129)) (node (lf 8389107757) (lf 9298167914032467279916) (lf 8389107757) (lf 8389107757)) (node (lf 6510288969) (lf 7969822180245194080270) (lf 6510288969) (lf 6510288969))) (node (node (lf 13490135177) (lf 3244337) (lf 1153040265016705092) (lf 13490135177)) (node (lf 15637880969) (lf 774706000279355408) (lf 15637880969) (lf 15637880969)) (node (lf 8412634141899923931268) (lf 9298122889031309770816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 9076861015148939018260) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44533509398541) (lf 3473755) (lf 1153056759033544792) (lf 44533509398541)) (node (lf 7010555477762724118670) (lf 6346391613663047041048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262138234951729288) (lf 1153018270757289992) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542600) (lf 8781397866791225835556) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 6715326495144419672198) (lf 112161125400592) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407855638) (lf 7084333437505344225310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 101553310987325458780586000) (lf 8560027917512914272268) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7852564533) (lf 7305739406784581795878) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 7969885253729721565240) (lf 4630814725)) (node (lf 1351843) (lf 98961281540148) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 1135002771931119662) (lf 4228309023) (lf 4228309023)) (node (lf 761939) (lf 8560226076996030562318) (lf 761939) (lf 761939))) (node (node (lf 9887797105876965343236) (lf 3473723) (lf 1153035867104346182) (lf 9887797105876965343236)) (node (lf 15772016811) (lf 918828887084204048) (lf 15772016811) (lf 15772016811)) (node (lf 1035937878814244998) (lf 140749837393976) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876069) (lf 6789194535126662774806) (lf 1876069) (lf 1876069))) (node (node (lf 945853788350218387) (lf 3285391) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362477585) (lf 8264916047727113371672) (lf 4362477585) (lf 4362477585)) (node (lf 100344237589254090412032012) (lf 8781532959386884407304) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315497005) (lf 7674674287159932289060) (lf 7315497005) (lf 7315497005))) (node (node (lf 48932092846103) (lf 810731500307120152) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925142) (lf 9297978755151535980574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443400389) (lf 8560172032700990390284) (lf 16443400389) (lf 16443400389)) (node (lf 16577781975) (lf 8781587019075087368230) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1543626759) (lf 3490073) (lf 9002983986652628320312) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 1008913531800387648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 963869282075787316) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8389369933) (lf 1153056754067488782) (lf 8389369933) (lf 8389369933))) (node (node (lf 25840603750411) (lf 3211591) (lf 1153056757825585222) (lf 25840603750411)) (node (lf 97318390292621) (lf 918833285130780688) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120437257) (lf 7969633025762309292040) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 7674728322658879438870) (lf 15906676933) (lf 15906676933))) (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (node (lf 1482805) (lf 7379517368183718068248) (lf 1482805) (lf 1482805)) (node (lf 936861435992506508) (lf 9002947931467330224136) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449731119) (lf 8707755005684329529380) (lf 7449731119) (lf 7449731119))) (node (node (lf 119307280507017) (lf 1134990677302861848) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639157) (lf 1008893184392675358) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003847) (lf 7674521152677973508110) (lf 65426781003847) (lf 65426781003847)) (node (lf 1693417238545760312) (lf 7305793455477668479024) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1122313) (lf 3227943) (lf 8781541999571487998020) (lf 1122313)) (node (lf 15637733541) (lf 1135024764781297750) (lf 15637733541) (lf 15637733541)) (node (lf 680003) (lf 8265105215404137693238) (lf 680003) (lf 680003)) (node (lf 6510288977) (lf 7305793440084505690132) (lf 6510288977) (lf 6510288977))) (node (node (lf 783713206178758790) (lf 3408207) (lf 1153052360450097232) (lf 783713206178758790)) (node (lf 34637770711055) (lf 1008911876090232848) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906183) (lf 8781388844198808289288) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 9076770944255903072278) (lf 16040927463) (lf 16040927463))) (node (node (lf 87421443301523) (lf 89620801110032) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702859460757) (lf 963853888912998424) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750412365) (lf 9076897037348888281096) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657385143260479568) (lf 1153040262869221412) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1212556) (lf 86866653634590) (lf 1212556) (lf 1212556)) (node (lf 516139) (lf 7379517379178834346028) (lf 516139) (lf 516139)) (node (lf 135804653068487) (lf 7674593210272011567118) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249001663) (lf 1153030368069730352) (lf 17249001663) (lf 17249001663)))))) (node (node (node (node (node (lf 286725) (lf 140753999085790) (lf 9002947953457562779696) (lf 286725)) (node (lf 2080563215) (lf 1134996726899245086) (lf 2080563215) (lf 2080563215)) (node (lf 1548459) (lf 7896071249239915102252) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061571222) (lf 7674638246268285353998) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 9739988966106397196292) (lf 3391789) (lf 8560226106682844512324) (lf 9739988966106397196292)) (node (lf 15637880999) (lf 774702701744422928) (lf 15637880999) (lf 15637880999)) (node (lf 1613893) (lf 7896107289032050409536) (lf 1613893) (lf 1613893)) (node (lf 141302345441489) (lf 7674737328758622568468) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1140973577) (lf 3359063) (lf 9076843038133824847960) (lf 1140973577)) (node (lf 97318524510351) (lf 1135017065582231568) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455598217) (lf 7969741112153366380552) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 1153051257046138902) (lf 16040911047) (lf 16040911047))) (node (node (lf 118208171548823) (lf 95668450738192) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 9298167903037351002136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 44535523123217) (lf 7674485122781442850828) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 1153049058962374692) (lf 1990771) (lf 1990771)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 1153051258790969392) (lf 7158066364012550996100)) (node (lf 6510092313) (lf 1135001672419401772) (lf 6510092313) (lf 6510092313)) (node (lf 12685058221) (lf 9297969756748374245422) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 7674728318260832927758) (lf 14564384969) (lf 14564384969))) (node (node (lf 80396297311661228071944203) (lf 3359031) (lf 9076861041537218084932) (lf 80396297311661228071944203)) (node (lf 1044936280432230536) (lf 900806791724777488) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 56630687948871) (lf 1135019264605536332) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876131) (lf 7231862349700968775702) (lf 1876131) (lf 1876131))) (node (node (lf 82209907429028706310520840) (lf 3440993) (lf 1153055660595642472) (lf 82209907429028706310520840)) (node (lf 8781505959233624260750) (lf 7379409281792660979736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7181279307) (lf 8560117987306438590472) (lf 7181279307) (lf 7181279307)) (node (lf 15906726091) (lf 7305703376888051138596) (lf 15906726091) (lf 15906726091))) (node (node (lf 7896026205551422750854) (lf 123151745310736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 7084360459103108497438) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034097864) (lf 7305703363693911605260) (lf 15034097864) (lf 15034097864)) (node (lf 16443547829) (lf 7305793449980110340134) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000375941) (lf 3260685) (lf 1153030368606601272) (lf 10000375941)) (node (lf 29140078338053) (lf 100060793167926) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581247) (lf 8264961099116549947444) (lf 1581247) (lf 1581247)) (node (lf 680011) (lf 8560262105793049591822) (lf 680011) (lf 680011))) (node (node (lf 112711552835723) (lf 3440961) (lf 9076770970644182138950) (lf 112711552835723)) (node (lf 59926403964965) (lf 810743593928343568) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166964805) (lf 6493884492663606050824) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 9002803823975835500566) (lf 7852630117) (lf 7852630117))) (node (node (lf 1243022086067363844) (lf 3482023) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12953460909) (lf 8264925054926368129048) (lf 12953460909) (lf 12953460909)) (node (lf 114912724082885) (lf 7969885227341442498568) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 9076626836764408348708) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 48929945329673) (lf 878307490654584856) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813337) (lf 8265006123018195828766) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443449493) (lf 8707800028486463782924) (lf 16443449493) (lf 16443449493)) (node (lf 7986913369) (lf 8707836071577133973542) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4765048839) (lf 3178785) (lf 1153049060304551992) (lf 4765048839)) (node (lf 10847144907794593103878) (lf 1008916274136809539) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197728433) (lf 7379562420672666271798) (lf 141300197728433) (lf 141300197728433)) (node (lf 6376054863) (lf 6493992585651732906004) (lf 6376054863) (lf 6376054863))) (node (node (lf 81605370651179753903570950) (lf 3375433) (lf 9076770976141740277840) (lf 81605370651179753903570950)) (node (lf 130303739076749) (lf 864791188308672528) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852041) (lf 7969660047360073564168) (lf 48933703852041) (lf 48933703852041)) (node (lf 9003074085041038983332) (lf 7969885235038023893014) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 30238650343447) (lf 3375485) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325255864357) (lf 864774696573861912) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523106831) (lf 8781623031379431981064) (lf 44535523106831) (lf 44535523106831)) (node (lf 131407344877742) (lf 7969930278730879074340) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 119309428007049) (lf 783713201077731358) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526453) (lf 6641611587432091074604) (lf 12953526453) (lf 12953526453)) (node (lf 103367511405016791359471638) (lf 6789140487533087719438) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14020088513050675216444) (lf 8781532981377116962864) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1106053) (lf 135255903944894) (lf 8707836077074692112432) (lf 1106053)) (node (lf 104464276177038) (lf 864785697394393132) (lf 104464276177038) (lf 104464276177038)) (node (lf 104466222563498) (lf 918828887218683948) (lf 104466222563498) (lf 104466222563498)) (node (lf 1777753) (lf 8781442890692871716878) (lf 1777753) (lf 1777753))) (node (node (lf 9740205143287027277830) (lf 3522861) (lf 9076734940747651481668) (lf 9740205143287027277830)) (node (lf 15637815461) (lf 864774695634010128) (lf 15637815461) (lf 15637815461)) (node (lf 11953940559313576148996) (lf 7896125303430559924288) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140752589668560) (lf 1153030366190682132) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 5435957263) (lf 3490135) (lf 9076861052532334362712) (lf 5435957263)) (node (lf 131403519221903) (lf 1135019264605519888) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668971721) (lf 7674638242969750470664) (lf 128107668971721) (lf 128107668971721)) (node (lf 15503777959) (lf 6494001601647080685604) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985488019) (lf 105564055535632) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508519) (lf 7084324430306089467934) (lf 65424767508519) (lf 65424767508519)) (node (lf 5436448841) (lf 1153003977374351372) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 1153056755543883812) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 7674728341350577111096) (lf 2483101701)) (node (lf 1297089473536049176) (lf 819754099167117364) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 16980091053) (lf 7379562416274619760686) (lf 16980091053) (lf 16980091053)) (node (lf 119311441666201) (lf 1153029266276384782) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 11476787339) (lf 3506487) (lf 1153056757691367492) (lf 11476787339)) (node (lf 3020251147) (lf 1008893184392282128) (lf 3020251147) (lf 3020251147)) (node (lf 98531217785703672605851654) (lf 1008923970718318670) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 8560027923010472411158) (lf 1892515) (lf 1892515))) (node (node (lf 5570207763) (lf 3195235) (lf 9076897092324469669996) (lf 5570207763)) (node (lf 3288719405) (lf 8264852997332330070040) (lf 3288719405) (lf 3288719405)) (node (lf 1053954476615417994) (lf 9076626821371245559816) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15772246187) (lf 8707655926492527198244) (lf 15772246187) (lf 15772246187))) (node (node (lf 31337759301653) (lf 734173610880778264) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669463) (lf 7896017198347805163550) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761491) (lf 1153018271025725452) (lf 1761491) (lf 1761491)) (node (lf 7986896951) (lf 7674737338654227218470) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13221666949) (lf 3408145) (lf 8781587028970692018232) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 900827140743299136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819226783) (lf 864790089736650804) (lf 12819226783) (lf 12819226783)) (node (lf 104576584825608356753915930) (lf 9076770939857856561166) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13758734477) (lf 3178821) (lf 9076843028238220197958) (lf 13758734477)) (node (lf 59926672416781) (lf 95662746484752) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874311) (lf 8707493781512778776584) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 7674674279463350894614) (lf 7852564517) (lf 7852564517))) (node (node (lf 1220755) (lf 3277173) (lf 1220755) (lf 1220755)) (node (lf 12282405043) (lf 7379508360984463310872) (lf 12282405043) (lf 12282405043)) (node (lf 112713566560397) (lf 9002902895471056437256) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598572) (lf 7969876235535350530084) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5973155865) (lf 900827138058944536) (lf 5973155865) (lf 5973155865)) (node (lf 3825655833) (lf 7896107270340352737310) (lf 3825655833) (lf 3825655833)) (node (lf 134154915823764) (lf 9003074034455920082956) (lf 134154915823764) (lf 134154915823764)) (node (lf 7986683961) (lf 7231952435987167510576) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 9076897063737167347768) (lf 13355786375)) (node (lf 11745419399) (lf 1008918473160097859) (lf 11745419399) (lf 11745419399)) (node (lf 1153027620231151800) (lf 8265006136212335362102) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843423) (lf 7969732111551181389844) (lf 1843423) (lf 1843423))) (node (node (lf 96217938911371) (lf 3539273) (lf 9076843033735778336848) (lf 96217938911371)) (node (lf 8707709976289488486540) (lf 963870381587218448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614661) (lf 7969669054559328321544) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 7969930271034297679894) (lf 7047274567) (lf 7047274567))) (node (node (lf 47832446984211) (lf 3473789) (lf 47832446984211) (lf 47832446984211)) (node (lf 93091568025198314593337364) (lf 900803493592891416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929465414) (lf 9076842994153359736840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449944145) (lf 9002947946860493013028) (lf 7449944145) (lf 7449944145))) (node (node (lf 7969822186296669536392) (lf 864780749256523806) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864792845495992472) (lf 7084360466799689891884) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441748119) (lf 7969732108252646506510) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664527037) (lf 7674737344151785357360) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1138823) (lf 141304224555201) (lf 1153040263674527792) (lf 1138823)) (node (lf 2080579601) (lf 918828892922937388) (lf 2080579601) (lf 2080579601)) (node (lf 8389140541) (lf 1135001672419491884) (lf 8389140541) (lf 8389140541)) (node (lf 5973401673) (lf 7231952417295469838350) (lf 5973401673) (lf 5973401673))) (node (node (lf 10268778629) (lf 3522863) (lf 8781623064364780814404) (lf 10268778629)) (node (lf 12416589961) (lf 963853888912556048) (lf 12416589961) (lf 12416589961)) (node (lf 13490495621) (lf 1008911876090347584) (lf 13490495621) (lf 13490495621)) (node (lf 827427) (lf 9076843000750429503508) (lf 827427) (lf 827427))) (node (node (lf 44531361882121) (lf 3277145) (lf 1153052360986968152) (lf 44531361882121)) (node (lf 105015105872015) (lf 1008923970718318608) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443769540) (lf 8781442887394336833544) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 860233) (lf 7674593222366639472676) (lf 860233) (lf 860233))) (node (node (lf 118208171532423) (lf 109955995164688) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424633159703) (lf 8264916051025648255006) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750363153) (lf 7305649320498383061004) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566579) (lf 7969786164642314584102) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 4630618117) (lf 3227913) (lf 9002893914660080746552) (lf 4630618117)) (node (lf 319523) (lf 900818886352986164) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 8265006131814288850990) (lf 4362592303) (lf 4362592303)) (node (lf 123709622395033) (lf 9002902898769591320590) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 1155085) (lf 3309881) (lf 8781587036667273412678) (lf 1155085)) (node (lf 11611234443) (lf 819749693805658128) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 1062946276330831899) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 1153011674626949142) (lf 1990851) (lf 1990851))) (node (node (lf 12013723795) (lf 3457387) (lf 1153056760912593012) (lf 12013723795)) (node (lf 35737416605713) (lf 7379472332187444281368) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162573) (lf 7969876220142187741192) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693645) (lf 1153018272636338212) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893719) (lf 774702703288090648) (lf 5972893719) (lf 5972893719)) (node (lf 135801968320663) (lf 7379517371482252951582) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564352197) (lf 8707691942095406694412) (lf 14564352197) (lf 14564352197)) (node (lf 13798700558169410289718) (lf 7969930279830390702118) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1543577607) (lf 3277077) (lf 8560262128882793775160) (lf 1543577607)) (node (lf 15369347237) (lf 963875879145463872) (lf 15369347237) (lf 15369347237)) (node (lf 4362592313) (lf 7896125296833490157620) (lf 4362592313) (lf 4362592313)) (node (lf 14899888330) (lf 9076861011850404134926) (lf 14899888330) (lf 14899888330))) (node (node (lf 25840603766799) (lf 3293509) (lf 1153051260267364422) (lf 25840603766799)) (node (lf 90673421184014633310388236) (lf 819754091852234768) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259986953) (lf 6789041405042750504968) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 9076626829067826954262) (lf 15638241477) (lf 15638241477))) (node (node (lf 99516071190661) (lf 3408249) (lf 99516071190661) (lf 99516071190661)) (node (lf 16308953267) (lf 8264952076524132401176) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323533) (lf 8560226073697495678984) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 7674737337554715590692) (lf 1957999) (lf 1957999))) (node (node (lf 101715094462613) (lf 1008895936929988632) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543129) (lf 8265060166213724373022) (lf 4362543129) (lf 4362543129)) (node (lf 65426915254343) (lf 6051198666989325418510) (lf 65426915254343) (lf 65426915254343)) (node (lf 7047159865) (lf 8707691961886615994416) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 11208417415) (lf 3326245) (lf 7969885260326791331908) (lf 11208417415)) (node (lf 11879637157) (lf 123151745400899) (lf 11879637157) (lf 11879637157)) (node (lf 565315) (lf 7896125297933001785398) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 7969822183543728963604) (lf 1826975) (lf 1826975))) (node (node (lf 95667109314694) (lf 3490125) (lf 9076861048134287851600) (lf 95667109314694)) (node (lf 26941189316623) (lf 918839882200645648) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311039013063) (lf 7305649318299359805448) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798663) (lf 1153035863883120662) (lf 7986798663) (lf 7986798663))) (node (node (lf 84023517438318590189256710) (lf 89620398407696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 7896125281440327368728) (lf 103916265447573) (lf 103916265447573)) (node (lf 100949364644900102929432590) (lf 9076861008551869251592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315726385) (lf 8707836070477622345764) (lf 7315726385) (lf 7315726385))) (node (node (lf 221195) (lf 900806791725080606) (lf 221195) (lf 221195)) (node (lf 499739) (lf 8264952087519248678956) (lf 499739) (lf 499739)) (node (lf 119311441649815) (lf 9076536752677232869390) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104597409980) (lf 8781541988576371720240) (lf 139104597409980) (lf 139104597409980))))) (node (node (node (node (lf 1204363) (lf 3195139) (lf 1153049059767681072) (lf 1204363)) (node (lf 6509813777) (lf 963864889196724268) (lf 6509813777) (lf 6509813777)) (node (lf 12953559221) (lf 6715425586424339398702) (lf 12953559221) (lf 12953559221)) (node (lf 6510288921) (lf 8560117990604973473806) (lf 6510288921) (lf 6510288921))) (node (node (lf 900803497552822404) (lf 3309873) (lf 8707908145663846449220) (lf 900803497552822404)) (node (lf 828759099600830600) (lf 783713199668314128) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630279) (lf 9298167925027583557696) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 1153056754470141972) (lf 1892581) (lf 1892581))) (node (node (lf 3288473609) (lf 3490139) (lf 8781713156148537688168) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 6420178589958019465240) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443769480) (lf 7231952413996934955016) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 9076545771971115532324) (lf 1925227) (lf 1925227))) (node (node (lf 7895918115861830975622) (lf 112155286855696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104703966975552176150) (lf 7379481342685233922078) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085556937) (lf 8781388846397831544844) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936101522781798452) (lf 7674674288259443916838) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 9463472261) (lf 3457291) (lf 8560181064089500958776) (lf 9463472261)) (node (lf 1368227) (lf 1008905283517022260) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 8265105211006091182126) (lf 4228243487) (lf 4228243487)) (node (lf 761931) (lf 8707800029585975410702) (lf 761931) (lf 761931))) (node (node (lf 81000834017446539126980612) (lf 3522875) (lf 8560262136579375169606) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 94563234840592) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 1108015258624950299) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 7305703369191469744150) (lf 7315726437) (lf 7315726437))) (node (node (lf 1220629) (lf 3375473) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681342992) (lf 9297933715856727310360) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 100344827885064449117683724) (lf 9002893888271801679880) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792233005) (lf 7969822192339821985828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1677893641) (lf 819738699561877528) (lf 1677893641) (lf 1677893641)) (node (lf 9076626847213796245654) (lf 7379562407478526738462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14161584277) (lf 7969885229540465754124) (lf 14161584277) (lf 14161584277)) (node (lf 16577781943) (lf 9002947947960004640806) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 9076770962947600744504) (lf 2617368583)) (node (lf 1368103) (lf 1135012670153392192) (lf 1368103) (lf 1368103)) (node (lf 141300197744825) (lf 1008905279020580916) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826911) (lf 6051207677487115059220) (lf 1826911) (lf 1826911))) (node (node (lf 43432789794827) (lf 3227975) (lf 8560262142076933308496) (lf 43432789794827)) (node (lf 130304007577771) (lf 98961281417232) (lf 130304007577771) (lf 130304007577771)) (node (lf 57730333745221) (lf 9002650693891923230728) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676901) (lf 7969876227838769135638) (lf 15906676901) (lf 15906676901))) (node (node (lf 1482901) (lf 3506553) (lf 1482901) (lf 1482901)) (node (lf 31339638579237) (lf 8264961083723387158552) (lf 31339638579237) (lf 31339638579237)) (node (lf 1062963875027697804) (lf 9076734907762302648328) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 61030076637231) (lf 8781541981979301953572) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 119309428007063) (lf 1134996726496591896) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974297) (lf 1134993975838097438) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426780905495) (lf 7969669057857863204878) (lf 65426780905495) (lf 65426780905495)) (node (lf 1024123) (lf 7674728336952530599984) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13745036271623) (lf 3260711) (lf 9002902928456405270596) (lf 13745036271623)) (node (lf 12416589991) (lf 1135024762163740739) (lf 12416589991) (lf 12416589991)) (node (lf 1614019) (lf 9298122883533751631926) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 7674728321559367811092) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9346855575561) (lf 3457359) (lf 1153055658985029712) (lf 9346855575561)) (node (lf 61026049777679) (lf 1135012667535654928) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125705) (lf 1153011673687425032) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 1153040261929697302) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615582834835) (lf 86865915133968) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322458773) (lf 1008889885857792024) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436465229) (lf 1153055654153191432) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260479536) (lf 8707908128071660404772) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1540244) (lf 963857187447791646) (lf 1540244) (lf 1540244)) (node (lf 417835) (lf 7896026213243641315372) (lf 417835) (lf 417835)) (node (lf 122609976533143) (lf 7969741115451901263886) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248936159) (lf 7969930285327948841008) (lf 17248936159) (lf 17248936159)))))))
set_option maxRecDepth 524288 in
private def p37138 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x472624091c881f7467c387848101f6066426051f7889a20228fac5f5097d47ce2de8656a3e30edc8e851ef8e1647b63c583af0f8547ae1ab840ea3d347a4824904b0f96414a8f4d1e921be1f3c87751e98fae1f3487351e786d23dba8f2c01f033d478e216840ea3c304c40d151dfa3be391c3e68e1ca3bf1f3c3e58e1e916b24f445a51cf8902473a8eec47f047a014401351db8b5e195a8ecc4f32395475e4b288549277258c49d51d58dca014424e48d79242235a8e9c96510dd47463c587c2a39f17dc27b84baa39b13e48e5c701238147262fb84f7097d21de099840e904f209c43b51c7816a009a48bc93d122d471605880f4a387120425d51c1890212f28ddc481237546fe4168862a37b23ec4b351bb8e1e12f28dcc23f04e946de09b819ca36b04c40ce51b38b3e1a2a8d8c42d228146be0ae91ad829e009a8d5c6b10f5146a615a8322a34f1c2c8d2c4810981468e1f6834708d54686240870f0981467e11f870f04e921164a88844a33b05542e948fb92ea23ea42bc93d10ad241e4b288d091ff25d4483482d905a23fa443c96b110d243e495890e921720ac485519b921e24ac4575199884608028cbc8d7124221d28cac4211195245646889651229464e2188200a3231e6c20d87e6a31f1c943a7518d868a451a8c4c8a512b625b28c2c2b5063d45c637f871c8e970ad43a5825705d545ae36a87a90d561c724a2c82d12894576210846aa28f0fb423543e987d2451a633c0cb040130361208243081d232e15a82ee912321e44b188ce9053232c2cf86870d0a15ec4088815105222425f8c07101e929a621a9166906345fc22e482990622fc4414499584a6109c1744829932a45144148223149e2c1c5748abb15b610d48c24829a28a293c2bd8429040207fc05b85571051293e20b8415181920a641482231575217e078821490530f5c19c885f1052088c583485f88ba088c42f48298e761f7c46288c9105220b44438969128a460c3f2878505561f44207837320b126568a2915d132a2d745488b73166e10d419e873b23022d3c525c429146b057c0ff49959332451451a81fd03fe152c06584290cae45ac4ca8a458272084a51ad1450292054c0a88994914725ac4514995a2d6084c10a818301de2654013833d14d2291451a8a130e7610d48c049998906121432b499593322654013485f886a2ba2418cbf115ea322c6428c6722e2292c5df81f5042e19ac21e8b63228a300420e873b149e259c418885f041205c48c48c86a3170d2c1b7518982aa16bc0fe854b0cad293e3ef87e50f3630ac6254a4b8426085403880ef149e292c8c481fd0a96032c32b8139004d46265278a4b026205740135187a29e1e128aec411082a45728c2c3390e7646028c1c73b05b1452e1a78bfd856a109c2074bf1a2962fc48b58213042a4594038818f01de460c4cc899517f9460e11189cf13962ff28b5d14522d645f619c833d157545ae8be8b07154e2aec10c84390e762a448b591818fbe0f4c3cd845d0fca45fe8a688c4a2fb088c10e915b17a62e448bdc3d322f31e6c8bbc7df0e761f948bac96912da25bc414882b105a2314452888b08ba0fec1fe836f05b245ce09f80b703f9452e57a8c85228a300419d914b22e3034c06c8215177d452e6458af5228a3004642857b159a1d5c8a58bbf042e2d8c8a0840722e209b41935171880a0f941368155077207f403880c501e9452e5278a4b04260854038818f01de2ff601380cb02ba07f2448cbfd11222bd46458c85185e0cd43ae80db159a31d68a28c00959b1f7c20e873b0f0224fc4a08831105223ec4b487e90c76452a448cacd1122034c10a917091232b345f88890959b31d48b28acc912310dc1998891042608548b2807101ee02c40548657040207f421485bf0ac21cc48b7845d119220b44a287810eba2c041118b6ea2df0f5c1e98b4e912310dc44883d707a6456c10e8a9122d730ac56d515b964e2ea4615c42902a607fa5fed16b22b630ac566917117fa0f348b75171a2e2087406d8bcca2e32c040718aa6a2df2fc44484acd959a08745cf4bf18822105c20a8bf1160d2246199845d118620c4448916f043a2c043ae914506060ab455d516f979a1d748a28303055a2e428adcaf5191632146178c67066a036c21d914522b630028b5c213042a01c407b801f016202a432b916b22db05540fe516b8b5e068a63acacd04462d0a615c437086a30aa5fecae918e630ac63a833d228a456c5fe5169a28a0d228b3c34b073945960c28212a2c71b5438e516190da24b64b1887881f303e400b80fa919710cc2cf857b102a4584496821d190a03648a28c01067620442288c8b22b630ba417c82f1195225e4178896925b167c2bd881522c21144219892d067a45144088453173e2f345e98b9101b6456e39d915a925b114c5df481d903a24b434e4bf1a28a3004111841317e1458657a916108a62a9a8b0c40304324504548515f812606240f8515da28a2fc420d8c0c9127251c4494bf1a28a07fc59b815317e1456e3ae82ad0f024566181893f22af25d444851558262009a8a9c5af0b9d45463c087e9229f25048a6c96b12d121964958864a29718fc2ba514987ce451e20f846aa28b033c8a1c42d040145060aa81fea27f1ac43548213030e06143e1513d813a07ca89dc3330eba1e0a89cc52b0ab5) (ReplayFast.packedGroup 6 0x100c23f88052522085294cc87911b6099c06d9260a52f0ab418152958dca0972949c3b7075e0a82948c0a9004e03442a78a44a51f11fc098928b0162009a945c5bf0cad4a0e2c6925986762b32900c78b0f51477e3c586e10f5144462018e218ce2085270fd27124dd384e225844f04e91186283850b05e211824e1ce13138608744d74e13842e088c4f7484f88920ee22a2c131033d118609a850b09ea143428380950136027403e8e13052e0a04100847f08c2213c1a2844f24f6387c10781ff0262009c92c85449c3f11fc05483072506009a427c201251211fc42780c503fe0d24222820f02623034013485388a6083a427c0d124b2114c2a2c0ab041e085433a840f24020ecc8f4810f23be41bc72944618652121c9398345250e213c230854524e611042ac87f503fe46d44298217044a46b45f2873b20da073c8884853a51e38847e18ef720aa39141c680d71645213e94384870a8a387c0ff4545a51e02dc9458e210a8a087c06b91ad16f2049c39e88530a7e233447c4545a5162ca45978b1d0cb21cf44278544a517085c1128bd7235a165439e853f109f23cc4b5884f024e036c945528fa51e085c1128ba2a51f2d1c946c21f163d4a2e9458225043e2caa945d29116fd32962c6859b0b2a329270fc47f0ab2031470f928b251a4a3c2c6859b1c424a4610b8bdca51f438c86f876921c14a360e78e21251a4a3c949876921664a447dc5293a16a3eec948c56d05fe2d12947c7d721d94a2e606928aa51b38fc71e8769181a3904945d28b004d38862c6859b16fd387e946810f1c3e1dd4710528da09641346068769004e413c945c133081e1cb415f52778dde1bc47d7424d846a00d4169824c9c27080404e8e13088e49da944c0a901ed4a1e05480f29c2704d4285850d0a0e025404d809d1c254a1605480d0a4ff02a40134e1388fe384c939927b250a0344013854f24fd4a1605492798cee0852709d14908d60f8493c849301a2496400f802101524a147095201803e4802942c40f0f220d6a941c87703fd49e623f82410156487401351ad967a085c5cb4e0fa00640143b49000826b11fc04a809b235a0d1c2108135088a11ac14882011c1e0bac93c9268a4ff19dc522ca450cad49e60ff813124db19dc109521d829e07fa707c47f05c249e209ad1ad084208048d6842124b20d1c09a850b0a1a141c061921d24da383a90ec347012a487493f80f2a4db0d1c93652818e1a09d293fc44322ba0a1418f5275902a1a42936d26d24ea04343b88e3ca4eb401c80087d11ffd49b63b9810f0ede382a707d26d021e0494707526da00a043472051ad8a0e142c8d682f18cde1a2a15bc0f7056e02a417851ad812a026c04e842d24f649cc23f820103fe030c01381312432201633b9272826b11fc04a809b026a1ad4216820103fe030c8d641358a16141c04a809b013a04d493a8805068e1084935c44708e12016348847f24f649ac23f880524d949d6283850b026a1a4423f8095013602749359274a4f749ec114927d844a270a93dca590446275a935c40b080e0adc93482b524d649cc0ff813101ee083a93ac5070a161a4423f80950136027493a842d24ee49e6606926d885a49b4100527788a649ca93ac5070a16143404a8347084211cc23882910886111417480c324b203cc709526b880e102c1a38470917f100446688be9157256c45552598b9207fa09ac47f012a026c2168201026a49d49359258a4eb20046065241829e477209ac42d0402030c0ff914508fe49a409a9240a4e749cc93a8229043e2c9293ad273165e08745b55273842e08941118bc6a4831ffc29786569c27490408781251c22382c3e28e12a4e319c4345494d92ca2532920d241021a38f471d87d11c8549be05480f4a4834904800526d881e49ae06181ff0266009a934c241056e009a933d249011d492e02d924aa4cb0e3c1345263888611aa930c6fb24bf11e4257511988fe1274008852ea0df41bc3e987d120bd41be83787d722314976089808a929f24f44a7525b8f921f1c82b52599002103a92bc23703660e5c043925584d2494e4968832a4a3022c437c86f249f259441a489d92a22272926c5b70cad491e91f92470115240e9178902a49711e4257808b2493236c923c9631065491600c801f01e9490e2b38b00a2a31f7c8a85241a00e1f14804478f8d761e3c32b523f88f208dc43c88db04d21ecc258523d8a121c7291dc6db0fd61d348a2874e84a308d48cb8250a47318c440c5237886e117291ac96d12b31f64415c82b12b148ce20b87e4a46311dc24644ab88f212aa917c96311b548b611a824c8fcb1f7c3f2522b80d6027a914c1130242047c6d452278fbe106c3f252258dfa1c72911c4770d86136c246522186ca1b1401c824ea43f21e44b188b2a43b0ad405780f2a4371e943f9521988a6084a90bc67708a620328b2c44b22c9485633987c11015484e3d187a10d75484620e873f0fd1483e223866f102a202c38284250fea1c9423a520b8cde482a29fc53f0c7e1512906c65d0e724542905c8152413111c40644758fe61fd43c586db0d7511ce23a840308e5481e00f80190cea03d2410c00d1042207a902c72b0a5d480e056854b01a147fe03c91fea2bb0d0c8ae5201834602a410751ff8902180438584c0a3fb18048f851fb88a2203a8fcc6c50499)) (q (ReplayFast.packedGroup 6 0x12fc3e184f30f163d349338f6ea6433d3498ec4f30979493e92788d0a4cf00c43f649dd93823d9c11f870109021f3c3ea8f711ede1b543c582830d763ca47b88701234a17ec2fe86570e564c724e4c2370df20e5c13449c18e02120427e84bc86233dac7b48f5708f2016c9339317011620f441d88c112422394440831107121ed478b89c11e7a0eb41d58f71258a3aaa4e0cf6900b64c5c045883b1242220418883890f6a3c5c41e88c111ca20d44b288d1125e11e49908f710dee1f242588f6f1ee61eb41418f29264e072c381826d264a1a744e489b90a123d3424683330e72270440989dca64f1c0c36a86350e394c9638f872126271d9c7b647b5846e1bec134431180b64c5c045883d1182239423c807d06223aac96293251ee10c4641d8921113e20d44b288d1125e20cc4b183111e7a4c943da9312a64b4c849828f16862311e49928f710dee48fc3e48f171ede1b541418f2908b61c0c11f82831e5209d417a833f0e7a1c74188848d1e994c9623c86ff264217e478b87c3046e1bec3c3869d0e424bfa991c48f1e99037e0ba800d040a028406f80fd1bd94c861418f29263f3dcc3fc931d8eda3db298bc031005a4c5a3dacf710df608dc23c8835107a20ec4b288c1124224bc4728881096209a413387b505ea1a7438f87211eda1bf43b3531b88a619dc4055319811e022c0d68031262f39b498ac5c51e99495611b81b9071a495404752679eae3dac7b3930f1e7a499c989c2871e2d499e7b38f5700b611e437d92e92626499a982c6ff26094c4e9878f3d075e1bfc02d81cd260a023a988c2f704cd4c3e02d847903a21f3c3ea808f1ee63dc47b7883d10761bfc3c588c11242239444093091e2e4c2c1db8eab0bb212c4379930d8ff23db2985c4790f861fe42ea8f6d0de612c2984c479046e1bec13484b1071217543e152679d5617640dd926709614c1637d823708f220d441e883b12ca2304490892f11ca220425882670baa0bd498252e99eae3d9c02d8f7125da236c4b1883325d14c1e47192f304cd4c163e186b10f0e1d9c34e87211ed94c0e2b692ff9eda4bbe3fc8f72a5db11e437b85d7096149de976927725de33e403780691eae37b4269810d1ece4c0c79452ef820e135c6f680751ead49de976805325fe33e4037806b00da01a47ab8eab1e2e49dc6f6810d1e524bbc7b393038b863dbc3e99301852e3cf297fcf6b020e047c6f68f2900e21da47b68f73061e1ffc90c80f8a5fb08dc43c826705ea03e497ac45324d94a6611b9298a5df08dc23c85d90962238c490888104ce0bfc7b692ef1ee54bb67b580531e9a4bd467c81071bda01cc03a80711e2e3d5c9768eaa85c706ec0468f7310762484440876925de3db216ec2e305ba103a97dc90711b94be614b8f28a5ef08dc0da838d02ea4aa413452f59e9a01bc7ab806d1e2e01ac7558f6b00a64bb2979c92111014bc6329855aa5db132423b87691eda3dcc97788831182239496292eca5df4b3c976c7f91ee117ce17280d10a6215647a68031091917be00780170d7e17ba004c2e5001117be7b586c305ca3d34004c55901a1001e2f985ef0cad000e03b8f1700f23d5c37d80711bda000c000800700120bdc95e8267040a220c46088e5096217542eb81a1075e3dc2975c0311e9a14247b384c3061a4ba60e6808e861b00b4736813100623d3423f92cb0052047c0838f291bda02a40138243048207e4207820b061a4a1a973c2f904cd4b9611b86f10d394b8e23b833f0eda0b047b58f730fd64b863a992df8a62122a3f6c4770d9a123a305c27104da146428f86d705060c467948cf905ea130c27985091eae3d9c23c805b03a2182c7b686f308b6047c047883d1076230449088e5113e12c492f833f0baa175c2b6876d05823dc46f68f6b1ee61f0c18b83110d621e443a787ed081d4b761b481448c1733e47b381d100b611fc794823f063637b4084808f107a23044728cf900b611e47b392dd09621bdc30552dd9ece175c305cf710c161e2c96dc7d51edd182e3b186ba895b11e410288e1107212b4046808f01b24b2c9378dec8c131824328860aa37701ec8dd52d98c524b5e2d78606a5ab1e2c37086baa58f11dc03284c90bbe4b149638178a5a7015c0bc800501194b460d9808ca59f0e5c95752cd8fae1f4479e837b1edd4b2e017802b1b314b2623c84b102ee4b1e95388e0a58b1bdc2ef84b0a587248441d43c18e1601bc25f43bf877e10241e052c1807e4a1295fc05d040e05da910c23524414abe11b92aea57b08dc17b826701ca4aee43e92b992a2213295bc5f7097d4ad6007819ea56708dc13392b1a4a60232957c6f100c609a225cc48109714ab611b812b035e0e3413492ab82f24aa643f92a7927a216a1c3c07509790e161c3840507094a96336868aa54705542e752a18bea12e294fc59f0ea94a7628286d70e394a6e9488c55083a2fba948c417082610545fc41a5889a202a0d0c1a5003206823aac6310d151d4e3aa86a10ea54a3e20188111019222e3ef865d0172484439f82d9100b25bc230c947111504d604a809b013a141c285813508c20bc42118804a4f725cc8c1888f919a223a4b4c79b0fca25a44b7896b128e2504445878102360b62402c40324e649b493d9273080e100c23f880503fa04c4013928f016a194c10a528f841a4a3a402d27b24e6) (q (ReplayFast.packedGroup 6 0x1be411b839704d221e44b18833011a06e418c44ada3ca3d5c97984ad1ee21b1c78b93051d564bac9718f66a60b1be411b839704d221e44b1883325a14bae380848125d54bce380848100624c82975c4fd256d479602d84ad1ee21b1c78b875f1d560c342568f7100b61b1c78b875f1d5608dc37b811f1e52041c0898ded1b3202a496f808d0352072c0df8f3d1cda07e409892eb23ca238a975c4790962227c2ea820b01ee068c18383a3081d4b7e11b883b23cb2484440826713830bd407b489f88f212c42ea91e501e91d7e23c8397258a1ed42fdd2f311c512b618882831e2e0a6479e84ad1eae17ec96f44ad86221bfc44f86d305323cf41418f1700b21c743af89c1000a4c5c97584ad1ecd270602c89c08ebf20d441e883b12ca2304490892f11ca22043af9260a5d3156424e489f8d8e3c5c02c889f1eae1fbc7b385fb25c70734999808c8bf7120437f802900624b2c7a686d709e612fc24e85fb0bfa4b862a78656a5bf1fbc7b3805903a24ca404652678dae4cea8fac08d005a39b2256c4ad1d55227e3638f1700b23dac08f8f2905323cf444f91f51ece07440468005248f12b41868eaa895b074437d8059071a17640bc92c910b624f425651f59ed61b1c78b8059023e3ca444f82991e7a4c5c4e0c1cb0119227e41d930512420e2499b47ef89021bfc27e91f48d8f0a0c188c11f1e5109d67b4827506210b7e18382df015e0afa34ac059071e09a443c89631066000404581d12669182e0c681f08bff1b347b743b180b64bb213ac6970d261b1c13a89c11ece0ec47b8860b1e2e01642ff883b124222041348267071e4d1479e460b87623dc413a89c11ece0a1c3e78f3c87631a4c363827513823d9c34b83b11e2e01642ff88351076259449088d1110209a41338389268a499c79e860124aa3aaa1d8d32504ea27047b381d1000220d44b288d1047e1af436382750e02120438e84f31e9a00c43668f6f0f161aec39387290c160ec493383b58bf617f432b43b187620ed4207460b8d7a1a543f787a9084e4b8213ac6931eae016c9238f570c164ba47b8805b0d8e4c5c045883b1242220413a8f1726861ed4794838f06330a6479e42758d7a4d3c1418f291ee2016c34a9317011620f446088e5258a3aac1438f3d047e1a4c25885d51076248444f883512ca234436386bd0d9a3dbc96f827505ea116c971833f1eda0b04392831906261d3c3f787eb081e202c09b8677034d4b7e02d9317011620ec49088b7106a259446886c7050e3cf498b86bd0e3a072c1c486cd1ede1af434a8f730fd6277435892df0e9927763f587a924720d7422a83d88c173d5c36386bd269a3d9c3058f1726a23cf44ee8f4d08fe016c35e82991e524d0c000808b037600a49658eab0ab24bac24e53438d2e1a4c41d89211102099c17a934293bb016c01886cd011627747b75351a69a4c3c7b3460ba64a08fc7b38f5700b601f4305534d80b61af434a8693262e492c0458835107a20ec4198965118224844b1881f11ca220442c84b10baa4d3478b93090f164d429a6d325262e1af49a693519ede1b349a7d23d1e994d3634b86950f161f0c1c4826d076e3aac0dc80df02564c762e38e6c8d8f3dac3648f4d08fe1b1c380931c8d8f1a4c7ab805b0d8e491e38186ff1e2e3dc49749317248d1b1e02d8f6b0d923d343638f6f0d7a48f47b3934b107a230447292ed1ee227763c589dca697073400049dd8d2a1a4c41e883b11822484472888109624c242ea85d913ba3c5a9a4c965125e1a7291cc7eb24714d1e8ec8f4ca67f07347b3533186f64c8e0df8e6c86233da4188932313823d9c9988f71267e3cf41438f17046e016437c85ff107624844408267268b0bd438082991e524d0e17c93391ed94d0611b805924cb1be4932533f93823d9c998933d8f9e3dc2048c7250ea1023e228840e8003023c0008090a66327047b3870109024cc478b80590bfe20d44b288d1265a4c8299dc4f30e394cc699289c11ece0744998800100ae024475588350c020edc4b288d124cd4cc64e08f670bfe20d44b288d10e021b4c998871ca6731c943b3533791021ed2997c1d723c11d7e37d823704ce0bd423c875ea6473da499183108c170744047883d1182239499782750c161c72997d2ed1ee21c0c23c83b71d56176425886f31eda1c941368766a6473d5c02d93231e7a0a1c78b82370df64cdc1339339262e4ba47b987f9265d4ce637d823700b64cdc13382f508f2022c9258835107a20cc4b288c112c624bc472923f1ee21d7e37f93090d621e1c34e875f26254cde02d8479110621e4460896311ca20cc258808f0116186c99ad3171ecd4c8e02d8479261e3d9c98b808b106a20f441d883312ca23044908963125e239444093231e2e08dc37d926104ce48fc7b886ff26121e1c34e875f25fd4c8e02d930f1ece4c5c045883512ca2344381931708f21b4c91e932293bb1f0c1db8eaa86233da418889c11ece277478b80590bfe4cce41a896511a2472c998c4f3265a3d32997cf6d05320be4794532d88ee4caa2ffc7010902023c04581bb005200c49658eab1e9a13cc36b849d097e16bc2a785ff0cad4cae018848ea65320d44b288d11076248444080590f9e3dcc7b8932707120e3493386011d554c9e11b82690dea4c324eec9dd264b0a1c79e49dd93ba3daa933c7010902) (ReplayFast.packedGroup 6 0x20f441d88c11242239444080531d563d5c23c92c51ee21bfc9598f170df608dc34a829904ce4c2479482f50d620be4989530b83523d5c67c869500a64cdc03881df03ae37b47b38e6d020e00b4044883d11822394976930aa66f3d5c9598f170df633e434a847900a63aac99b8f670bb212c446d8963106606a4188c2990622000299bc1a9262e02347558479107a230447292c51ee21bec41d8921110208dc14c826726aa3ca2959c2870d29227e227820e8d2b1a54049806d1e7a01ac755806925663d9c0de8095113d4ace049806d00d201ac7558f3d0a2a06d444fcf171e7a3aac1c68ded16ba0a6c79482f7266e2d0a34acf3d1eae014c67c869525663d9c0e8889f1e2e4b6c75580711bda041c0388f570df633e423c8053000220f441d88c11242239444084b10f6a17549a6c38903424c3e2299278a5b7176496d489f99f2227c7ab8cf925663d9c9878f3ca5673cf4029934d00ee01c478b8ded262e072c37d84792566023417a82ff107a20ec7b688c112421bf44728881096249943da85d51ee20e249adc7670d621f0a9a6d3171e7a014c755934d26b63c5a9a6c1b926994d6e79e8eab03724c5c23c805300e637b40838089107a230447292c526174c0c97fd2ff1ee14c0e379856d24bd1a567ab8053261601dc0388f171e7a33e46f686951ece4b7c7b881a9020e000441e88c111ca4c0c93046958df608dc0d493172566023417a82ff107a20ec0838f6d1182248434a86fd11ca22047b8930926b31ac43b352db88f24b6a985d30b1ead4cd6222820ea6173aac0d48cf91e7a11e4029930b113e3c5c37d822f110621e4460896311ca20cc258808d0bb24cd2985ceab19f23cf4029930b1e2e01cc1418cf90352000441b895110d23ca46f68f3d040e4d5e22d822aa69b0234929822ea6171bec92a52db8df64d34117489f80e60a0c6f681091e5108be1c687b480ff3da403f8cf926a608ba3f7c1e30d8f010404f422f8fde01fc67c8f69053a3d5c3638f3d25b63aac23c828905363c5c794823700ce1bec985809f0a2a1c647b392df1ee2227c11784b111c62484440826726ab0be497f422f82623c5c0338f290baa15140d1820507121ed443c896310ce073c22d8613045d227e78b86fb00ce08dc7948479113e12c4471892111020cd4133533b888e452244fcf671cda3cf40e48f1725be3dc437d80671e52175430987d51ede1e2c086845b0f8637b41c487b5110621e4460896311ca219c44f8205045d4c2e01f81191b314b6e032847905123c5c37d838d0f6a21ec44189651182215447284b10bb23d9c28a809f0052010473681af26751b1e7ab86c71d5607747b38f3d05120a6c78b8f2925be04640868f711b3237b437f80a926160e2496d878b0f86061c07a52dba5b63cf2985d2df1ee2019c3da8883118223943ea80f51ede3dcc0c2878b26151b1e79e8065035211e4144829b1e2e3ca411b86fb071a09a4441887f118224f4472885b096217647b381e31cda043408c812b1bda366436381748fdf01fc67c8f690fde4d4e24087010a0212f296fc06725bd4d467368f3d1ede0e141b48b4e8fdf01fc67c8f69053a1fba9a7c1ab1cd94cee09581408fdf1fbc79e933b0a2a073c7b3534d8bf612c299dcf3d0352027c1e783d707aa010499d8ae8a563112c71047ef9eae1fbc35e8f3d05120a6c78b8f2925621c6428a850d013a3d9c7a6897b12ee1b2436687cf1ed63dbc7b8878b0d761c943948f6d05f22a24999c451063d4ac699992b11d554d1e3508766a68b1f247b7534395ea108c0fd533f884611aa99ec6ff26794cee56d8af5069e107c1c05337909e1124206831ca66701940b08f3d08f20a2414d8f171e5208dc37d838d04d2220c46088e5096217647b385150d2d4c865ae84ad08b62d8a3f7c7ef1ead4c169438deca5e71f247b847ef85121fbc7558f170df6019c11b8f3d05363ca495885150a1a027438d8f671e9a1f3c3ea8f711ee63dbc979826705f24c32979c78b0df6019c23c887b1106259446088d111ca12c43098a99091e204401d87a902be39b2958cf3d152207747b387cf0faa3dc47b786ff22c5491e203831c8fdf3c5c37d80671e7a11e41c687b51106230447284b10bb23d9c28a8f171e7a0e340b0829b1e521a5e22d8af515d212b622083b9080a11aa18cc03b0256123c0bc88cf04eb258c42c407f9ed209d492384ad00fe3aac975933e80ff491c25693051e7a0a1c78b86971ee201fc979831906211a5e9828f3d03521fbc7b381c7037639b475581310c020ebc0d144ada562491c25692f30d2e1a4c1438f1700b2023441d89211102099c9a28f6b0d924d1a958cf3d095a491c979811f1e524c84141808d1e2e20ec4908881265249947558f7125e61c0424086970d26180425f84f31e9a1b347b7878b0f860e241db8f1700b24ac413453298d2e1a4c992c38d04d14ba623f804b25d1491e923933f095a06fc73685ff8b8a171c2ff8f4ca53317e41d781a0860f0c1c20752479eae491c188437786ee0dcc2075247895a1a4c14182991e2e3cf494c8005262e491c7b352dfa5da17ec932529980b602344198963253237b496f80a923c94c8602c82831e2d499611b9264a60b06e40e88eab25d63d9a1d4c3a507520b72971c791081d1b1e102926e895b12b402c86c71e2d47960898d988633)))) (q (q (ReplayFast.packedGroup 6 0x8dc973535d80f212ea9aac7c51edd4d162788f4ca67b1bc49845337815a195a993c075234913062608f66a4f301c493c531f8ebe4c6696e8f70a6271f347b852dda5ba000a979c7270cad4aae736802d24cf06fc04644c18652000c38882a324ce3aac03b92ab09021c3c2fb84c0a5570ca400187110552499c75582a300ee08fc67c8f5708f21bbc26b805b25e6146c23f92ab2626175425888db12c620cc0df8e6d0262013c08f802701164b2c0568006a6274aac1d581df00ee4c4a955c05b0006135c37784790756077c03b92ab096217540d18129026239b4016808d106a4c564b2885502814bce02d800309ae1bbc23c83ab00ee4bcc98c85d50962236c4b18833037e39b408f808b00624c5298cc1df2627068c0989322a5e7016c00184d70dde11e41d581df00ee4aac5ae89cf096217543d985ff0c72068c0d08f71002604e4338870d0f86474432b85d10d4607f42a7849ca4cf33e40d98cf900ae0ca400187110546499c26192f3090201ec38784f11e9a11dc3618031011a20d44b288d1091a14c49898f710bea1302989c0030f8a1ddc3b88f731ede3dac7b693118db61c94985c7eb0e994bce93384c319f2015c0018f5708f24bca933ccf90652000c38882a324ce015c001847909ae4bce95592c525d73dc496ecf730ff24ab63b88f6ca557000c26b88db12c620cc98945ff8006135c23c85c50bfe3d34018848f2533493c0465267a3763d5a91ec4c323813da603c92ea8b7716ec32b48b3890201e430084be8d2b018c95644bd8e02007624084bc800700747b487010006130c2408695097b01bc25e46958d2a3c5c67c8059003a3da4459807900ea3aac6f6923d0dae3d3401892671ee21be40839256a4cf000c7b486d71e9a13847b3801d0e02120426192a0a47b00747b48701109a000a459c01d0006130c8e58f688d2b3da400e87010902000c26186949133120434ac07b097900767b4869519f20a747ab801d0d2a33e40368f170df601a46f6806b1d56014c23c8f691e7a08bc44188c111ca226437e86ff1eda3dc42b685df0965226645988991e5122ce34a8cf905363da244ccf3d1ed222cc7b8923d113122ce7b488990da64c7c7b548998006130c38e8f688d2b00740298f5700063da426a84cb1ece3d3498b85c30b8a3dbc73688b30dd21c0c37e86ff1e2e3db47b882370f923cf49338f2905f21a541338eab10f201c44b18ded106604248f3401d9eae000c7b4801d11323d9c26a829d19f1226693388989097258c425526785323da244ccf69053a3ca40018f6919f2016c26593171e9a171473688990dd21c0c37e8f171eda08dc17c826710f2258c419811f23cf06fc043469580b606b409586949133226467c51e583be4a62433c01f01f91a561cb85df25561ed200ecf57003a3cf47b38f69267a3d9c00184c71e9a219c7b4401d9eae3da400e8695053633e234acf570d2a3c5c0338f3d0006130c7b484cb262e3d3436b85c51cda47940e28ded0e3a1bfc7b8926510f2258c4198107010d47967ab86951e2e3da400184cb1e9a3cf498b80671cda071445986af0dfe3dc4932887b10f225944b188551066021c8f2847f009602a401385c30252479c0a248b39eae22667b4800309963d34433c6d7109b130c38e401d8d2a3c5c37d8067046e3cf423c800309863da4794926719f200740ee88b30d4a1a9c34f86a10da63dac4338ded05ee4c2c133887b10f221f44b2896312a2234444c884d25ba4bcc73681310082009c05092bd01d208142b691b51eda1d9c22682bb06394bce36b8f4d0d7a00ec24852dd88b61cf419f48678d2a499c67c800309861fbc7b488b30daa3dbc34f86a3003a1a549338cf91e2e3cf4794800309864bcc73681dd00ce17e43e183890f6a21e44b1886725b94c2e081809f007e3662459c69524ce33e400184c30fde1a5478b8f3d1e52019c00184c31ed239b48b88f71071e499443c896311661c7422d81c10d561bf41ec8f6d0f920d747b98f6f0f521fac3b68f6aa5bb027c008803f1b3203d4102845b0382046411552b38cde1a3a00ec69524ce33e478b8f3d00ce000c2618f691d5608bc43d896510aa4acc96e86d51ede1b5c7a681af00760072959c6951e2e019c79e8eab24ce33e437d800309864acc7b885df255a4b763f78e6ca567000c26191711ed1499e03e829e8d2b499c34a8f66a4cf000c7b484d524cd1a567b4869524cf0a2467c46959ed21c0c34a8002a47b1b549a248b992ea22e4200469589963d3403fc6d72479007609592dc80073da403f80030d2a01d46f6806f19f201e4755807b1e2e014c00e931124ce3d9c0dd8109000220d441d89651242234444093090d264cb444f8f4ca4cf4c4427e870102124c6441d892111024c2437c92a11ee11a5603c806f00f633e402980751bda3c5c79e8eab03720e3434a86f91ee2227c7a68031011a20ec4908881264e3dca44fc70124cd1a560839254800701fc7b48695053a000a188cb27113e2d0a001cf6900fe1a5467c92b31e2e3d5c37d930b0622000c98852798bf249e40d0400380e237b40298109261221e44b1883301164c5c0018f66a6230a647945309846e4c42188ccf91d5606cc9598eab1eae3c5c37d8cf90d2a014c9848f670bb20c42989c11f00010c4623c84b111b6258c4198310a61333e498b8053011a) (ReplayFast.packedGroup 6 0x4a1c7b882050bbe4b22257c26d25110c366cc81192685037e67c800301be130c27184d709d63d347ab8f6708fe0c34029805900ae3c5c755870f256d0c3667c800301be138c7a684eb1ece171467c800301be138c7a684eb1ece135c7ab84c3061a17dc23f935c861b33e4736802d095e000c06f84eb1ece135c7ab84c309823ca4755812b035a20ec2ea85f51ee20c340bc885b127a21fc95791bb1e2d20ee0018cf901be13ac7b384d71eae138c7a684c310f23dc48f2807500f637b478b883b259d47960018cf901be135c7ab84c309c63d3423f84ba90f311fc42ac70b254120ee43c89631066021c93b80ff0dba4ba46cc44af9e7a33e406f800309c63d342758f6700060b8e3e985c31edd037e67c91e51e2e01648f28f17107612bc06f8f6719f2000c3e587d11ee23dbc7b986010f163aac42a8e6d259a17247a6803105c63dac36d87eb0f5147968f292aa90ab06ec001802d26c604ac41a89650ff2234442a8f6d11b63d3496987691ed54b4e3f591df06ba051246dc4770d86123a41dc4af0baa037c7b38cf900063d5c23c86ef00b612c446e88db12ca258c46888330fa23dbc9b18e6d000617247a686c3265512be95580df1ece33e400187cb0fa23dc47b78f73258a3c5c11b86f100b24b4c75583af23a21fe43858f6d1eae49e423c8ded00e24cbc7369363107a20ec460892111ca2204257875d04cd4b4e00187cb1ee21f447b792c51e2e01640dd92d326c6023473680310b923d32969c003258a3c5c378883d1076230449088e511024abc1c491d10e163d5c965c47926c14b1638683ad23a14aae06f91f5a6be3d9a38fc079234117ce03d91a0861b0e5c2f940df800633e418685d501be17d47b885f71d561f3479e84c11e5209fc78b92cf072e21e443f8963127a20cc42d81b325a50c362608f2919f20c3438f80590be524be11b82ff04cd1c7e38f8cf9000624bc7b887c51ede171c955492f8e3e037c9658eab00f20c3467c83af260e47d238fc0df25963aac03c830d19f2000c41a883b258a25944908f17125e234444082370de209a41c4932f1cda00b49778f7100061ebc3e28f731ede1c7c97ec5c31e991c7e00184770d86123434e85310e3e1ccc7b586db26154bbe001870b116647442788f6f1e9a1b04972c477091d4b2e67c92cb036647d2965c0df0902000c41a883b12ca24844978881258a3c5c11b86f1259e099c9578f7107121c2c8e887c31ede1e1c36092ef1eda0bfc3ac8ded25ca01d423b9345097d4b168f2830d80063cf498984c11e5233e4186805900ae015478b8eab1bda0c242ff430d861a33e40e591f5a58a33e2186c4c11e5233e4001830d00b2015c02a8f171d5637b41849366861b037c001883b1242220418693130e162776001885925de0e241db8f6d1e2e1bac45bc23704d10c3606f8cf91d5606e418645ef846e1bc4992430d9076248445b88810902000c3e987cd1ede3dc47b9870b0f16216497783891eda4abc78b807b097e1da47b586db13b9037e67c8f5700b6037c00186ef08f20c342ea84b111b6258c41991f511c6248444088dd12ca23442608f290bde17e49b68f710f8a3dbc7b9846904fe3c5c11b826907124cc41f745ef9d5633e47ab805b01be000c3778479061a175425888e3124222048f28f17046e099c0d985ee85bf1ca416f45ef85ea000c377847919f2016c25888db12c620cc46e896511a200040468029000a4b2c96485ef040a035c98251f5835207948fa51e5898209fc794430d9eae037c8f28eab061a3dc467c805b00061bbc2608f290f8a3dbc13f8f17247e258c41988cf26da06fc98e51e5861a3dc47ab80df19f2016c2608f290ebe17ce13f8f16861b3d5c2f992ef01be47941d7845303be33e402d80030dde13047948f6d04fe3c5c97e830d24f237b40389307a65e4c8a93cc23726060bfc983430da4f20c3297ec0df09823ca413f8f17046e33e402d80030dde11e441e883b118224844728881095e4c5c13345f389823ca47ab80df04fe3c5c7558cf903664dbc67c805b00061bbc23c84c11e5200040468029006200b49658f4d1cda17247b786c11ee6041c6f692fd0152258c46785f31ed61da4986536f846e33e402d80030dde11e441e883b118224844728881095e099c9779316a6db33e402d8479061a0004046800f0bde4b2a9b5c70526714c5e3ae8f6c81bf3cf467c805b00061bbc23c8711054a037c2ea84b111b6258c41993171d5601dc9b5531780061bbc23c8cf900b612c446d8963106606e4962d3170119037e0018711054a3cf467c805b09823ca406f8077258a230441e936b83960c329b4c0ff01150c3602d830ca58b000c47292c526cf4c4c2ffc077047e0edc94040df9e7a33e402d8eab0372037c046802d0bfe39b2962c309061637b49818f6c8bdf13047948cf90006005c2f785f324ed216600187d30f861e2c7b740df80061c441528cf900b611e4755883d118223949628f710e1a3cf40dc87d31ede3dcc3c587c30ff20e24139826d1eda17fc67c805b107a230447280030dde11e4257883312c6216441a8965103e3cf475581b91cda00b409580df0eba07a44dc52ff85f24bfa260c4c100064d9696e9364a6bf4d7c00153658f963dc29b1c02d038e0232186c001061a02328f0c077075647829b0c5d909614d7e3eb8f3ca5cf)) (q (ReplayFast.packedGroup 6 0x25ae37892f692cb017c95e49638fbe48324adc6f324f1254e03392da9117107444549518e4a48ea4a3c41d230509a623f8268861b01dc186493d80b24c2249bc063265124d623f92d48ebf019c3af422f80ce08ba499c7c524b524c611a91f892571f7c9084929a41e482a125c2350495092611a8248849f08d4127448988ee1222245c4770915124623b849092430f14534420983ea0822135c23704d5098e11b8262896311e42584267846e099a132c23704c9217e227885e8e970d043a5491f8fbe46423f3c7df0fcd12ce23c84b28fd31f7c3f448cd89be1232458c8cd116122ee49588ba91ef24ac49448c1925623da42ec92b10b920f6460883c904b248441248e39242238a424c9211091246e4a3891a814f251c05348f5928e23d2476c94711d921464a3885091d7256c47548a592b6229248cc96b123120fe4b5883e904725ac41148f392d623ca391c9750e4522f64ba88bc914f25d4453491d927a254a435c93d10d524164a8890490d32544434484392ca210a40dc96310351c8e4998722923724dc3914919926a1c8a34ec9310d39193e48e864e917b246432748bb923e193a41fc91b0c9d100645e8400904722ec20040a7907e029a006c8230019206e40d800c904b20940064f738d621d3a7b8c6fb00ce3dbe2b3925e9edb1c1c25c4f6b80c24c0a7b3c62525491ed603387b4878312041e043b189aa0ec21c3c481070d384e11f8e129eaf08f494a424d8d9609327a6c06724c13cf6337928e9e2f120c9024eab88864572736c079239d22ce03c91c8857f090415f452f890614ba12ec23d04b912fe24084be86b7090c1ad449d88fe127242dc70b116518062269214895f01ec8cf42df88fe4752134c5550939037e206840b0775000e0018f5704d2019c78b80df05be0a1425744bb8b5e180a257c4af1e790c5e0be80268007037c16f806b0902000c7b384ff0bee12ea001c2df00061f5c3e587d11e7a3dc47b782f38c0247ba16fc0df10b601b475582f300ca3d5c38791c1000639b479e80df1d560bcc0328f5709fe0b7a179ce6d062d0bb6176840705e53ca609f81ec9cdb037c142885a9bdb13d48e0485b9d563c5c42d8f67000637b49b28f289bdb3aac78b885b1bda3d9a4eec06f2349234626f88da90b7037c001806304d20b8c7b8885b0f8a3dbc0d5931c90b7037c031826905c63dc41cb8003255e21fc49e885b11a205e40958e6d0b8e4d52468c0df09fe01bc24085d509750c5e18b91f4891b00ec46d431781be09a4001848d062e216627f84c180de123e38391c0891b000c06f826905c63dc43e68f3c85c713fc24085f5078109a60018717000609a479e82e309823d9a171c2691e7a037c97c88d104d23cf44ee8e6d091e000c7ab86ef08f24b747b887c51ee63dbc2e18f4d00760b8c78b8771247e3db44b188cf091a1ddc29893111ed50b8e171826991a209a40018f570fae1f4c1e78f671ede123c2e18f4d095e3c5c42c87b50ff639b2257c0030fae12bc7b348d184d23aac468934e9b334bec92f48d191a23ca46f68d991ecd37b606f80030fae4c026ccc8d11e52037c42c930091a3000c38b8eab11a23c5c98f8f5691a3037c46880030fae21647b342e385c63cf267cc6dd25d121e6224914a8d830b0405d430d82620c32247c0030d821b0c97e8f6e84d3000c1348f670fae1f2c2478f3c84d3000c38b826901be3d5c43c8f1710b23cf44ee8eab0ebe3dc496e92f89107230444149dd81be000c03585c71ede1f147b883af0bf24cba43cc0df10f223461428f3c90f309a442cc0030fa6171c7b7483b871217540d1430d876e068a134c00304d20c34260c7cb091f3dc47b980df00061fe418bcf6d0ee24be2186c0030e2e09a41868f171eae39b400180df052e3ca418b8f6f0f8a4baa18bcf6700061bbc23c85c31e9a1b0c01d83170962123c46e431781be0a5c794823700061bbc18b87b504ce1ecc97f43179ece170c7a680030d861fea186c26905c70a1406f426984d247d216fc7d71ecd09a679e80031eae09a426482e31e9909a679e8e6d00063d5c37780df061a3aac0ee83171e9a1b0c2608f17046e1f347b885f90ff62774134870507123db43b882df1e511fee01d847910f6123e4b288d1091d0b7e00187d31ede3dcc2fc80df03ba01ac0d0885903461fe43578013026e114c3fd8f6d042a1da47b5809f05be48e4233840e89830c3475584c11e79207e00880f68983000c257d31301be0a0400187110bf24a4c3868858862f037c2e1850b26a10c3679e8e6d1eae037c2578f1700da39b409581611e7a000c7ab86ef01be0c342578f1705023ca418b8ded021a081c96485df1ee21c345428391847e384c107431781be39b479e84af1e2e0a04794823f0256000c18b850b072112be00184790bde1f4c43d8f6f12ca170c4688f4d0d8600ec24743919e9a13042578391258d13060018389258e4c6218bc0030e220a8411f8f291e7a0c5c5ae8391095f3dc4940831b25590c5e548826d066a2d0a186ce6d02563cf40018f570dde11e406f830d05023c5c11b85ef0fa64bdc43d8f6f040a081c4b285c31bda207c7a6803b001a028407a430d81be02747368f3d00063d5c3888f290542116c186831702c237b4086820715ea4cd455343178256058405484af09820c5c93680f4898308fc00186ef2502) (q (ReplayFast.packedGroup 6 0x2c0698184ad10d62c040014e5f871249e2580c2971601375e79585db1e69165e757876f1d6112b600184ad0b2e378c03684bf05124aaa2cbc86b095a376400183910b2e397c98092cd0b8a375c2e18df51bd61bec14e8de7070a06bc1b4869509422d4a72fd2ab1be24a841e085c31bee1f146fa44ad895a0a24256806d097e0e440019275008a027a256c00310d64c0c94a83910b2e043c72f829d095a3c547888567248512b672f829d05363a9c2b38f3b1e4e0e340da845b151a12b45474ea79cbe0a7414d8eb323de33e4753920e9d67490c9544ea78df6490c79192d5251d397e14e829b1d4a3a9c75185c30b8a044472f8eb3070a07045455295a606000c956886b25ba4a5414b92a5257a04441038585251d4af637886fb1eb54ab678a84cf1e354a560019303255a21ac96e8391071a043c95692dd036a081c54692fd1509490e0da91e5821e2a528c1c2f723c91a5e088928e8b2f000c2cb92951bde4c042668dea8b2f165c00193032625165e001886b07224c0c97b92ef021e081c97781b523062a1414d820f25fe111422d8a8e8723490c1c8930310d6165c001869725770a2495e8df08d2f079c6f38dd90006378c1c692bb1bca457434b52bb800637ac0f18dd703ce379c95d829b1be14aee03285ef0fa6473c43d8df5120e170c6f4803b0afe488a1c8d2432606165c435839103ce000c1448b01a5763aa479d8f15021e081c1c68aa725fa2ba21c8c00303c6079c1c892bb000525ae21181fe87233aa47ad8e6b1e760174095810f040e25ac78a806d154e0e443848b00a4874c0c9218deb10d637646f785d9261a165c001829b22ba2c0a975c06125d63a82986d3030b2e06a44358003248637646f8930d1bdd490e981859710d6490a97ccea100be3aa4975d2611d45490e00192f9021e081c921930725d54c5e3eb8deea5f34aec75452eb821e2a9a8e7c38d24f1165e43580030b2e4c0c93a82892606473a954cf3b098a3ce28e7cea7259a473c103810f24ea079c0f181a900ba4bac2b38e6b1e763c5414d812b071a3c9c0ba82f72552098a975c8531555165e00192f925d64aac6f584cd1bde18cc0f181e70b86375c6f38df5070a0da498b920d0b2d4c5e36b9224a5d701bc8a592eaa5ff3cac2668f26a5f34c0c97f81e3000621ac9778207021e214c97c52ffa60621ac001931703ce170c31992fe8b2f317c2cb8adea5ff4c64103810f10a64bfa98cc3851d523acc087856715bd4c5e981886b000607b4989c29d23053a9e75484c51d4d4c4632a855ca3eb194c3454d998dde159c03080371b3249da75aceaf1d4a1f3475a51cfa39e01bc8a591f51e9e136c7ba530d9bd601942ec86ef0962238448b867d0c453ace72f8ea506d23aca983c67104214c163eb8f3aa4872c14921867d1eb148162b485671ebd2c069028b00a60701bc8e15211a4223d1c3e58f40a60301bc8a552ff9556160c55752fd8896083a97cc0030b0a2aaa97bcf3b099a3cfa977cead099a3aa2975cdf1252a079c2e18de70fa637d2974c52d01694b7675784cf1d514b6e1038eaea5ab081c75252d3871a0e3c75a486b90d64b3e020803f03f94b366f584c51bd14b263bd8de4a57b1dec1408de4a4eb49d47ad84db1e9547d627284d91ea121ae035800310d6470c8fa829b05120a747918f111bce3cec08886fb00be0bdc2b3826724c221f426292b91e7203a436b80a3093a36542ac87791e8547d6035800310d6470c8fa92bd013d4b1e056854f1e2d4af60ed8de71e764aee2b3810f16014ade02f933ca55f1bc413352ad9e82133c79d52ab9be2133c6f552a59e4e133c79652a19be2136c6f452959bde13946f8528f80be0bdc13392bb01d54a063bd87731f0149e67a685fb0f6949de29a9222a4eb133c2628f50a4c31bec17b925ba3aa3d3292bc6dd093948463e792109eff1dec3bc8f7ea47711241dd52118fae3e12907d2111e4d21ae03591c3000621ac14082892476027c8ae81dd241d48ee4358289050201ac8e180032306077492b84cf098a37c47a885670b8617147c183c31ce20e140e0923aa4af01ac8e1919ea47f3dc437d91f985ee47528c8cb6f190a089c651486b90d647e4001915d00d6470c04f8b0103ba48fc2b391911bca19f422d8b0524ea2bd291fc3c31e4e3d6422d867d15ea48e4582486ba3f2000c03591c310d548ee1b48b52a32345741e19190a4732054239486b87860a848ae806b013e06a40ee81d5239e1b5c24e853110d613348c8cdef0ace4642435d15d1e4e37ac7ac8e6b08b619f44358d9719f248463bc8f5c90d7028c01980bd046621ac42351f9853647e4908521588520802908c06b2386000c04f81dd242a043c90852158006483e9078b010ace48466f787d71be1483e7ac87d71eb5481690692049b07043c08d8d82a41b159c2b28df2a40b37ac7af810f0ad22c028fcc29b23eb01ac8e180032306077404f51ef8b8a07f28f2c0e92576099a8c1d1831eb2133c7ba51d591ca220c13351cfa39e3d642628f4ea39f13642668f4aa393241c2468f24a33f3c9c3bd8f5aa3233cac1508f1922960bdc02f8f590df6099c3bc887d11023ddc95c88e301d2497c05184c51b3633e47a7518389ca13347ad44bf8e1e12fa8aec10f024a37928a5c701097d037606e8820863306c418c4a6980ae495a4bac0652591) (ReplayFast.packedGroup 6 0x39e38691f08013039c00492bb00050b8617080ab8e5202aa256c5d909590c463bd876f1e610af615e86ba81cf002414280e6861b1f3479a40e78006043c25f856700120c441448281013a039c3bd8f4116de0c347c287c90ff9039e7968f230f9a039a5b7d2431d5d0c361868e7103822a52580c6a90e9912fe1888003160212fc3bd8bcc815702ac15f44bf801212fc5b782891eb512fe004871116de0a1425f40eb80ba03aa5e6cbcd1eb614547ac4bcd89fe14047ba4b01960200225b7c00900da4682580c06d050246847934acf888a11c24adc6fd267121ae3e88f328ffb3e0c7c38f7f12a24a02075c20701d51d7e09592be897f4c147ad44ad837a2a5a0e4c3a3034504e603185ee816b1c1c8d240098622130c00180090a2a140414d8719053a02d47888f0f1e321f3c78f8f210ff21dcc78e40b5800602d46f38def1bd61f543e78df51bee37e43c587f90f86483472f40b58006017c05a8f59247e3caa05ac003016a044417b81351e761f3c25f8f650ff21ff49028325159d02d67938f2325be21ac25f40098622025404e84c30006002405a8df11e363cb409a8f5b09fe13d4256813903923c6c09a8f5b095a4b6c34b41398272072637a86f91f023e143fc8f8682731a5c1028139033d04d602f923e816b002418884c3039202d46f18de512b637ac3af813492b713fc6f787cb026b37dc6fc87710ff237ca05ac003062200240e481351d620c44001877b00ba130c793875f12b612fc05a8f308393002400192c900060c4400482a1026a130c75381c91d610f0630f8613152d07260018eb30006130c04e81c90de202541e08389265e068410286971e4e3cac7338f710a16472446e48df9e6e3cbc4a88f328783130c93c919e83931bc43e583c10342081425f886b0d2e15a42b381c890d7017c7938f3712b6165e3fc8f30897f017c7b1923f1e690f061c492931ec6159c93c413589fe04d43bd8f2a826b1f2c073c76f0ef63cc479a80b58ff23cda004c311012a130c0018297001202d46f88f1b1e82039c7ad84ff026a3dd2073c567239d03560b68820816b002414b83110986000c0738de31bce0e3406a80b51bd5039e00483110006039c14b84be81cf017414b84c301ce0f0479d875f12b63d1c7a287f91e910f0604a84ff1e7e04d68d3921081cf017426185ef1102238c7b887d701ce13fc3e6876f0391002614b8311013a130c00180091bb2378c6f88de7016a37ac9a680d58f9a37dc93c920d0ff237e205ac4ff262d002614b83110986000c0048ea11d4a02d4754856724f2165c96987f91d6d02d614b8095234e3ad2004c2970622025404e809b0986000c05a83c10012145c09a8f5b1e363d047a884790ace01847b88237257a49e446e88e50712220c0d18267025204c4738803b104203541e78a94826b000c09a84bf9e221dbc3e68f1d1e421fe478f413580064af409a8f3b1e72159c7b886c324f223741c489070346007c09887751cd23d0c01d82e5097d04d602f800310d6068c1c488b7110204d44718f710fa6171c7b0486b80be000c0988135269a22da25fd231091b14c406841c99ec62f347af413590f6220448388e31ee23d2c2468e6a80130f0405a82970622025404e84c30006142c0048f5b1e363d047ba856724f20e240d181311ce2072409a8a9480130a5c04a809d0136130c00184bf1e763c442b392790712068c00f80090eea3d0a25fc50b097e1f5c78c44bf8a16025404e809b0986000c3eb8f590ace49e41c481a3003e00243ba8f7687830a5c1888095013a13fc1e08f3f23fe48421e0c003078212fc0e78f74897f1f5c07343c180060f0425691e4827304c409c85cc87831f5c3e691ff1ef5039e3e68f7b1efa1fe43b78f78816b0a5c1888095013a130c00180b5097e237c4358b0101ce3c546cc8f1281cf08dc07383c108ee3d2a580cd971b2201844ad8d9f0f9a36843fc8da28783028c02f92bd01ce3d2c01b83c090d7130c04e84bf0a161f5c43548df9e763c440738d9490d73d6478c80e71b3512fe7ad8f1b1b3a039e02f80a3020a159c7b8927911be0e2495c81a1040a039a05ac2970622025404e809b000613fc05a44ad8ad246943838f8087832f3c467892d103622dc09480df8712068a05ac481016a0f0409885450346112c8d291ff042a1abc06f8653238d0f061e08e6f039e39a21e0c1c103863cfa05acd83090225dc1c8819f0346009c22591ff042a037c32980b4872304c40fe431180060c4495d83110512000c4358391095a0c441e0806d097e0a141408b011e4e2dbc79d4bcf806e49da5e6c7f91ec92dbe10381b508b62c9c99a8b6287833abc140877b1d450c46256839110d60f041888bcd053a378c6ec8de7071a37940da93209603000c2b38b0116dd0c461c8800310d612b41e08bcd053a0c442b392eb179e0a7478881b516dd2f3e0309261239e3c8a188c29d26023c547938f3b05ee3aa410381b506212f3614d83c0960332840b5816918e64bf45e643c196020f046f88de50ef6000a1e0cb011be221ac2568391000637646f183c11bd60a5c6f381b5052e379c8e7858d15210f061e08df70f9a0a5c6f34b01a60612b41c8886b1602000c5e78eb38ace467a5e7c0031d4e081c8cf8b6f179e083c983844523212f3e5e7816b24f23c6c758c77b1e1d3a9e754856725f1))))) (q (q (q (ReplayFast.packedGroup 6 0x1740068dd1007e443c03090251bce3f2c17b826710f621fc48392a71bb2027c0d48e5f214e1d7c0f085c920dd397e4668e5e9bcf368c8874b038afa2a52075c10d01d525d678281411cae00346e8910f160625d42ec805d007e018481282f70df6379c89191f91d5d1d7e3af8e9c9d5f1764258899b098e37ce87b90a70dae09a26f3c6fb09a647542584b039e0a176472b805d00c240942618b0322461bbc25888e51106379c9848fca9bcf2c0c8918da3850a3682581cf051cae144c75790f693831dc489147fd8ee240920a0c00d1ba23c1488781410ffa25d67e5828505123ad23fec4c30ffa43542808de722451ff603180a900d2176437d84b111ca220c3fe4141a21e3c140068dd100d200fc0309025013e06a40a0906b050a0a741f681e11f96448c74e86f102560fa486a860909a617645818c87043a25d21f4c7711e390506034803f013e06a40548f050fae1f54891912f05121b547e58063071a050443f92a707d21c724cdc5d9099a12c21f4c6ad0d5e1c0401390d5025217640bc41419382098a019c2891f950036782910f001a395c019814102c70a4414a8eb48283058c03480b700c240947c582ed006a0b2c55d83e9214e011404f81a9133641ac14e81e122463a74498812b10e6215c0a0499b8352266c2e487d5225d266e7c58e9d02560d94124881b90e6215c0a244ad8da248b48cb92e487d3136426f84c721ee37cc891427b8a0213ec0de912282c7018408c90248067003472b910f00c2409408c809d098601a47828061204a00cc7e5816320d60a4414e8f8b224600d4165893110da328486a84fb037b1dec87b4163878606f41c683bf151900ce05b806104f64092006c0b71e0a443c03090250146040c0068033040a02740b18fcb04f70a1413d906b1f160bb40de82cb150d058e030902512ca1bec37890d50a02448a019c00d013a003403090250206028c782805d221e00cc86a86090bb206dc54b4033816e13d428084fb214e448c87b856308ee00dc29a8bcf13362aa454988cf02c6206a006c061204a040c05b8f05221e003401983e90c1201bc04f804300823e2c1768e9d059606c454343e99e0a0fa43108617152d0fa65818a9102d22a9a019d10f00660fa4581861b15210fa6782930321aa134c256912301770a7483540338cea4b5a006c061204a040c06980b71e0a443c0068e9d00820784835845b040e02ec5538aa500661084235840b05dd00ce030902502063c14103845b154a00cc7c5844707d23d5c14a90a709be448a05dc20f04224c1c222867515ea2bf43088afa8067040c06980b7048a0b2c1768ab9266a2a72006c061204a040c0518f0500ba02dc09580331e520a447c582ed046a0b2c4c280bb108a0032030c0611b4539c63b791229bb313ec6ec4e6b88d244ca030c0611e22443a246c90725c9018614b906b091a018474e829b051a448c7c592210d8a00e443a88d71cd617be97290a6891b123472b805f00c23a7478d90f71e3e0a5c8358e71214e00ec1468f8b0da20d94127886d125a0a6c89186f10bde13241338f0521aa0bfc4598707225539c678f829720d639ac7384f2184d2374278fc4c3091a395c02f80611d3a443c14d912309a61bc486a806f052e0a348358f8b244221b4496826705fe3c76247912a9e37130c78d910f09ca133489184bd897a435278dc29b052e448c83584db1cd6429a030cf11221e018486a806f09fe1fba5aec4c51e310186788910f03c60a047e580610fde0a5c035829b20d60efc782912316ba132478cc5c5214d2d761c681b516b90186788910f0a16429c28a91230a2243dc2468e5700c21bbc261856724be2374472888323a61b0c14b828d20d61ed47c583c9007a093a78ac28322453c4e8e9824e9e230a6c14b8eb59b42448a759c06f26a53ac63b7912a9d5f043c0b0860f093e159c2ec86091621397e72f8e9c9be7473486a448d80d20a6c140829722463f2c8358df31d5e429c758848d09b6137c26490f7221e43543f78e9d238639b42ea86958d2a3c12246ceaf091a429a758ceaf214e130c2464eaf852e41ac14d8ea9a2463a9e7358df69d4b215c4394ea18fae448a738c29b224537ce3788da385023f2a246c29b224612346e8828d1f1600d4362829720d637cc87b8bcf11b2209c910824f1b463a741b3910f0b8e44ba6f9c48d1ba20a5c1468f8b006a41ac0348df30a2237da6f9c6c51be63a74910887511ae48c44668531221e16a4737c687226537ce3f78df6891b12346f990f69cd7170c3e9912e9cd310a40ff4e5f8fae0784835448d85023f2c14b906b1cbe130c283848d214d397e89985a70d0e37de3eb910e9beb0c3c07b4de780d213ec6f390f6891b02a401f80690d8637cc87b84fb0a2243548878bcd0fae21b4467906b05223e2c01e922d24620b042464df380d2379a6f8cde32049379e3bd90250ede44ac6f1c30f2511376687b910f0ef640946d1c2971b431f5c8354d9f807a4b926cec7d1225d366627b8d958ede43da6c8c8351066474c496824f245a099c45b841906c20ab421d882311520e726c1c05926c5037e4968bcd0f6a007c06f4ca18df6019c11b8479125a48bc5e687b5096202840b7881a98e71bec03382f90aca496a5e6c6fb00ce2dbe49687fd9382099a386c31b0e1246e20bac12b035e05d225fc0652595) (ReplayFast.packedGroup 6 0x443c2e28f690d2a3a7278ec00d1aee00ac75084d50996443c85385c51d3a0d940e28859010e20d48e9824f0d9e20ea5aed12b05063f2c14c906b001a35dc6508dd100563a845ae8e5702263c7278fc6d124613c7689586f5001a35dc045925510663c14496826705ea03e4106820b101d207e380881e96bb1bd401580ff16b93c6e367824e9e2307340464eb58aca492a1dec34f07793abe7b481f29d4300346bb805905063f2a72fc4f921a937ce0e6910e99430a648358b6f22560a0c7e586f5001a35dc02c828f1f160a648358df304ce21cc17a82ff1e0a328472b4df3801a35dc01788812586023404384c3017637cc86a40bb801a35dc05d84cb0096429a6f9c00d1aee1c041c381071cad3286038928896df00340e58d7696bb0bfc04588e3a4a6099a42cc00d022635da40fc4f9070d12f60068d77035a071c7828f69221d12ce0068d77050e3da483581d1221d079e0068d7703c7134426590f7035f4a74853416383663c12075c4f3093900ce379805b0056159408b803324bd02ee0068d77098613442658df280c300340d98d7680674924044400d81d600fc006803320d6079c03090d500de13fc04f4061806641ac03086ef01750186019906b017603ac01f800d006641ac030902502c6005c03680691f96395c95b887b23a61dec87b82911f1606bc26490a70aaa03442e282c11d3a00e449841af801a0184812816300da3f2c0348e57256e1dec87b85111102238c029803320d6079c25885d51cde18e20b1c0eb007e0034019906b03ce027c0068061204a14440de40eb806641ac0068061204a37440758f0505220a741428f8b22463f2c16580350de2018c498886d125a4c2472b806902c6130c27f8ca121a9058e019906b050a3f2c030902501d63c14031829d22461bc41488f8b1ba200d4165893110da24b49848e5700d2099c17a800d03ce207c04f40eb9ba200cc8358061204a0a4414e82851f16448c7e586c50de2379c436892d256e395c0de800d0a222dbc73690d480670034030902502c6145425e90f70066374408e829501d63e2c1768f0505963da40f08abb21aa011426290a681d705840309025097a43dc0198dd1023a058c1e1829505123e2c1768fcb077e0b2c1c68ab6806703ac00681630a2a0f0c01f82891f960a540f08f05077e0e3401990a70b8617148978e9d070a18cc1b481af169507860ee922a8067058c14a8f8b007a1b4400682891f9612f487b8033078601848128161071a21cc1df887b23a636741278e9d07aa078c0928a8c81d7058c25e90f7001a145442c8e5703c20184812811100660a247e5805f05ee4c248c1887d1102028c95c88e31ba203ac01f8639013e175403784b321a9216600681630a2a00cc030902500d2216401f8289013e1fbc14a8fcb0352077474e845b1f163c141b2838d10e6487c1ec48599ba201a425e90f7001a058c28a8061204a472c86a82951f160b2c01a81fd0b8a2d7425690a6897b216425e4e1f8a2a169a42cce6f001903ae0068061204a07740758f04897b12f40064163a24644cc006816321ee1a1c25ec5110b4d00ce006803322461bac377912b10b24352019c033001a145437d84bc9bcf00d4165922c9b3b00ec1b2824e96df019c035800d03ba0184812809f002200a4021803f1f163744165922d16de21b2439c063071a22da41dc5c3225d1d7e6ce910e83c3159c25e416380c21dec81241418af6429c12290251ba20bb42b182cb0a6a2ce209ac8d9104e093a05dc29d224500368878061204a050486a81631f1600340148045007e429c6e884c7059612b2006d10f001a050486a81630ebe448c03580bb09861334263809f21ee429c0ea86d704d207f205dd10f001a050486a81630ebe448c7c5806b00c2409405d86bd0da21b3c853912f0a1a379c2e4809f05123a740d48fcb007204d4124887310ae051a09ad10f0596374413490f7026a049433e8e571c3e2c1205dc75f22463e2c0f08ea11076429c098803d1d3a4b9446c8827049e0d9405d41e18ebe448c7c58061204a0d740f081d503b63a741c280390daa093c4368875125a235c97290a70a1a0a249128fcb2256376603386fb25cd07860358061204a027c14485130a1a3f2c87b90a700ce1bec09a803d1cae093c0f0886c907701ac72f887b11ba3a84853803d1b3e2364413824f1bb20a247e580670df61ed441d84b09bb307540ed8dd89d430184812850d0dae379c56d812502323c8487b4e5f80d6241c8e98d9f214e14346f3809f049e075401c8e9c9bcf01ac286809f053a07546ecd06b06ca3a723afcf8b0ebe37646d0475f80c240940148045007e429c6e882cb0ebd37660ed84d30dde01ac0309025013e0a147e580671b46429c28381bc9b4700f4362875f25ca233c496832f04cd058e0b1910e92eb1b0c85341e1a45e037c2ea84b082830034035910f00c240940a08029008a010c01f90a71f163744165827b059607843afc4df095909ee26184ac828300348878061204a09ec0a041e1a396448a0a0c06b013e076c8358ea100d6472a006c061204a3c140068dd1007e050472b805d12ea435403781e122461404144914b013e3f2c2ea81a9053a0bdc835838d04c621fc953820702f5078688781e10de2368c7e541e192ea43540f085d51bb24c0a0f0c97521aa01bc78281411cae)) (q (ReplayFast.packedGroup 6 0x470a2d4cfcb1e82395a2b6c5f10bd6195a0bbc0e9224600346bb8177098613a426b84eb09c643dc86a910f214e155475a82df0d7a1a7c3708f8b0b8a22cc897802f1d3a3c141b581ad02560c1e40d824e82ef03a4891912b0ffa00346bb817700aa395c02c8fcb00a60c249444177860e03a489181771f161b14794856d21aa44ac0068d77011a20d4419890723a624b4498824f05821dc43b7902521ee44cc38f8fcb04fe41ac1b28f1b0fae3a74897910f0b92366434390a70b5214c4918471fa25603a489186eb255e22dc17a83c9069211a4835430781d2448c0bb8f8b0d8a3ca4895871f060e20d441991d3125a24c412782c10ee20f5481291331ce241aa38fc56d21aa00346bb805700b23c147e581cd221e17dc38f43079e5200346bb83070115239608f9024860f00346bb8307024243da183c56d21aa00346bb81cd0366443c7368f0482ef3ca40068d77060e3a740bb8e5700aa2394046808b038a0424835828b204923960bb8e57225603a48918f430ff905de1838e9d009208f4794856d21aa12040749123001a35dc0548075004e04a4937820513823d7c0468833125a09d447285d5032205dc7824f5f801a35dc02b80591e0a3f2c0c891a0938300340df8d76860f00346bb80490ada4354240823d1382395c03a80a9004e04c478280571e520c1c045883304ea24b409480e9224649bc07b88e5040a0bd42ea8177255e06e47e58f4784f241aa472c07501ee469417a870f11c90c1e0248481047a01d40548027026600346bb926f01ee113c08f902503f20c1a4e0c9c11e8e40924e0d12b01d227027a3c00d1aee01547948f431e8b041c0454f43801a35dc02a80e9224644ac419892d04ee3f2c7a0c2ff255d3ca62b690d501d2448c895800d1aee00bc0188f8b214e1b946ca8eb589de09a22b6c56d0052012c0248047214e3e2c74e800d1aee016c75a92c324cd3ad60749123225644cc3b890250d86220443a8d9d126241ac1608e7188d20d2413f82f511cb4abc7e5456d801a35dc89580e922461bac4728e570ada39c4083924a9ce344ac07491231d6a3652472d12b01d2448c375800d1aee02a473890f711ca3ca40178031005a3e2c8538e9d0dca09a42819241221e01c425f8f049e5300346bb805b01d2448c73890f71e523a740df808d106a241c46d90a70aaa4a1479dc42d03fd3ca647280a91e523cec79fc5c7221d3cee0068d7700b644ac07491230dd6073425f808d1e0a20cc03880f7179a3f2c18487fc9e5303a48918e71225e3ca479cc7d1221d3ca687b80e9224644bc89587710fa64094899906b03f21a1c23487f71031239673890f7015200346bb805b11ca20f475a808b011a047c0e581b3037e088c11281cd204a41ac7828e9d221e01c409891330d0e11a452c8a5d004d3ad60749123001a35dc0178031005a3e2c8538e9d0dca09a4281875f8b921d7a738d12b01d239c234ac28b16de41aa074c00d1aee1a54812811f01d131ce36b850504d103a634a9025225600346bb80e921aa016c63980bb09aa132c6e8910f214e00ac2e28e9d1d6a20d441991d3125a058c7e5827d1f160b2c12483651e430a1c8354eb58b8a3a740068d771ba200ac8f34c73a25603a486a86f3001a35dc02d8695204a3c8485386d71d6a3f2c17c8c7304ce43dc4408505258609a4045802b1ba13ad679090a7225603a486a86f3001a35dc02d869504fa3e2c794802f1d6a43da794c6d70a0a09a46e89025001a35dc7c5802f011620d48e982cb1bce09243678287225e41ac1b285c91d3909a602582689e4344ac07490d5001a35dc02d8695204a00c404588351066241c49681631f9609f478ccf8b16bb1b44972493d8a8223d43274841801a35dc27384dd1e32443a075c6d701d5058e37a92e681d31a54812912b01d2207c5ae40e98d2a4094895800d1aee395c074906b02c624b449e82871f95058e074906b1cbe00346bb8695204a042402a912b1066210404580871e42374405181631d3a12f486a86f30ada0a1c8c18fca82c73c846e884c3001a35dc79490a7099613840b190d49e53397c36b804f052612747c58531059602fa790c4c3001a35dc05d90d5097a3a740238f21214e171488784e70dae3ca2790c0bb21aa00346bb84e102c7443c7b481629cbf00346bb802f05263e2a074c00d1aee1a548128109225603a46e88e5f005200bc018802d1f16429c74e86d90b8a443c0e88f211066000426184e71e5309a487b4f21801a35dc496922f127a3c847e590d500f6476272fc0e91ba200346bb8695204a04248958055194220d441991d3125a48bc49e8fcb0e063c8486a8e5f04fa3e2c8b18f1b225d3c8605d8f6a927b1bd449e4f1b86ce3c6a72fc695204a44ac27c8b5d8ee643da074c00d1aee1a54812810922560bec02a802b01463284419884b01d215a42b68b5d1cbe43da650c00d1aee022c04381d1037207148878f051d3a3da42e290d50996429a5aec00d1aee1a54812810900aa44ac2b68b5d21aa3c148e581b900f6021c7e588330dea24b449e4b5d8ada3c7486a4695a25600346bb8ea119423744015828f05320a0c7c5906b1f961bd45ae84c30d2a395c05180ff05fe099c43e888125724b0c07480870ada06e486a8f051e3b01e48e54695898600346bb8f1d21aa01d48a5881f0baa43dc26e84e7214e) (q (ReplayFast.packedGroup 6 0x38483581c5028a43dc085808701ba3c1441a89070d261bec37890d522463da488784e703c617ba06ec83304ea24b441a823710e60e34095869904c603740ba41e3835e448c0068d771d3a00b41248fcb01c241ac72b8055038a051487b810b010e20cc9178f7121aa13cc5488eaf20d63f2c78283bf071a2ba20d7c0e11d4e41aa0a2c00d1aee395c0838145204a3a740068d7701c241ac0e2802d1cae01540438835120e06bc7c581e3214e0bf4147912285fb00346bb802d09c61b0c4689231221e44cc2988d9883c70a3c75441af906a474c0068d77005a03a41b29221049e448c36886fd035d06b641a828f2246241c0068d77005a138c46d41459d3a00346bb80e120d607141248fcb005a395c02a810905ee12f40439123106624b498482630df60e3486a8f0509f23c72070c00d1aee3a7401681e3224612f481282491f96038488784eb1b0620d48e98e5700aa20cc49686f1116e0e241e18cbf198205141458f8b0d8a093c6c8835d02c207ac1f7414583c6448c25e8e6b204904be6508e5681c300346bb8e57020e0382096d23125f63d32070c1e3224612f4812800d1aee00b472b80550b52022c41a890723ae038409581ad11b6429c41d812d06d60a2c7c5412d801a35dc016814481c3395c0f19123001a35dc016805504923f2c2d4808b106624b4957823707861bc430788b705fa038486a80e90e0e3c1403c85f7234903860168055011620cc917883508f2492c258856b01c22084095812f025a0e748cd85e48b5300346bb802d00aa03a426184e909ae43dc86a8707116612e478285d5025606b4043883304ea4afa25ec2491f9600346bb802d1cae01540748109256e22049618087011606b40e384e909ae3c1488790f721aa1c1c45941e3801a35dc01682491f96395c02a80e90dfa16a425e90d50df60a6481281092612220496181e3011516a60068d77005a395c02a85a9010e0424426c299204916a61248fcb001a35dc1498f8b01d21bf40168e5700aa20d44198907125a0a648128109261216a434986fb225e435436a884d001a35dc01680e925ca429c738c4f32449328600681071aed206e44084c32586022a124c81b2246092479045a98d9e0dac043886f049d09260068d770396206c891800d1aee16a48128e711f1600bc72b80550212328441a91d31e3644bc36a890701d21c2412483651d3a1c7426185c91d63429c6cfc6d11b3d39c640d827d224539be2e4912e9cdb103c3c6c78d06b509260068d77005e042402a8087106a474c78d912f0daa20cc917824f04921a4c36882cb214e374463990f71bef1c740068d7700aa130c2798f6f21a9366634385a49037366485386c301d21c2440d90d500f648f40068d770062395c02a85a9204a04246f9c08b091b123441a4d99903643542d4902500f60fa61f4877b09de43da40dc00d1aee16a48128e570212135c3778d99221e37dc853881b005e00ac7c58dd11be615540de481b801a35dc26b86ef1cae16a481281092496159c87b8503103537de0068d7709ae16a48128e5702120154018808b106a241c46d4d99801a35dc26b86ef1cae01542d4902502123664419922f097e3c1403b84b10baa212c41a80e90e121f5c835827907563e2c8dc932f005e0bd474e81c7262a04a400580e5040a069a6f9c00d1aee0b7c28185c521ee3a742b3802d249536660068d770116000401781d11e8e3e2a6cac6c51bcd22660568f168e3f46942fb8df68dd71cb415f45a99e2a03a43848e57001a35dc2d486eb0986135c44c90d48dd700346bb805504ee3e2c0178f448bd700c404645a98b5209dc7c545a9801a35dc017883523a609fc83580fb9e3644bc91080fb1d3905de07491a50ece1cac3eb856d221d03ee3eb8f3e81d303ec074912322561dbc87b8771204a05dc7e58d990dd6443c3eb827f20d503ee2d48f05225603a48918771204a05dc7e58077001a35dc02a805b1cae435418480fa82ef00346bb805902ee374407491230bd63e2c362802b2266366441a883323a624b4498824f05821c7a4bac02b00aa4da22f5d12b01d2448c3b790f712ea443c37585a91e0a17ac0bb8dd1225603a4891800d1aee366402c811300b63f2c00090d51b2a1c3c0068d77116637ca6ccc5eb001a35dc0bb8dd1005649722d4c5eb001a35dc0bb8dd10056015c96880e9224616a475890f68b5316a47c586eb221e25d6074912322561dc481287d710b30a2c83546eb906a241c73780e92246169c375850312e91bae2f5800d1aee05dc6e8802b1b3116a60068d770bd605dc6e8802b225603a489186eb0d8a1dbc87b85a921aa44cc42c88351066241c91784bf221e1a1c6ccc5a50b4e14c42819231214d21662f5800d1aee05dc6e8805700564b422d4c0e922461b140068d7700ae17ac0bb8dd10056216488781bb011a20d448392e5214e13bc0068d770bd605dc6e8802b011a20cc49685a91072245c8e185a70baa19e4311485989ee206e89987fd8d0e169a2f5c7fd0bd63c123fec0e9224600346bb84e921ee135c86a84eb1cda443a2f5c1771ba200346bb88590056015c2f585f18366021a2f5c00d1aee03a489184e3214e13ac88784d721aa13a487b84c3106624b42d485eb0ada151c8e0869f0d5244622d4c0e9224644ac03d80750b5117ae0068d7701d2448c26b90d50986) (ReplayFast.packedGroup 6 0x3960748707001601d491e817b001a35dc27784f701c9078e0068d7702ea0234812848f10b1037600580a121aa01d40748707234a05ec89180dd20d61f5c313910e82eb00340ba8d7681bb448c0308f8b0516409405090d501d21c1c0058075247a00346bb80dd25860fa4853803102eb022c0f181151ba1037689180611f1609e47e586f106f2037405090d511024abc45b82f507120fbc07487070ece44cc40086b10e5a119420780fb82660d6a06ed123014243540748707001601d491e800d1aee06a406e90a700621b0c070c48d01190376074800b00ea448c383817b234a18bc8878da1001601847c5807522460a2c1f49024814300346bb80a1006200b48538e9d224617143af40d5819e0972050c00d1aee448c26b86ef08f201847c5800b01d2037c41a8833106e24b49178275113a12c406e80e102c212fc88780fb255e3f2c039831b04ee09e40bb902520d60e243e9912f0dc602840f4804d06fe047c22d825d05820cfa050c00b014208140ba85c71d3902864dc80fd163e028406a417780e61c3207dc2f500c23e2c0068d772246135c06f8833245e1bbc49684b101ba20dc434800b01f63f2c13b8279204a41ac08f845b0456081407c40fba2461bbc0068d7709ae01847c580df106648bc25880e1125a037441b88690f6a08bc0b8817681c3002c89186ef001a35dc26b80611f16037c419922f09621754782892d01c23f2c3da8389255e0bd41248205106e21a406e80fb02ef41ac14581772049039685380e5221d09260388867034d05de0068d77023e0ccc11540fb925a3f2c3da8389001601c40068d7701d20f0c1538de31ba203ec0d3820502260f3411540fb801601c400f8bcc81c3002c03880611f1600346bb912309ae037c419892d0dde48bc25880dd107222d441b8869106a210c074870d063609dc13c902520d601847c5800d1aee448c3e9912f0dc60e24005807108b60f641ae811f01c24a246e840e188b608ac10280fd00220284360825c81bb17540308f8b001a35dc07d81771e0a037413c80e081bb01847c5800d0d2a3f2c15387b507124cbc06e4177801a35dc0dc816b20d61ed413c8fca81f7002c03980711f963c140b587b481bf00346bb808b011a1a544724061a246002c06980e90eae00346bb8cbf19820914017817721aa016c26b80df00e63f2c151832901f6018404640fb8d8a00bc41a883323a624b4498824f255e1064156824880c3002c03880611e09037e0068d77224605dc86a84d70dde016c00585a91ba216fc07d8fcb05a221b443a892d245e4b0c3da84b105fa17540d4816b01be3c1207dc00d1aee016c26b85bf204a09fc83580fb03960bf207dc00d1aee00bc41a91d301f516fe017811524a236522d4c00d048a002c07480a91bc60a8c1d3c31b01ed05de122800b01d200343838075234a05dc6e880a91bc60aa4151870d063615ac1d380fd0cea084a0f1c00b015201d40748707234a00346bb81e31e0a17dc88784bd00b23f2c2b5c70d0636066407e44bd801a3c446bb41e381d2002c0bd800d1aee015c045808d03c606ec87b84f7221d05de89180e90e0e002c03a923d001a35dc017824502ee0ca408a8d9505520a8c43a870d25860eac04580571e0905de0748707001601d491e800d1aee00bc812817710ea4b0c17e848f20d609fc7e5805924b9123e005807501d21c1c8d2800d1aee07440dc910f0bee3c120bbc0e900164094891870700ea48f416881771f950bf6089800082ef09fc835800b01d201d4187870702ed0b46891800d1aee00bc49882c505a21b1412780e90016034c3ab8cbf19820164124888125864972124c6f100b24abc45b834b087608ce18188930801078e005807501d200346bb8117024637c46e841c5839a08ca096c58d0b2a04b20d7c66f101505ee03a848e825f4a643f640e5805a4d8c92788d081c3072c83540dd93823a72005c12f001a35dc0058e5700aa03748538031011620d448392e5001600346bb8e5700aa03748538031025e022c419892d04923f2c34986d10d864c247c59123051e4092005ce57001a35dc08380e9001a35dc06e90a709c6448c37e84cb21aa130c25c85d509c2443c7b48f0504923f2c72b805501c220cc42582750366081c95f817b00160e34072906b05ee2132070c0dd214e00346bb84cb21aa138488784e322463da478280311cae01542f840dd81ba03842e2910e835b22e444282d881c303846e880dd1cae00346bb81ad224631cc87b810b108206bc006934b1aed06be0d78833245e03846e880dd04923f2c72b80e90dae31cc87b88411ee239c486a40e181ba038489185c9225e3ce42e280dc835f448c0d6c0dd0fa239ba0a2c6ab26b1038672b800d1aee03fc01580dd04923f2c2e2910f01c2435437d84d5028a141487b85672495051606e85c5221e00346bb80e121aa135436b8e5701fe028c015804f093a14c44ba8835108602f2070c0dd0b8a03a437e84f30b7e038432991cb097201e430340e181ba13cc07486fd251619cc25c40dd9d3a00346bb80e120d607141248fcb005a395c02a814521ee042c0438833125a0374984902503c6448c15281af035a429a0f1c00d1aee00b402a81c50216021c419922f106a474c07486fd051e3e2c1b2824f0d7a1b446fb90a681bb395c0068d7700aa09247e58e9d005a)))) (q (q (ReplayFast.packedGroup 6 0x19ac0718208875315ac1d442dd88420b7416145bd86de22944b687e68b530fb404981f08ad7108422391a28a53111c210881308e212fe8c982e50fe909d6210834304e912f62d78604896719b4316868c895f183c3ec448f8a4a15d2246c073004d100608f8ce087b316544b143a988420e2c1ec8a91043e2dc416ed19903fe1084223866f102a0b74405846f0f2204cc1b983a906b50f661c583d907d32dc410f8a9087b310841614395946a2d3a1c9c97111ee19fa1c5c219042e2bd41a3821704362c14216821905862bd21bfc37f043a0864548437f964e088c55343798ce2459218cc70b0971079e0f3857485a346241b742c9a29a247a161c447102a11c213bc44708dd09d62218470849316e432b423182d60e72116c34b117107a633681e8845718cc34641e98c4a1a320f3d1bf0411078e44b890083a320ac4b641c7894243320e2c8c112e106f63cd817992da20ac3ee41419c8e081c77c41298a5e195a07ec96f11ea1502074c2e905721d32072c6db0f521ac43a640dd84da0c7205dc0792385029e22083e308dd02863688de680c32a5454480e31509013636a86d72149003602a8109010d002e074800b00c201340bd90d5001a1bec7e58283050e409407e8128801b071c0de8141017603a4005804d02f64354050806101a600346bb8cbf198205e478280dd204a039409482871f964b4411a8479106a20cc8e9892d245e48b43da925f09620b241618395072605bc20088210a52029a094c00b001a35dc05081bd0176071c0a08f0501ba40940728dd101520914074829f00e604a206ec0e9001601340bd90d500c20a0c14c80dd1f9641ac419892d045d05e60e38141017603a4005804d02f64354050806101a61d5c65f8cc100e2074441a883323a624b4916824f01fa106481282830532378c7e5906b1ba21ed4133835f058a0e2c11940fd81d2002c026817b21aa0744419892d02f220d448381c51d3a01c40e381bd028202ec050800d1aee03946e880a901fa083475892c7251507460de80dd03a2409206ec1bd0176018414c80dd20d5074605d80a1001a35dc08f808a838f013407480610dfa1af438e41c581d2002c026817b21aa01840de86fd001a35dc0e281c7221e1c7403f86bd0d42429c3b387fb02f10716074800b009a05ec86a8061037a02ec05086fd001a35dc0468833125a05e43b386a10e3906f6074800b009a05ec86a80610dfa079a0a0cf8b01d2013403086d9244902ee074800b009a05ec86a8061001a35dc014802f006200b40158e5f1f16429c74e8dd120d608f413e847f0b8a02a405d8fcb221e254c78280df80e24552026c061009a142488784c30142037c25e8061009a141487b8509221e130c0068d77005e397c7c5906b051e074481281230001037e030804d09e64354005800d1aee20cc49680df005e00b40158e5f1f163a746e8906b04fa02a47e5822f1e0a01c409891dc81bf018402684f321aa20cc4968179106e21a4917850521ee142488784c30142002c0068d7701be4094091814120d60a1c7e586fb0f6a266c25883891e0a17540388249265e081474e81c70cfa08b20bcc0a1001603a417a831b1f9605d637d8266828300346bb8061009a142488781d10a0a43dc06f9025024620dc4348833245e24b427990d50986028407486fd00161d9c39581411f1609f47e586fb045e1ed42588f0507121754124820508b619f41184141809a20d48e980e91e3644bc2de86570ffe44ca06fc83710d220cc4968061009a141487b8509221e13cc86a800b01d200346bb828305323f2c835822f0f6a3c140388de31ba2045c33e83cd0389013603084c3001a35dc8538031009a409414c828f20d63e2c368848d01bb02840068d7716de0232026c00d1aee429c01880610986002c02690d501ba01cc0388fcb1e0a037c41a8833120e24b4117906b05263c62094c31b02ee03f4226926c81bf130c0508061001a35dc046808b0376048c887850f21ed03760068d770142130c853803101ba3e2c36880e501be3742072cde7022a494206fc0dd1f16429c02690d5001a35dc01884c30142002c07480a901be443c25e8833179a03dc18d8fca81bf00346bb80610a1e43dc091800d1aee00c436884c3014237ca06ed0a7009a43540068d770062018426180a1001609f414980df1f9641ac41988370df624b4917886910e6099c45b84b11e0a0bd41c485d5049208140e5811f26ad01360068d770062018426180a101d21bf4005848100ea13f427c8175234a443c87b883510661754483892d04ea03747c5829320d6123c0268f0501ca374429a848a81cb018413e8fcb047a00346bb80310142002c02480a9004e064407e92e505ea1a4c133404d80c20a4c835827d1f9608f40068d77006211dc050800b126e0e3418c923102f23a7429a8129009a49fc6e840dd801a35dc01884c316b9028607480610dfa002c0068d7700a6015c02c805b1d423c147e590d509660c6c13e84af02f613e42798f8b234a15ac87b818d01520502030c0e9001a35dc89180611f160284029805700b2016c7828fcb21aa09e4384871f20d502860308f8b2246002c074800d1aee028486a870700ea05ec91e80dd1d3a00b40f18835120e039487b81bd204a0a2c6f1906b1ba21f5c5e7910f09e2429a0dec0a121aa448c06e8e9d037a) (ReplayFast.packedGroup 6 0x36562be8d94897f10bc25f403389a200ca256c03d0959072609b81c88fc3017c98447238fc21c8a48dc7e1123524663f0891884e30d041384855807a3c7a0bac06702e90136369804c872b10941ca47ed80761fb2073c5f901cd120624088549eff11147104f57882e4602418c831244d1e3683787c50f9a1f2c82e437586ea1e32028c0511ead3dee33b92172636459438287c29ef311140c3427188a21d941389184845719c41154cf985be33e41744f7183fe080405491ae9edf09cc03482a29ed70574101484f84da213a0d2c66f03491c36216870c9ec7206490b4f5f845a114c7af4f61866648da06ec44901b93d7e10a822c8c9f1034202825305d5123618f8323015212322a6c45304590e862a68656873f0e841fd839e87f3384c10943f787f20fdc327478d82661e327a6c059255d3d1e1b5824e9e8b00f4368922c9d5f15947574d9d8da236727a1c0790c053d06384830b26713cfe38493389e731c143b3408b8986022a183c6cf06d60c1a534c6f914d13ca692982629e4345849164f198996497a78ac30f01f13c4623088c89d431b7402285071d413c1637f880e9d633ac4199832f15713ad68d5874e9d632acc19c8aca9d5f1bcc9254ea985ea227419f4ea78d521d42750c55309393a764378086817f028c08180be9ce31bf494e4e6fa462493c045489ba3a6226a735c42b2435397e13683e5054d395e36e86db0b9537de45588c69be71cac32b4df1848208fc18e4de38162195a6e8d193008e2d726d0c191032e009a6ccc5af0c4e17326cac65911b5083e22586750332084a0c2c44b030a083a0c3c675030e084a16dc6550ca6181a16bc2db07ea0b5a5e6c62917952c168438d57099642ca1bfc221136508b61168b0506fd0b765ae8bcd1aed08b616e8b05045a2d8c10b8af49b231c9c2974d838f3644c26bbc4310fe52f362e3875e960b0b741168bcd1aee088410e8b04998310541958cc09aef322410f8af484bb1b8c12e432587ca09cc14f4321864a102c190437388520dca495c659072624aa660c2ad05b12ede1538bb7053d32fe13683be979b2f344684ca1804e1ad42974bd19fd21f547f04bcd8cde168c414822a979705542e64bb78db209725cfc45110192e4620a833908b92dc60a98b5c96df19bc408868e96bb10c40ff4b438862464c2ab87f4964f19b4316868a95d30d2c34c4aa7816e07ea51ac65b123d11c62128447102611c24e7c2ad065a222a16ec2dd1397108c8a0499b884625d6221918c92a710943fa43a9884607fc22388150cde0ea423745bd855a038c18143e98cde1a321cac447102611ba1b9c15303f5079e21f875d0cd6149407181e683c7038c18181e30ae90b7616e822d06e6085c10d8394874b19743f4439588462c148cc81ff008e205433785bd10950dce1f489cf13962cdc1b9892916e50dce8cc80b7084607fc20e873b15220cec1ca896f08c224dc4a38b430556110c40a866f081e11bc4058373074a22563c880fa872b1f943cd839490cb107c237484b902a4aca317c865112908b61168bd10c5e2efc4ba884a845b18bc5df884b045a0f9c5d4422d8c5e2efc42583e10c5e2efc40a82dd13362f4c425822d088619bc40587ab07862e4439d841d176e0d2c3cd87e512da2294415836f0fb2070c1f68b26845b2e4439d841d045a1fa432d865d17a22f2c21188150cde466463381ff0d1e16f634692030b7508b65cf82ad0e7610743ef896712de118449b80b707c22edc21d83e70b7a2ea4320822c8b7b0f0c1f38ba906961e6c2de8423027e07ea425c62f177e254c425862f08462efa4fcc40708061014136831f0ff20eea4fac34b07920db24a9c3290c5e2efc1a28b9f12a62ea43178bbf088e0b745c882ad13362f4c39d89f5084611ba4fac99b17a60b745c8841d0c5e2efc40a8bd10cb6247c4b7919908c202dc16c49538c5e2efc1ae841f13ea20545e8895322b527d63178277177d27061a28470937302dc49b499b8c5e266c5e88bbf13ea27e4494499b8c5e2efc2128813088e11bc4bac3ed164e254e1128aa6926f0ab419782d88c5f0b741bf8aa7035208a45e8915b07a618ba434c4310fe920ee32e892a8c5f2e445538337126e20ec398873b17a610c4317483b90d202dc8c9883a926f1e6c5e9893188624502434c869027e07fc218883b97a620ec9134869882a21a4462845d07fa0fec16c836f114a2222434c887114621a2480c4150672251c1fe918091cb11741fd836e91b714942a048d18cde22d6319868a916719b434748978d621d42434c2d907fe0dba048c6db012120ee20a896d12de25cc4528461105e11741fe83fb05b202dc10081fd085204fc5d4879b06dd0b7641d82dc90cf19bc407486186663f6a42cc7250db61d321c5c79b0d810b761c58bbf071615ac5938aa7044a0b745e8484d87c211aa425c44708d517be217866f102211343fa880b101a1d142f748438f662482420c8310fcd0e2e1c5883ba3620dfa41bc73908ba45fc3f447fb8fd2071429d47d38a4a14ea3afc66f10221a3238fc7390a751c368a181ff008e030c0a4802687530794346438b87520e2c8d88b628d830d2c2dec41b0b791a6621e866902e21ecc104839d1156218234ac6e1093918be40887f48c0b114418e45f78b461a2a2f8c4170e7246022f7c70508e904f62d9813c8b7f)) (q (ReplayFast.packedGroup 6 0x103c1a386eaa6db48a466581191a1d0ade12982b69b5300446d441db83b6084a9b4c011001e03d2079c01f003203ca3c7c9990f1d4d9e8d38f38a6cb0a8414f809d0e394d8e6238348a67b04dc3c8425987d6096404b829e8f231e441ad4969855a1cec19d841d12d106165ae8149269e0612444c2ad069610640d6893703ea222459788a526794d460a89350a2ff45fc91b53619762085c5ab535f970e085c5f2535d9746085c5a353599776085c5af486587ce21927b5c42d240922fe21680c91ed50d7e20c82c506ce0d7c45f53478e764d1a99ac45526694d5e209836ea6ab1cec7ab53538de21bd43bf5351819607f29a7cdd1234d4d3620b87e8a6974b7c94351c78ca6471a567c423159d4d1e3cd87e4a68b14443f7534387da11ca99ec3c706dd4cee1a2834701550d8e22083e108dd0b56443882306c60b52656d0f901ca43fa609cc13195a1cf460e4c138e72304a99ad25307ae2d5a998c27905d1033612a80cc9be3008400d8df0986f0cf419a8c368a5714ac79c532b85d21c9436f874c8eb71d6c3898782a6534b0c9b14939910624e2992c3c707394c8e35087a8a64316c43e1454f8cae153c2e840cd819a0ba2206d321081a314a990c3d3079231ba98fc0d918bd4c761ab83ba978f0cf45e3531986960db2659ccb317c94c5e1a0826d0892461298ac4fb013d37266e48d1d1b5e045c8054dc99b9204740918cd29b93372408a8d6086b30d64207484d888221322c0c41b074915d629285810ae9451e2229146a62710944e0c8131381494e1e983d516d547968f28bc6988f485c187930e9383110c4e0479d889a494a236c3e108d91e663cc879d0d3910361e68c46862709b406e8321081a0c4a427c0dd081a213a986c6f904cd4c2618783488dd70c54375495992da0f544ac446b863e101c23553058c8e178275ac34508e522fe45f89730fc90c1636d8eb486030c141fe8300a6031b6417652ff8d3e1ea2736c2ab1cd94bf636a87a8a5f30dd420750d58ec64352936d2df24da034297bc41505b14bbe937807500d2146a975c323063e01cc93752df802e003c06852758ac219542e84ca38b1a166465151cfa39e4b7a42ac4c310a9473e8e79274a5cf14fc0e2883aa5bf473c63752dd8c7a1792163c2c70fc9302619e833b18114b6e0b5816717c14b5635886a90f854b4e24985cca5a31b6c3a752cd91622582189c7f906254b2e120823f063d201620e833b0e76251c40287e49be303d46f852c980d249ba189c31307754b1e2d786270926172a95fc6a90e9d06560ca818f004d4a4e22991d69b53003c07b46eb815e1baa6c2d2931b0a03fc0858da8a49321a49248725242d44be897809e84631ecc11852438852056c9214f85869e3e1216bc0b90e7e0b5a055c0ab081d463e36f918ea483055c920419d80e2067295ec5750c8e179295dc7c321ed4ade12f829ea3cf030c17291e7004d4abe33b89989e0b1bf478252ad856a0d0417552ab80d201b418e5249a636485c33b87052491096e213825b24b94aa6222846e9923451464852a78ce620645cf52a589923512897c06b225d4a862ca8540a533084c0388214a52b109c0ad80c903f5361666a8d85022e381a949ccd5198e04146875287807e027a93fc01101e549e62918540856f4ce415b527780d6068a93ac3cf16d549b600981a2996703646595267868e4cea930d011201a1da4807412d8da200f4096435388a20d4a92ec0c905d1496e15c82eaa4ab105c3f352538f82203a928c76523f50d4e3b2876306a5492e38b87dca493266423a524384b20e02920c259070948fe1598759060548f602585cca443114c33b8372a43f01a403881ea828f077c10941438e2e1e12002c147000a050a90dc6550ac1484629c902e862f060c18b520f8e760ab416a520d879a3f6a902c0cf04052ff631485af25450d461a88bfca34f03c48d351f990324c6a8f8c83b038a41ba8f3c2a100da0aa28f2c0d9192d0dce8eb8372a3bb4a1c0079284a3b3124c6cc51d7842a02a48c051d58cee45920a6c14d02b6009a8e7c3d7079a2d7a837c65d0e7e41ba011c02301e9473621b84391745472639282eaa38f14b48c051bf8d3e4d1a132c92d04c946e62068407057946ae5c18171165d46a620684070705469e0778026a347084c52281a298fb2d7c63e81691775305660a80d9172d46864a288c898271cec609519f86a2009a1a9c42717fa30341a986baa14f1efc853519d8926146a8c6c1ff231a080215ecc0d057a103a63dcc7b01b22eea8cdc439086a2eea8c8c0f917ba38528c6c04701a1462610081ff008e4a128c3c2530545460e22891a898771a8c34f87c297bb2f7461d80d917452f7606b80db17b94606109821522b701c407b5155803e068a8a5d161049d44ce2d2900aa25f01a442949dd8a42277428b512b8b4a329480551238926156a88cd16104950afe05782bea21f124c31a85d2a1ef19dc229880ea1ab1d9435d50cd8c6a124c8ce50a78f761aea837c0b920d7160446d50258b62172a7a3c73f1e8d3f2e31a919c979718d45e54f8b8b1a1e027c2c44b081d3e0e39c8595230e0e927c0c6550ab50e9639c83a49ef702dc1004f4781720b62446c8c1111904b62cc812c92031cec4804ca19ef23dea241c48319413c7e3678f469e33016c78c432581260c925e6c5af1799) (q (ReplayFast.packedGroup 6 0x11724afc90f12bd2e7e38084b895d31d1c3d187f6959f204c3004133887a04ca548c3eb2481265601c8f1e911300bc00146f18de2368a246d2cb0919219610d89f2901334dc26d8d62822320ec55c41039b0a042408181111995200e091811d19891d8e025849c88131cb469b87631ac50e0e204840307051d9611e87648f9b107c93140af815e103a3ddc61d0c3e2a423c3c4e3210905360a681fe8e5b1cb484984cb217d1d9612082ea8ec713246a3472d89ae138c83b45e190561f6a0adc42902b6012c0fd4575a6da48a408d8125198d11be5ca8be30e7e2f52236d0f708a6216c109443ba4224132206d0b121be135c6aa436b889a203a1abc44d0f764c721a9c415082e2892192c429181a467c20743158cca22f217ecdab05a63caa15bc61317890ac633c92730562086c1138aa485632a141108a8e84b70f3454642098cc217820f7c3cf15cd062600b9154826719a40b8820881ab163c0a140aba5ba247a048cd77012221a2014d2130fe5008e15b8029065202ac61b8c0908a237c421682b5081e008c1a88253132a096c327927307664bac1f583530da6479a011c029015630dc2288c09056e2f1c01180d51016202432f86730eae0cf46378c9723ca326c21e81710412218c41685751921035661b8451181210b415a840f06521e4400f813302764914902918310061d8c09440ab80520ca402e4023889a00a41948051181210b461b82b5081e0d5c06e931704da0adc6f880d508760f9405583bf04ae062401190d481ab1134014832900a230242168c37056a4c5c3b180dd056e37c493980ab04ae429c19e8a5c81570c9493782e880a3108c2364029856e07bc9398c2b005210c40f780aa805307bc01482b700a2464422880d5101640ac339872d0f66326c0a9c21d17c103568d582b724e60ac4055842d219a4d8a014c38903de014415b91ab24e6130c04e81a907ca34748c882f504da397c14f8f9b0e36016413188812586023417e8029005a36bc73a815301aa44aa185c31518f907be028805d884649aa028c05108620174055d141087501760288d7710d210c4223846f068a0d1c21883e116ba464c1ba80aa80a30adc028805d185649ca02ec44710c9014602882b703de0bd42288341068a2024185830f06d60a2c14c829700ba103221dc2b724e510365678e5d1c0237e472a8ce109861f143628f4d0f96396c43d8e51120e170c9968e2e86d701440f78451101619cc404830b056e0d041a2836b23ca305465183d320e6103498e872d23361ecc9aa8cb4881b0adc73d927286d711444048765061e0c2c1a28e231cba10343e683bb1caa0d5c5cf41ef856e07bc5ee8349228a0adc07c8ca50b4a39120f7c051056e111c1a388090eae490c1f6888880a30adc21d834500a207bc1f5927283df014421d834506820adc0f7805da3ca3054651805d23364d54659405d856e01720f7c2b706820d1414b8299051607bc1f781a905621e1c0aa836b22661c5c887822c86d73e1c74c80391e3e0dac75280048f0f0adc6bf9127226a04840898769226643fc6ea855722610ac693f92da83df0adc1a2805d87ca49ca028c43b068a0adc9398c2b056e10ec1a2927306820bd43d58ae923ca30549488ca307a63c5463d919b08ba230c46388a7105624840b0805d00a21c4414d87db0c1e05540f7405186960f4c3d5929108ba230c453839b04be32ec65e88b9056208e402890670f0e1bc413393550e2a21ec54193489e2b0adc574834523ca328c1e9927306821eec1368e7b80a20a3c97e90711e920dac0aa8e7a99474c7c5d84051856e01449394ae9868a0adc651840d1c463c54953872d18762ba490090710f3646b2651c2b706820d1493987bf0f7609b45cf80519946027415280510dc63f2a651c2b70b4e328c878871704592e7e15b8341068a49cc97e8b9f02aa44cc8878acf0b4e328c78a90fc973f0adc9398757173e19440aa92a300fe174289ace5b1e2a44d2929c1550ba11b8e37187a8887710ec92e83ed24a52ba66328cb515d22f9296dc78b252b1ea434f91d0a4ff477c5e6525d8876490c929d1b1069146b66298969843a2ec221dc2b724e60d1c92183e107ce10ea444d35d235a4d844b4935e8877108c15b820103fe02dc09f935d26b246b49b0935f08761e6c3ef873b1111490e2118276a3c701a493f809ea39f01c40cf51ab8b4e328c8054acf8b4e2b3a899cc13194a16943a990f8959f328c722472d98de08745dd40f381e606721d9ca05043a297218ad2db23550ade229867704264c3c92482b7159e485c98d83b3186e30243b18315085a4514606840f266a04dc94a864f26ce1a943a643b38766114c33b8213261e0adc98d92170e0a2664396818702fa44fc3e186b926ce4d4404b8d1d024244ca396c2b7159e473c7ed8a4b07dd0ece229867704260adc567931b07661cb461b8c09056a478a396c2b7159e4c6c229867704260ecc0c783af22ca4c3c90b89991fb6494c2149243181a103c396936684ab095492e4233855a08ca924c4530862303492453638ea6304c2d28ca520054aa6064815103f50ade98d92170e0a114c33b92a9085a0d04987929904260adc99a840f015e37d2954d2a926c54cf61d783eea66b0ecc99e5253a4a64cd462952a988464aa41f3931b08464aa4229867704260ebc9879217267a) (ReplayFast.packedGroup 6 0x204416e535d86f60fba9acc44725492806337880c934b26944f7897d045228024d2c9a50442087c4c749a594b208744d2443388663032517c3d3079a28ba0acc243047a05641c04a3f947e08a44c449d793ae088c11389a493af25dc11489d6a69f186c3d987d8a65b1ecc76442fb85fe0bec7ca5325902235da28cc519053a145a98fc6af0d4e08fc00a801b047a027c98ec71d054529f64ef861b14f94c462298c0c9cef1abc35c8bfd0f850b1616288b89cc717e431c4ce799ce0cf419c898299cf263c19d8a0e94e3111c6734a398f3627a2512c79b1471285e5388a250e72285a538c73b0e7a29c24ddc23d038226ec1b283691f11339e2118c0c94432a0439d8a2099cb26ac3cd898899c7338c0e181cd039e3392671cce31a4a07046734ce3839606fc73b41b7836e338c0d981bf1cc5338e0db8ce7035633ba0dbc1c3039a06dc6715307839606cc76852f392de25cc230882f25ee0ff422e52db8ce2006c01093070426113c07b52cb885a03423b2c6b50d4e4514216874d0ec948ee11f824324754ad60aa81ec927b07d4335893ca55f167c344493d8a4a24f2953c59f0d214a962188c0ca547167c938527f8d4e0054120801b04860084192840f08624802935ca0b0f362892934c9bb0f36277a8fbc441267d0ee620183b89b0f0d2c9924d859ee247da401c7bd23c5123e2bf848e822b461498741039b0a040c4018cdb022a361a931cccb157a1ce4562525d955615f45545255a05634ca191c323259646128b3c17107921ecc21e9166a4a7113c71052438cce161c2508576a2c319dc8b05241889e0172914c32b246d484e22183452291484623a880a8d27108c100869303fd3c5610a92991e291ee63de87b90d753dfe93b801303c11a4e34991af1efd48263378815088e202a902c67110bd478e339880680bb19c4710805d0425377e8f18ddea3cf204421587f2a3cb19bc4058475101930263cd83d318113c8601780591e4222da8dcc055020e072c04343a780e60e9a737c03109ba016473751af8152011c02e51ad842a100c10051ab8ce210c40ff82011ba2388410980a900b911d638287f50e4a11d28d3c7250e0e1aea07fc055005603fa8cfc453148912ee33684ba81bf1c9c056852e80bb017406f4bdd80ba2f720a6c05d02990c9602e832480530174014419580ba06528cbc05d269d0c5e02e8316830b01740c250d580ba43528c2c05d234d0af602e82bca14f01748dc4f7180ba429a78ac05d1ee1123602e848c8e1b01743864da180ba36826f6c05d235d17be02e85ee99670174934492980ba24a223ac05d08e91aee02e86ba804f017401341b980ae06e40434c5b88f232ca5fcd1c10d5214ba5f9c4371126232422e4a0580de37b235bc6b70e761ce45f946b798b61cf45fc41d5808201ac0ea809e8d4b16bc31285ca88ff004c95a435780ba0d5c86a405d9496017435286b72282465c23f43b3867a1e121bfc66f100d017602e8f1507664abc1bf49f3889a20324e3c673097926ce3398602933319dc1ed43bd88820ef24c0c443068646124bdc42112e90f6e4099208877b0f6c1de405d939601723ffc91f0c260e4a359c447267d017602e83b3255e25ea02ec05d2415121626784e91a6511fe23f848524a5017602e92af1e2a26041d946ad87da4cfa02ec9990d661ab43b383450ffe01724c9cd770b8e2d724c0ca051325219620b83a486ff21941bf89c690cb089c432497b92f626cc112898092f7087c10d897a9327264c10f89f2a337135c69a4a5d81b238c2502c22904422602164c67f059224924edc91f0c3e0e4a4d4c447081d0ece1d98a5d139626a207ec57f0a4a03f24d4c9db1352085c5024d838f52360a502d2af14090ece22a8999135219dc1d948db8afe236a8cbc4310f5146562188202a3231d9c87b418788a6061a8c1c8130045458622991809083105c42051558afa24aa8a9c81921f144d61a19194a26720541f44ea79d4e3fc244dcff51e4e0b4c6d340a18596226c050512b8a62124287fc2cd1e8943361668dd4a0e71bd4439489b91360cfa189c44d062537361658dcc8e5b1cb426a84eb09c241e282ac6730cad40ae26384d31a71094601e82509f97137c6a44f878d0a195a7a6d1611e353c7e27192a4847308e411d88229e2b19bc4cc4ea7a02a177c7614ea58d3e3a9a371c78b14961b8a07fc0ff010d39ee338868c9ceb39d408f810d19b939d670481071a21397e20e873b0cb61fa272ec6db0fd6480272dc5cd0d2a173a6d7c6cb1b5d395633785a690af20a4346484789ea4c0a060c21f1535001608981bf0182001442b88469ca30ac49398a9915fa0864557426b846e1e241cb869d110609aa3f6c4c90fd937e636184e32659076609881d9034517ae27185ea9be3253c43f4dd58df61f848b08f449b5f0b349164da3802e14ba6cdc2cd1b35332e39e873b161d331637e87090545212698885d08d2719c4222821284a31b4412845fd8bfa0c6205fc035059602fc66288490d2621d46f34cc58fc202fc422887c997b45841174cbb80d2027a659c6f31039328e1b3908c992f34940db8cea992319542e5425184a2124263ec00321fe0d9c82a4c7b807a3c6c637d197092120c620983390e7620c261bc62522a5305672b92f30e99302691a925497bb113c33b930f042605f48d34bc7878a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeac1d682da8e1b11ec23e883e8d770f341e783c916991ae603384c725da4bec6cf40dd8682037235ac671032a084a012c03d00491abe19682ad20de22347a346a78bb6175c76643db9d9a3b5c2eb8ed0838f01a40e39286802b00541ed4693802a1ee22f7c015235d160e00a8d84890700548d34475802a11d2233c0152481017600a805c88c700546734115802a045222bc0151e2910ce00a869286af00541ab441f802a2f720a6c01502990c9600a878e805300540144195802a0652191c015232d0c5e00a8316830b00540c242c9802a435213bc0152309090600a8f70847f00546d0423d802a37b2115c0150bdd071e00a870c834f005449a4159802a24a209ac0150d75009e00a8026804b367c36881348043018c4e4401b8cb61874331858305910056012867914e2275c35393590d7205643d48015004a296433c81c7045228fc4d58ce507a6196c4208fd9086a4d8200ac025034e4d6452c867914e2297c0e386a7002a090400d86b90042114c19287a9083e2064814402594b24d6421981a70ce2071c35786a7047e08f4012936525b607fc1158403028e076c951931c804b4d640d38a710ce2071c3b28457262210a4102827708a64c7c3aa86a70d721ea435a81c70eca1d3c33880150482006c01280210d0e167c1158a1709064604807902325160c8c3528a7d19ca28943ab83d888af1a9c35a874f038e1a3c8138a170b3e4c7a219ca71038e1ad435387650e9e288440c9026834f069c5388432834f4d6435386b902b21ea453881c70d5e08fc11e936507ca2694353801b004a18cc8b6815517fa173c2e981a70ca207ac345809d04d110ce4e1898f12ee08644be441f8f3628c21b2c09d03d50d4e39d85890cb64542168c73b22a109de2088353262227ba115c015004207fc96581fc83f3174c2aa82f0838f4d640e38a7114be09dc0fc8229150107e6538822b08a230342169359038e297c13b821d0446281c4ef930f030e0de498481f88457071c9ac8a7114be09dc1a4821d26c6281a0e3c1c714e209dc21693112362270a0fcc6af0d724aea0e3ca7104ee4d641a481c703f208ac507873b0d4e1ad43a786b905a2360c51842d1802a090400d802118560c9422789c2845708ac39d836518560b421b2c6a70d72282c3d4926b07a641c410e822313c626d42278671028e39ea115c6a70d6a1d3c35c821d04460d943d49131147208ac934438188a228021b2c0150482006c0108c2b064a113c4d741f9838e29c41a48c471349071e5389359103229c41a4827726b20e040fc86a7002a090400d86b90042114419287a924d60d940fe80d10cde1abc353801b253e30dc509871d2382287c38b81c714350d960aa82d1844626d215ec96d12e6229441788e484870f4c20b8f57244e0fec16841f98702105c538834926b21a9c35a874f04ee0ca400a824100361ae4010873b08a20c943d481f903fa0af412187e50236044c4b790f51aea251434382970f0a44343eb9068857b1a9c35c87a91b9e090e111815524d107e6353827714e20e0435c9359048200841a484510036005419287a904861abc15e866f0e761ad43a78329016e07e41b286a70d720904010801b002a0c943d4821d044628e4934821522ca0c3c73b90f686cb105c11e8f890fca3a6c10e92f3145e26ec1b2916513d10e06538834926b21a9c35a874f141e1cec13b935906521a9c00a824100361ae411e802108a20c9460687a914621e6c9a38f8912de25141c08dcf03f2034474d836520d20a6414b91211aea1c5c090882921e90e0608d80b90f0a43d45288717105109de13b8381131e118c4d4438184ee4d641948381086a10dc21c898d130e25f498792f50cee0c3c1d791fa8703292c22b4277a6b20ca413b841f048608f41c0898f0866115e4c489ab26fa484432e899d1305107e9ac89ab04ee263c19486b50d4e0054120801b0042100c216874f13060d2439d83251312107c4c684351ead107e4c4898f135648ec7ab845724fe3394834427784ee119c4d44277a6fe107c13b537fa6b226ac35a86a7068e1d3c4c1873b0d4e1ae43d48ce5226105662148158a6fb26ac4c48ce526f70f4c42046078b5e189430342a184ae4ab2021c2a700860a827bfc701041701e48d240f383ba3dfa057c07101e603dc10580ae9e7f0c6c79f52e78e7e4b9a78bc0ad0a963c5a9bcc6730b5e4b845e652358cb61e6c91a891ea6ef0f543cd8179268d4dd621887f6a6e71b5436987f0a6e312749b7c5472499038601880e0825f00c4270812ea6db004c00781a28ecb4d643b253558cee467a952c03b092140ae26a902a9e3f136c78f520f865e483a900c05902c512ee31284baa3574a948d550a78daa4802260c40b214d037e2a880de86bf13ec26042d588320b52169c2d306bd468e94c91a2a4db0624936414d885205329a3c419268d484619c935484630f3c1184f47883a3d1a907c41d241d11b633b846c80a3110402847b98ce61ee440543db8ce61094223881324220f6a9b3c1551ed549f68eb916ca3cb16cc2e64ce79022479252cd35919cd275e4eb898f24fa2962673cce706521d929b1c42d262126a6120824313510e060af8380a6c30f944c6415987d60562673ca7119cd26768a2899ca6b34a949ac82dd08a626929abc3c506964d5a9afc34105d14b6e0eb92da85bb) (ReplayFast.packedGroup 6 0x108c22284568ff7058497a470d837a280c32fd2f50bef464c5ae85ef261d06f60de865f0efe29342fb8a570e1a271430c8a4b05ba28cc53083d50f36106c38b93770fba28444ab9145229a0e94529470d837a1dfc33785f714ae197c52691b1185618cc4988a1114661a2c530857b0c2e1c349a3914d11d11dfe40a83e910961a044b5919924163c5c2dd470d88ee11e44d745f78c4a1c3432f866d0bed1c3633681bd0e1a1dfc4f881bd0cbe2934336871708a611b40c389c30c4227123bfc68b0d1a10cc3bf88568e1b19b434681bd0e1a20544c8477fa28a06f423b89f113ca205c8cc8423141215542ab898d0e764252386d1450cda1a34345857b037a11e423d8217126a20544e28a55142230ac06c8a330ae223f48a6875f268e29822b9c47d08f21c320dec7fb037a15cc16e8a728ae706f43fd88e71432292c51d879b082e15cc3bf917691cf06f43fd91b113a2088c4cf477f837a1fec19e899e8ae706f43fd83d707a627446158a3a837b15cc33781bd0c1e1a2c2bd89d70c421c5c8a28a4b0efe25e44db89bd0e764d1c8a783b28eff19bc0de89d70c2e4d443bf887988a6107c93e477f93be27fc10e89a28ae706f4307875f13ae185c31089e113be29fa0dec1bd13c615cc4f08223135915ce2b988ef105e278c0de9145144e0ce420a8c2b26a2290c1e98f6108ba28b421c841f141115ce4f181bd13d2275a0dec573037a1dfc1e98a4b043a262a2b9c9d70e2e19bc32f845308da15cc90b89c310f2161447349c388ee11e485f90770dae23b6782871c90f319bc23b84790d0e41d44e190b28ae7275c98780d30eae15cc38b865f08da23b40b089e714ea21e4473c599134121e638b847708fa11e427688e711d223ac47f914d1286178c2f3877d0f0618ec3d9873b0666247c5238a1d145621e451e457388f211ec2c289c90ae623ec47349e788ee11e43128f67217e39c483b446da61e05ec23649c39e0a01fa0dec7e313ae1c5c8a281bc91db4bd44eb8717228a278c0de89e711da290c61589c291db45144f189e7144e275c38b92f5037a10e41e98b91119223b44f4c9c914f1279e4eb871725ea45144f181bd0efe0f0c1eb83d3149626f431992b48eff10e48a289d70e2e19bc23b847913ce1e6c4f487db0f5627ac46488ed128a13b42cc89ef06721cec3bf8757101e100c0ff815f131527be5258a0c93d710e48a28b910432283461589b693d345144eb895d12c223b441789c9172228724f3c4170e2e11dc23c87dd12ae25744b0914d11da20bc91984ed0ef211720dec9e51412292c4f5934707a606f24f1cb6f10222d0a4efd37922d9275e32f822d0ff6298c22991452356292c50a8a6b149e28dc19c917a90af215c34549c988ee11e438b858509d9181e3368606937712e48e1869f001e12724bbc0792381119e2169143018607fc064846691f30114037809e8ff725dc3fd82dd11f226ec4e1c21913c126ee4dd82dd12ee1fec47c8717087230ac52183d32362289c39e8339172246843c249bb91f2081432f822c8ff711dc23d87fa935f1c5c27648f991f214c432f89a98b462dba47cc8f91352197c23b8a6b0b1e26bc4d58a270e7a14fc05c89ac936b114c22b49af91f226a432f8a6b1356289c39e833911e6250406a49ab885a450c06181ff0192114c02e48f98cbe11dc23d87390cba105c1d2896f11ea23e429d49a98cbe11dc23d89f70b1e0b743fd8a08931b18844a4d14113612306460894892fb15fc2b745b99be616e43f849778cbe23e62c7857f14c9223e22884628cbf197c4bb859f0af625f423b847b111e267c4c789ad0ff7105c32e87fa911f197c4bb859f12fa223c536898d131e29e2447c65f131e197c4bb859f111e114c53986710af611dc23c930f25ea034c4d28a190ea6462439d925908521d5c51d880f0f3647fc86991df20f5223e4be833d0cbe19c44bb859f0af611dc4c68453042608544d28a27231202e439e84290a7e290c47c83d3105e223c97b83fd082a11724d2c42d228617bc0ff465f92ee167c2bd897d0cbe25fc4fd89fd134a28244c6c4170cba26324d2c65f12fa0cf423c847b102210c443484630e6211444f380db0eba15cc47d893f0f01267624b8d98931f114c8d5498d88ee11ec2ca87fb8e721fea198c331246d1c3638689090bc5262641d873f130f25bc47a854292fb197c4be884b13e218c493849838ce21a3a4bec59f0af6197c4be881507d211dc23c850309ee420a4bec97d0cde11dc23c847b14c2294c52a89f10cba1ce4229853b11e223d447d896f25324c3c06985730eba28a4077891f029a28ca4bec81102b249244f8488d8862118a32fc65f0c621d7a414c9311389197e32f863107d1197e40a865f0432085c4c8465f9052197c318888d0cde46ca4bbc63105e1223649a888d12ee15fc2c6899e92ef29b42ca89a0911b223452989cb13a124d633589d307522952446c7df03ea1c7e23b847d08f6197445e88f10e3d197e41484170c6211dc23d888d0cbe18ec33591b314da0e9439c896f11ea14ec2bd868a911b20a4318866f2366223420b87df03ea11f423d88bd12ce08741d2899e905319bc41449298f821822414c82914c22054472c6310d19223632e821d133d20a610e89ac8f731134231478f8cea12f23b2c70b14091d3e1cb8f2081c31b4427080e0875b)) (q (ReplayFast.packedGroup 6 0x39c87b415b8cee45941e68aee82af1e6c5258ae081e3107c07880970f2a1e6c5488ae0812f4bd40be83230cee4594577841f08ee1f9c4b688a5012e055c0f940f1a5ea19dc8b2817d064603c4997867722ca2bbc1e6841f03b61e543cd85d302b62b820edc4530cee076c3f1916515de10d420f84770fce21044b3896d0652229c45283eb15de10d422a92f502c219dc570834b12420db41cc87ab048a097c98d90f70546331440c868b253a17342e9847d8b624bf20abc13f02ae4d5c570447788ee11ee6e88b1888ef19749a88b0a8647105c1918b1888eb1c149ad423f8e1608fa1fbc4750906180a18bc6730b5e1fc43fa87a308061a4c6f9880c85b71c0427984b8847f46948ff820380ea214a0dec75d087e16f20b3c2db037a08fc101816714f6186c4ec89cb134e0c5640c802285b706f411f820302ce29ec30d87fa82cf06f411f8167030e0c545014167847e06f44ec831714060fdc0de823f062e280c101860f0b5e059c3e08a770cd619cc32b82db033607d400a896b150608f43ef852d14de15fc38f4167837a08fc18b8a0303ea080c4ec862114ce19cc2d786570c1e292421e8167079e11dc2118015088e2a0c3ef896b027e057c520834b0f36106c1b788a1114e22e46c382ab0f56103c16d8603096e46da23bc23f037a276418b8a0307ef086452d4317847e06f410189d90c42299c33985af0cae0c5c0cb80110162173a18bc67324310c560de823f1396296c10e89a6830703140658026822b4bd4987818322da4d4408a9288847f0c541018317047e24c43098a7e847f0c5c30783f7179a125c11f818b0302009c2d786730cae02b48b643f7862e18745e68bfd0dc2055453591950e861d8a11fcbcd02aa19cc96c84bd0eca07aa0cbc197047e08f44ce43178c3e183c4f08b5d0c3a184c4e689d5002a1c1c4e2822113610c56101847708f6196c18b8a4b0c3e26f418a861d0c26247c0fe81ff139a27544b780b7085a476447a89b70a86274218aca4b0cb61f7c307847d08f626f430e8613123e27344ea89670e0e26c40fa8314862f0c5c114820307ee06a48b6899f26f214f4308853a862f196c23d847d0fbe080c33d865112ce22f40fa83f7139645b452989f126a20c5a328c3f70cb6272c8a0815508221f9c3ca8bfd0ca2294c52b910f0c222932328c1550cb6450420887e70f2a2ff41fb8229133e443c32843f78cfa19ec32d873907ed19464d18611132d14ee4bc89970926272c8a0935122da2f2c4c88403018a19442d98221004e4a644bf43f788ee11f423d853b11ea25bc1fb87e88e0f19d42d7814f02ba173c6f1823f004e12dc3c745cf8cea16bc10891ad266e08fa2b9c5af0b9d080e10181bd0ae61c1c5418a7b0e1a06f400a8a5b04321fee49889d88e874de40aa91948e0f1c1c10185730e861fec5308221044e28240c389e08ff71fec504821b139627823fdc18713c208944d647438e0e00543a18221044e10c432f89488e8720a410d89348b9f189c2e74707840615cc53f870714ae197c11089fe8e0f080c409924913fe087c4d14573837a15cc53d853d8a7a295c4d1821f11de27fa29ec53d134515e633191548ae715e42b9821f04422644211821b228225e22b9c5790ae625fc32d847708f64bd49878707016e02a411f80cb0192267c4c489848e0f07f4339845325324c3c2d78de304790e2e1ea838a8ae715e429e857313e2272c11289b08ae7114c3398573030e08944e24579837a15e44d381bd0a7a296a2c1d1d7233115e62238673037a15cc50189cb134e085c4ec45738846115a29ec1bd045208741118a7b1406061c4ec447990760cac8bf42098b1219fa101c20908f224c42bc857302aa272c10186610e0e267c2c1847708f619fc49589250a7a2612383c6610ae611dc23d822914a6164c33f892b124a284429ec8f3085a2a9c29e4203939605542bc8573037a269c53781bd14b6080c383873f2362288a383c47708f6261c9a64203837a02dc05c8203085a288a2c1c57d134115e64d68155037a2a0c114896b14c115ce0de865b0cba29ba23cc20908f2272c2b9821f044226422b9c9cb08f215cc1de822913e115ce1de897e88f306f44d383bd140606f44e5821d14b50ef69a8867710f10c5e062831725e9082647481bd13b20ef432d89e1041225e423c8813138911e60de822913b108260de89d9077a19644e8865b13c210c4574847708f221a46bb8e6b0e861e844de81350ae626c410487b3137e160c38390c90b86420a104c1bd13b211f423c8209122222c48b389bf0f7e160c38390dc8ae706f44ec83bd0cb649244f043bd837a276423c847d077a1eac104890b124e198433f858913a50ef60de89d9077a27842b98813138a08a44bc4573a49226c40de89d9043e25e21dec7df0baa0ef44df857902c2068422985728af31f7c0de89d90cc211f423c883f0bc605c42bc43bd8fbe06f44ec866108fa11ec226857302c21fec4d881f5044222ec4e28971077a247c4de483f88fa11ec484883f03ea15e697a89b08ae706f44ec866108fa11e423d85e30ae624340fa882d136219dc87b82150eae034c2bc89d291d323a410d8225044e23f249ac65f13e123f647e897e8a871cfc2a148fd932223be33b881691d306f44748a03042e269a474c1bd0cee205c52d8223134d239e11e81fc902f) (q (ReplayFast.packedGroup 6 0x16cc0ab45f181721cf416c44758eba4a5a1d4c7490e8a04d2191c3231706088c64d41158cee114c05385f70425039e3ae848e814f017407380a7022a19441d4839186520e421d4c33b0751045607389cb014e017419e805d022a326c10f8bc4878b05240ff411580ba029c19d83a901ce0174053847b02290ea619e8c06822b0cd419e8c34814f11d407383a9022a029c60d80e708ea017464e821d17c630ac631837918fe0f141a58435261e4bd406981611722230c4649157114e25141ce87ab21ee1d5c94b8c41083e32c49a8858d19561cf43c0447581ce272c2f840a781ce18743868421241620549048275014e11d2386c115193a017430e89ab043a2f8a2f8c115196a17c402e461d822a32d402e861d043e2f8a30ec11501ce01740a98cb50be308a464e447b8e86107a1c8c81526850d4e3518f7282b718dc8d9415388420d1c8a3411582a61dfc0a980e7022a017423d85f102b64514615841706a610e45d7917b17290d4e10e835282b730ac0ad8757082e0e441ec843917a9056e615839107fa10e40ad8bd511164c5c5ca439187221ce410e8f57175d0e4662b8f5723620e422f8c66f185631442f88c8f228a301c39d934712de251464a858d0f0a1c5c643863710ad17c66158c510836197439c83a512de23d464a91f120d614f4603447b88f6107c9a883790be231dc6158467086a1c3462b45f186f218748f885f1086a119c5ff45f19856119c2f88bf48c3b31e439c8c2b086a3d5c62e447b883e32542339351180e47c46474477879a3d8208ac0e702a630ac02e91b108ee087408a861d06a72ebc9088b94822b30ac1bc92f506a605f408a847b0e1b48442f8c5f1182111ee6118c57139e2fd223bc4771869054e0a984550e1a266c073415380ba1cfc3b181530ec611ec073805d083e32bc3a19351183247c4654476380ba08a439fc47b0e7e039a23dc05d08f61d8c0a9876301ce017461f92f502fa46c460c89cf022a32a23b1c47b045201721a9c43706a51d0e21692a88e7f017464d821f178a32548d88c0723e2323c38fd351083d1c3623d89cb01cd11ee073805d193630d410f8bc50ca2301c23d8c8f22c2007c08a4651a362039a23dc6af19290e663c886ab0d6246421c8c7390e763042073c39100ba039c5c28223193a085c2198be28723039c328805d08f60e445bb914516760cdc20b8a4b0e762d541cc879b07a645d21c8c391043a2cb21c8c39113562cea1c8d1f116f909ae0d1926d0721056e21c815a82cf059c135470782ce1e62370c16726911a760b3869c8d27059c40e467b82ce209232ac1671041194623d822300b9187621c843717410fc606d875d07e10e669a3839888f711ec073877f16d1173e2cf884a8b7b1c5c3ed43f58e724a82196c2ad065a0b621f8c7390b2a0cd44b1878107ea0fc48ac447b81ce1dfc23d4543868e05da29ec0b7228514ee36988ec88f711ec02e8217178911ee073847b00ba10cc64a858d24a619c42278213134a301c90280ef029a3144069925923e21d5c64790f70f5614ec3cd934712da20ac94f87d90c42321a29dc433079e0f546368c5104b310a412c447b81ce10cc61a805d086626ac23bcc07192a0fae3ae80db2505039e1f580e7062a01721f6d14d0fbe4d34919864105a90fae073805d06470c8c1148b688733292c5aa4353886a30b2073c8ef01cd0c9620e83528647089402e41db8c3e0f5491a418986860f9c3e6415b886a2ee2073c05d01ce2e0c10b8be081cf017410f8225165901760ad865f00b9025e22984251332204c65086eb25c64c6a02ec15b00ba025c4d58b16812f039c57d80971631039e0ed805d9632056c02e8329158210740c48afb06921cec04b8b17240a494c07780e7152e0f5c52588e715c202dc979934685871e6c9bd418991de056e0ad893102b62ab402e8329163206241618afb087230ac8a28ae10be22c2a161c18903b70d1c02e41899632056c5568ac103122bec21c8c2b24222b820c4c9cb02b72ab454b821904362bec3bf8b1680bb06241618ae100ba056c57d81db16ba10c41e988110ebe223c0f2886115a10b0e615818980ba076c0ad8afb152e08644c78aac80bb056c57d8b1900ba076c0738aad087230ac570921123622b0202ec15b15f6076c54b8219155a19c422992f5261e4a644d28ac105862bbc8d1936d031210d41e5865500ba05340fe8ae110624a143ca854e8587076c0ad8afb152e0864556930f25ea2694560841704b210a41eb8ae1067245e212cc20103fe011c0efc44b0d6a02a4710415b82b6076e58b81db15f6088455692f5261e025c58c8b5d0bde464a04bc221155a089c54b867722ca2bbc04b8ad125ea05f420b91b115820cac6158ae1078a48dc8b68115118a02dc58588870e7e33020edc447267e0fb458b8a97043623bc556417788820f8499f415b88460b0a0acd14d268d055e0a792d281cf025c568867722ca2bbc0738b19079a18cc20b8f61118a23248a68945074a2c2c42b8b1101e31c5c2c2913a81cf19dc8b2845325324c3c0ac846310222bec79e931b012e1c1496a8c3b01ee02c41924097883e11ec98792f5012e077c07840978cee4c3c97a817d064645945778435083e11dc0b081570fce259c4b688a7114a056c4208097065207740738ae106960db41cc8245256d039e12c8a9102ee) (ReplayFast.packedGroup 6 0x3ce49b585b88be320445b68b3f25220f4c91b88c9128a17c45c040e98cd627dc5bc8a9916fe27845c383f1168e0d0c292921316ae03a42c080b712de23d40e349e193c227da335c9f716f22cf454c8023102627ba0f1c57f0cd6078a4fbca9924e627c632f831493df2dfc8f88b8693d703e40308e14848309040d249e9880e0aec8c649e7a6d232ea4f0d18315312736120880e936b0ce419e8a868e9310bc3a486d50fed24ae84390df09c2355a492c4090e5a4952491c92316820cf4544492386660cd454748fd88522a2a40ec75116c9109e21389e08c2b37dc49040af8c2a08941138677015e205c57b4129811e0d540944615815e20821e5c16b02d22ed21cfc3cb073d164e4868eb0815f089c057457d884e3e121c9c42d08ad02be11283930cbe0ba4057839311de017430a8661261e034c32c8679138619fc491892511f645342c988fd0eae3d8a2a1c0b711cd0e4e05783930a86464c05b82e904362f1430a8661171e19644e6873d136a19fa2a1c2e9043602bc1c98bc50c2a19842be892a8727292c174805d0c2a086c33c839310262d746bb925d0b4a171c874439385d20174330861504360e4a09bc16b02d22a8a057c0af043610b422b8aa4815f0ba42a18a4b0842111c10d852900ba198430a83930cee4c3c97a9299034604dc04780ae8727196440e8ab10b220e4c2c0445788a619dc22b49e587aa2b62094c12904ee03724f0c253104919d60b587b30bc9164e64c883b18090ba62c982e90cea2d941148a9293b316bc82a49a19cae0c5a2c9c6750b26276433a89e10cf216943b1873d1342197c3a9915293c31d8c4d089de8ea31d445b349df950e08a459a4751951e47c45b646758d6a276432f89d90cea089433c87630b4a1d4c93190f9102e2062393c7270ea1276e3ab879c93b30ac4174c763084616bc8cc918d015a4152074ceab08420ad4174913501d21d3413c8725130126d649288f31369275e39c8c168223044457f49b59b2a2f0a495cbc912562e3a4d8c75d065e0c9243cc179123d2086410821f044a2ca2414c829043e089458f41e3865e0ab421f85250eba078a060c0c11661164e2c98878934319d440b42fb816e466217bc2f705f6381c17c8dfc8e5f1cbc29749898e721cf459f472f8e5e103a17bd0051f7a0bdc72045f18afe26d21fac33b0be1071e32e83f482cf071c960406380c6059a486c33d136123e63bc8988912f10b44d041998332225a35ac59b1219112e22586b489eb13d447c40dd856a03724eac6cd25490b4e3ef82d293a7105497941678df2059a002c02b00091bc626f86f0860f0f3c9a7403980720c1a4e8c4d11d5d27265ba858b152515f62be821b139127362be821b0cbe27262c88bc0938b0fbc83049c38b121644646457d96ca15f45b349bf8e724d324dec6630cca2f0a4dac75d0e7a26d24dbc415245111e620b8478936b0cbc3c049b1866a0cec5f449af97d202e461847918c4e4b5a3c7c7010c051d3e3c691048e971e443c742eba14e182216fc2df19f20baa373c6f90e9d0d662aa86e685730b9c15440cd85724722063c2b5019a0ad43a5826f05920d6406349ad8ce618363fc860c9253063449449a78da64c023cec6730f3904260848e429347486c2e549a1a43a030a25ec5af133e12f404f499f808a01042e644bd80d601bc25e499d854e3c1424b4999a376125c38082a6892f0a9c24b829e932f138425649918ff218224c3c0d7130d263634f8b009317383c4c490eb0ee243ca4c4c76d0eee43b24c3c0d9187903a607482ec8dbf196c32c8b7a85df035c06d8b2a85d30bbc36f82e8930b13ac26f8d34924f26144938bc2930b036406d8b9c869f0d3c1ee83ba92ff1c2c37f851e92f316bc301807925ad252612992ac926b1f041df492781ae30ca44bc7c1112d125e36c871c84ab125c28e40c784aa031c013490d8b121644584490b8cca198c555408f856a023a12dc25b151d07be1eb81ee91fb198c24748e980e246d245dc6f90da21d3a44bc60921ee05ec429488b8e561aee058852e8337066c35d888a83371aec44b41938336064c01348a1987a03645d2489787ae0f4c5a5488b96b60f54621487996062a4a430c0c3228520fe41f8bcc8ae736648ef8572907f1a545fe425584aa009a412c2b526bd1f365828f1f233641d22fbcbf90cad095665992e882530ad41a08254803f007c2da812884ab10b412a418183160602061c0c30bed1e6603793148817102c94c8cb2832319d422782150426064413b47658b122aaa0c0c181004d1d8e52587630f9a1e648a288210eca20742c885290ec6451441086590ce6209410d8a9b123e1ce44b788f50b5e450c32b80b724f1209632c8ab1104a247c39c864512de23d429e854090532a7c10d8a88904b2ac44ed8a8490432a4c10d8aa8903b2a2c3fdc21b15411fa60c0814903d91f363b29267043e08943b287630f321f342948b308f9b451410f822516521964590891f12de23d42d79143016e19cc32b852307e91e662b587648f1f32cc2074765885a1d8c8a082b08ec710b433a89b48e7f0dd407d93750d46225a386c0a7022a19444a98d7723322d74212836306ea109423884472675194608a8813014d0456053811500ba194410e822312622cb2328c0a7022a01745e2821712622da230ec67b110117de064802682af)))) (q (q (ReplayFast.packedGroup 6 0x43e490b80ef24c61adc984888b1b920924068804918f920368b6871f23ad202e1a485930b4e2064805480998061ce460542ef87921ecc177473fa09a0b347e942bb8af61ffa154c8c302c20aa20c2c71f089e2d740c28431231a0aec39f840e8fe71f041f28cbe8fcf2f041148aa88fa708a454e47a3a4ba08a44e142d1883a0b423c9c9cb171d1d9621a8bbc874316dc1d0469580961a523acc1dd25e91d4602c914b04c51d2e92291ce8e8b0cf4592472d8e72236a204c409124a1cb48158fca8e87134485f47238e321c6c09a45918b222722375d2610dd61db43b891008dd7442c3bb91028d3b01e411f45b98b722c72030c14d00c117b62f781f08b7326c45954475963a089454e444596620894558440b81c6035c58a43c58152009a1adc58917850afe2cd8764812f292c04b8b9b044230844e58097105105f64938aca812f05f42dc85ed244230840a985b902fa17b49108c21084611141e28be71ef2308c8ea92f5057e025c60f840f184e1ecc99a835b0e760d4c0054399865e11d20fdc6ab25fd05f60be85ed149603ee33b84530e8610b41e2916525324a4c205874b03f6103c87b814501f505f633b84530bda292c2dc865f22ca4bd40be869d08460afc207839906b51a765f78c551362313a335c79306b5184e3da85f191061a722f6c677149616e42f6881715b117b62dc8a4b0cee089440b8b4c80870a9c02181e08b7f36a465d423f847e02d487b42bfa61e19dc22982bf0dd644fc87b41d18fce074418345bd95362a1c4d88a948b73292c2a18677252645b22d5c6130229157e6d492848a87089c1148a8a81571e6c3ec895512ae23fc8a680aa898310fc2df42c78696106446282c711464c6225fc4c1063d0b1e3ef88c3118a22e48a682c687db0fb4462446388c612be2578985125512be26c84e509ce34e2256cd57081a134c6a24463901235521ecc04f09390ee6382813486ab1a4c4a5879e829710141dc413d86aa052c09e43ab9be21e7a1b6c36d039606d4678436d9a5606cc76a4097812e4c3a1b0c79123750bbe30b85bc85af158c2af849b0a5a009a169c3e5077d04ce071875d026618bc94b40898986022215cc7170b0a1e120d2c41503490ace2bf87d28553229c490424587a62e42121c3d31ec106b62d789a0805310bc18b87450051064629387590e660acc391414d85de2d1406c8b1e81d333640868d0a804b00943bf80e881fb197407e40e18b5e1894338885f24a603bc0c8823d247a239a05cc21d165500960748025135602e2064c9a525e902e605c8b65151e1654592842d03fe450c06480b70cde2d9c0708b6d0fbe197439c83f1127a2d042d582b508a2195c43b889906821232070c42d03fe450c115875f16de2044992935d0b46144428784bf057221a205cc5f101722cac2928a85067a450c05b814d01c216e20a6c417038e07141d240e1885a07fc1158811264a2c8c9ae84bf241902e68a180b7043a02e42dc84170cba1ce41d2896f11ea12ba05cc21d085a204444784bf124627aa012c0e9004a038405c8b350bda2d9205cc0e101722ce439d89b5261e46242148b51268e0f4c06ac79b048645cc4e940b981c2105c1d2896f128a25b44528739136a1f8c3a9930f25ea02e454383d90eae462487b842916664cf43cd8f5701aa0f4c83483fb23be0db4256903481734bd4987807101a626d40d680b901de105c1d2896f11ea118439c865d029a150c4a388db07fa3d5c5a940b9882e0e944b7846110a21ce44da83491512165405c8f83024e0b5c4e9871100fa09141e182a8835b105c1d2896f08c21ce44da82f5086e273c23c8cc1241e0d2405b8cb704020b4c47e40e181c2197c5bd40e1931e2cfc4c48a9b0b2a02e4987918908522db44da930f25ea2d640d6875307a60d846d69003204e3f5c96092850d0e0fbc1d58d150092012c8078f991e5e3f9402c80e086c30bd497a930f061e311c18490f723fe4cf48268db720823e8c2d18687258217bc0338175098641646948e79265222020d6cb6d167e10543a98349169232dc65c8dad086e0ab40d685ef250a39cc02483611e5d06962318936804b06940128b650be32ca410e8a92804b009459a85ed8fc61d42012c65d137e25bc4a288f508c226d43f189890bda2c7454282d70b2a02e406a853f120200922f6c65d137e25bc47a89b50fc6262410e84391eae2a2c2148201016e12be46d8a94834b03a40d285b9086212bc4478b40895f223c544821d163d069617a81a5095e2dea2dccb6d1662087454d44639e2226da0d2c2f5034a118c2dc8b6d0ea62cfc5b08989066610dc20a83cd1fae11742f883ee8b7319bc3af88110b720b56406880b028a1c1479c82d50f85118e19481a508c617b45b68b3f16c2262421b8415079a11742f8c8c50852221c4dc82008bdb20447354463834a0bd40cd83ef095e1d4c231898920d912be337875f102212bc2dcc4030fe61fd412487a30e4d12be408866f101a19ac40542d58bda37ca0d2c2f505aa06945b6875313120ccc8138a4b08c72db419985f116b10696226866f0ebe118c4088f3d0b72069216aca4b05a910ae215846285ab113416a888d16b10b56194844d0cde0bd42f881a5101a1eac3358b6d0ea62cfc5988989086e4a441e99237055a07d466188c5118e0b5441584af07d119ae337875f0b73) (ReplayFast.packedGroup 6 0x24045c9421f841208740784209841203c454f843701ce48448d88a9c8413050c33780f101ce055431991b122da0bc422a83490b2610e4334841b0fc60d743cd83d305863d5c22e863d24c6230c46388570aaa088447f882b0c2e3f843ee84c906b5050e00d80f101ce473400d84550fc620640118ad3066648441618ac30cba4d9c58640f1841203c44e58b9c81e303c43bf820901e2039c8d8859317d21cec9a3896712de229c4a2916718520f940aa8633227a0bc4617857b02850826078877f043e082407391b1171e0fac5e1421f81e21dfc10480d701e2039c3f1835d0cde055431991b122da0bc42c98349043e088694f88570aaa03e42e98e091c0645ac26f8e0a843f0d242c987e30ea64774706873b0e72300a104c0f104121dfc565420981e21dfc073841b236245b42c98ab9016e0ab493d934681e3006c07387e301e2008c4e5881881e3006c4e58afc81cf039c4988209174a087456a40e7843e0824209893101ce08843378243118a23244438945236218cc5cc82ad07ea2f6442b80f117bd088610f821d0411087e10489311562090c4619157066646c456281bd1629039e00d8b1b043a2f9206dc6670eba036c2c6839901ce1e041808783247e15dc3ad86bf0e82019c49c88b68413272c00d82091262327c5e48aff187219bc06b91450b260d240ad8c8b0c2e18cc07c8e088437006c0118afc8413272c8d88593069224c45e48aff18721d4c6498c0b22da035c39e91dd1c1902be04a82a280932244248401b9496006c10483930092150c00d80af04120e4c0248ad9044a2d32104c01b015e082456c821f174d082611082291541076e579886515d5072655885ed1749065e4c3840a8037006c057865f12620ac20c4c6730f821e420a9c3cb0229006e0a9801b015e19e40ed87ab23f2054c51a897111ee006c30f865b0436089c057824882a7006c1128227015e2bfa060c4390ec9006e057801b018210b422b82b0818346c400dc0490182196c05786790562277c97a930f003608a451a83d312e620bc4db8a8923f203bc3d58c0905c2065c1e0401b815e012415892f513be030433c8a8f103a054c2968b670b16006c2228b63032e0c8a0a9c67708a64a6432d80af0cae467c0c181fd0b5e4a2c08a855d0cc20aea060c0af16da08a454d40af83921d8c10480af0842023c33b844725ea4a640a98eaa815f07241048189039203048a280af0556087c4e58b20855702bc4e58a8a839323bc06081c9044a072452587fa839301245258a8b043e2c820a9c15303910306477820926260824060822504362ac421181ff0cb604fc1a2817707162a8a060c209055603044bd804881830ba4060846f08f216a405342ab8412111c8a280490182108c8cc865b03fe02dc09f8425043e166c23a879b0676201416882ab0eae0d149754425883601245438e5f0f3625b41a28177114a2a34212918a8b73189c2d34583868a0f844fc884c884b0f2454642e195361eec91a42098412204c22384251aee21a45ae919305c20d8c97c44458cb616a2104c2090cee111c2c142098412111452582250ff5082622285b9044a196c30f8a3512e223dc10d8209155516e62dc8225088916e6222821b1561111647785bd0b7211143b180a70b7a292c060914508f2208432c821f07e22caa32cc65b0cc21ffc54545bd8ad611164778049088a16e69468a88888b01242de821f0b7211122dec0490b79184645085ed81b6035c5ef45e38e060efa205c40b15a916ae45688af105a243c95e45a98cc21ffa2c8c417106d162601787508af3186c33a4129885a04a2192c413064912be30784ae8487104c12144798b220092237c6df0049025e04b8c24827704ec33540af835202ba1fbc3f70fe9031e18d80c6857b104c15e42fd8a064dc2024c9cb009105262119351233207fc0628149004e06042d442bf857e0bf41678d9a857f3ddc6e6900e856f3eac84981391dbd055e2f681f28093012415b82bf056e055c02485e3126211bc23c867d02aa07f405b92e7090e2f342d5447980920adc498846f02ae178c2bc84790b11178e5e0821f15ed178606c8c988b132a948f88bc288f3087c57c446f9792087c57f42b788de012415b446f844216242378049149608a455083d312622ac423c8a9f0bc216843f98aa28bc308a40c68aa30b4310d4908446f82ae01240aa8589126216840fe80b704422f8c237883b12de23d46ca8bda8b43088433089310b1219640ab8049149608a45588aa10f461ffa2c4c04902ae08843f34325886a2f1a0abc04902ae0adc15fcb8f043e2ae215bc2210fa5055e15f82b7043e19940248af912622bfc8b68155018a26c456584510b12196c72f897111ee19fc307935103fe101c192802726f2055c2d08114864b487c1378327063a1d5c1948324856f012415f89311792397c4b888f70cb609248b69379056d0afe0248221045224c45588e5f12e223dc39d865b06720afc485867f0c1e05548b69379016e04544e983c30c2244f4116417fa1d6421c29c8dc4827b05fc09e45a18c2208b21dec5e112850826331820886b7081c2f14249937a0d6c33f40499396114c33b927d009219dc52586791262061c0aa9165083e45b402585d30b9a16c494a91f880930ef431a867708a6051c32f8759261e19e42d0867714961ad43a988191016)) (q (ReplayFast.packedGroup 6 0x6c5f5435b80362e8a1acc01b168d0cde00d859c8663006c57e432380362c3218fc01b0c450c5600d8bd68603006c5dd42ef80362ec2174c01b155d0b8600d8b6a858f006c64442c380362b8a15ec01b16ad0aee00d8c608573006c62942b180362e0a157c01b16bd0aae00d8b868553006c561425780362e5a12ac01b1625092600d8a98848f006c58d424580362dfa114c01b18bd089e00d8be4844b18c42e9421b8a361a1c28e40dd81ba4c5c1a0842d03e50656077844a825306545f840dd889210b415a91eb06824c5c06e82c9025249bc12b82a10da63dba0f9c2b52656232a0f6cbc9035f2bfc10b8b6d031730ac01141878f7a49420c0c62b0cda46ca0b7c451035d05460a8818682b701d405a41559e0a4a720a1c7eb0b9503f60a18bc88047055407e8023012e1c3431685af22da267c9bc883e81fb025c386802301fa19b40ad816e81fb008c07e81559262008c04b870d0c5a19b40aa8b2682e305c40c0415582aa16bc5e6857309de180a0c3cd19020e38420c0c74f0f1a418c3e7912482e31e54499878d220e1f54832416f82aa2ff48b68629179a1a549a881eb03fa03140c04023812e1c34498816f02e20f0c8d88187004505ce05680d082e3025c386817102e605542d7916d0c52267c41f87e903da062c0c14173813a05c604b870d0c5205540f9416f926220620b3c463095e059c49584dd2125059e27487868047006c10d802315c62b0c5578b1b08721e6c4184159a02604948724151823e043466f40e786662b52060c01b0045025e52580968133006c18a409781ce1dfc0608099228a0544498929b01ce451404b871f018219bc0ad8167043a2ecc5c5833d175a2ea439d858d0c2e1c5c0ac41678182039c5728ab515be2b6c19c873b0c2e1c5c2c28159857212844a08943229a23ac3f284ed0f2a121c0aa86330ba505460738099012e030456c893118aa1c7c5d38669228a2fbc337815b189e312c19d873b01b216349418617057212843ab893f23f623ec47f87ab260a15c204cc09901ce03f62d188d0813346c406089310d6e056404c916d016e059c5728adf15ba03f443240998182039c8d889310c6e0fa435b8753012e11444f485d506f2494c902841f01a608fc0a8809903fa07cc025851d050e0a6418f87570ff2002c0b787b3189231149418bec82df1ecc56b4167843a2ecc5c58bad23e22eaa0accad918aa313462791f117dd050e5e08bc323e22e3a09ec55706b10306060877f01cd030609e80e7126219bc31991b122da0bc405b8249018205641e9879b02ce087419e816f086a0c940a18841118e19744158b9305de215a0b7c3d3044a2e320b3c1671546168454e41678f360f4c334843902ce1ecc0b89167015622a430b914d10ae498c91341678f360f4c4188ab682b30304073863305e209242bd866f027a45b405b9141082246c4319809705ea1e6c0ac8793154a2ed44f6833b0e7620141a583c90f664d1c1fe82af12ce25b44b788a7114a25141ce839b13ea05cc0b7935304ce091c30e41598cd205640b3834b07921ecc0b891670d3202ac45480d90c2e453442b891f0cba32320b3cbfb06761cec9a3896f128a1e1438b885702cd05665738ab902b2459a060c0e7126204f4113863305e2092406091b102aa0f4c1148245177a0cf41a587b3064a230c46388a710560e74177816106ca2f4a124c0e722da46c431981551262025c2ea871f24a6481420f85a3258208fc02582550ba611f45e5424595e62ac456287b3086a4bd415482448453087421c8af3158a459c6fb8244844f039c498863305e245b48d88155027a025c2ea8c7115fe302c3d9822717921c7c9299205083e1d4c64985a3258208fc025873d04aa174c853800a844f0f241a585e10d31059e63491f118d505660ac88a8827b039c09e809681ab03549a3413d82aa18cc09e914122da0fa4202840702cd088639d818593a645cc15e4167889209b41f2915f077644f40f981830ff2059c19340e7812e266c00d80e715c6008c62988190cbe0882073c0971336039a0a1c41b08ba210432082c681cf050c07380970f36061400d87e31032008c38f8aaf087248448a28ac2830b006c3f1881900462c3439c8b130b4a15fc656414381ce1f8c40c821a81cf006c04b80e708f6061464f8b1b23f230748ea92f50f560cdc640816101f7185419240e781ce006c4988be5043a327a073c01b12622c6a04bc0970efe039c04b80fb185630845638143043a2e6a07dc0970efe025c0a18c2b01ce03ec1138229236208745c583eb175908a611380fb1856039c1148c4d228a2fbc1f58c4e845330ac8d88bef0d5e313a113c0fb185624c40738c55043a2eca07dcc2b1262039c5728ad923622ad439d916d06562a8405b8cc1110a455c0de8ade812f039c07d8c2b012d03ee615801b044e114c33b822901ce2b8c07d8bf7139e203462c42298036039c113865f0cee114c1b98c64844f039c4e58a4b0036314c110c01b12d22b8a073c35d01ce4c3c33b845301f645b4406855e843f23bc0784209a28a168a0a1c4530ce249f2078c01b13e10236261808c81cf050c319916d016e03c407391b1043e082419e866f07a608845c482258e76274c9a3422187a61e6c05b833d08360cc411088c710ae20ac30b924a84430f4c20d843706620b0c462865d110e) (q (ReplayFast.packedGroup 6 0x1c3201ccf0d226e3a7c7c7812b035600e21d9c51b06c60eca2d0c2c706c642ca2cec32306c61e122ccc0670de624b491781750eba13820aacf050a76055438e9163218241dc36c90c50e763d643cd825087731e2c1dc4591a6e645c22c7c65d0b21161e7ba8f5b098e3d422c2d01d202a134c7fd45819fc63fcc263900c8ae33f842698fdc8a9b3e4c2638f908987417481b84c720850cde2618336863f130c18f44898986122229bc4c325c9122e261848a8a67130c91844b1898612c2000c4c300011386261925e8957130c25540c989c20322271c4e30191137e26f80c88107020c06445218b0e032228fc5850191146e2cc80c889bb137406444db89b60322040c0810191139e27380c889db186406444eb8c2e032226bc4d70191135626a80c889a7134c06444d189a20322267c4cf0191133626680c88997132c06444c989920322263c4c70191131626280c8894b129406444a389460322274c4eb0191139627480c889b3139406440c78682031a242d28109d911f6242847c8793042c1e44195832a494a197c455004506f619781bc895b017c256442ba3ce079a0c3c673030d072621581e6818f11440634197832e0722260c4d9019112be8a2801a894318bc26040a78ca204544a980a688d74c5c54f443f8182005221dcea70bb2175c76444339d7e3a9c2ed8ffa881b1cbc32b4085810a0322204d243019110162a591da87870f0c4c584af13161dbc3ba902087db0f5c4f241eb87ae2bda0cfc06b24ee4ac40cf41b783d606da1b1c71701910d863d09024866306ec4cb8edc82cf059c29080c88647163c06442e98a6e10ea167c5b30ba10b2e0d0830b1d890b1e25080c88587112423542a991360aa46cb82cd1b850aa616582cf1eb9096e9aa802684ab4db491541ef83de096a124c51f081a0322123c44b1b6214cc6d9422d8a3610cc0644221881203220f3c01503ce0dbc07841e7802a03045b888131ca1064e1b78015949600520c2c5e90c86179a00ac185072600540c94185802a06140c9c0231ca10616154801506620ce40c982a905861e6c39d801506620b0c011824907a2061491941938cbe091a028c73b07d900560c9832304aa0b0c2118015048e160432e896f11ea3dec396401584aa064c191857f1396092400a88ef05d2204c567805d02d2079c1b98050832709544e5824911de0ba400a819300ba05a40bb88ef05d20ca41b9843f01c61d74260886311264a5c202419384aa0b0c4e5824907aa005447782e9084608b41b982f501c603e40c9846906c5064e2118e232332319c0c98220845b00541f0822c832703140c9422da3ee0052110c7c10f3a19cc2d789ad06c224d2070c621019315c41108c85058e2bd42ce8c8b0b4230041f58c2f0192321c070822c81930884163859d191619bc2a680c90b42300440787ab15ea062c5b1861b0b7a312c20f8217177d16f69a3879b12b103262de8221058e16746458c8515ea03243ab928318e916f61108c8515ea034c06c930f177d16868a280c9819208842b882c68193032440a85a08193088464189a90192322a2d4c5af18290326110822d15ea03246178467190a47c460040c9844208b457a8671139e30040648f5e8b4319bc2d1868e8b3b15344464221844208b42cd865f083e16741118adb0f362c1a2cecb4f0f362dca110c22d261e166c064917d083e45bc32f859d169e2dcc1108b368b3b08b4987859b019245f420f916f0cbe088c56d8b071576088611093468b3711540c5458b8b36449c2c591368b37166c3e287d12239166e89487c72211162e3e5911a836f06dc00d45778cd205a430d83d5015515ce33385788ae323bc116455f88a2219a2a7c373267d150e22386ac8a6b204c113452983fa07fc9438069222112fe97a8071261d103e059840e88eb23bc12b447191de0bba237c16b10850b2622882c9097d08ce20b87df065608ca206c40d08e211bc23a8d4689db0c4479644afa0321dac80d44ad8dea24ba242c1bf0366399223ecce9035633ca23dc0f106610fb621b82ad07da26da23cc79b204511d623884cf1ac511c6206846f09ca13346a4446f89d2139c3a1440d895a103427584d521650f2626883c888c71a9c8224457889a2732219c4330f9a3c7c242444ba06a413429a8db6888b1d343d386dd0ba510e62bf896288671f3421984dd098a3522219cd3909a241e2214c5af0cda114c0708e212532378c07b4425902a180220fc429040239a498785ef25e90c0e1ff83f317e60c0a205c05b010d0f1e2f7854e8717123c8de886486e70d143bf837311de0d6c10b89cb06b10dbe40980c082671a7c95f401586de091c211801513820dca00ac36f048e0f1c15488ef05d20e2c21e84710652005412a81330e190f1e1b78529048d0dbe1b78249084646c415482c308361f7c1c5834b11de0ba421e81f5268e259c4ba88b9055a0dca1b7c38b05860f1c20d834b0f3625ac09f836f0d82229432e896d06464d1c202d1450551046e2d28ca50236044c6e3411b999e046c6ac41c7839e073469741c5838e07142c043fd86622dc404c43f5873a1d4c80143c98ace0cda1e1c8f913161dcc3bd911e87831e6c15e43bb89be233448a831e804b10cc0c5401b80360092185c01b06150e7600d8c128737006c597439980362cf21c5c01b15e10dce00d8ad286cb) (ReplayFast.packedGroup 6 0x3cb40328003004e3cac1888f370f961fe479a4089801201940018033004e3cac79280890a023cb479b87d70fa21f2c7918f331e6a0bcc751809b1cce0dec72e82ba813706c41dd40899e4e009c01980650a2e0224004800301363cc42b284ab11c2245c79585191e46073c18f409b804e00cc03285171e56027428c871b1e46073c3e787d500363cd47998f3707722544395912281131bec1448f0e80cb009c79580330a263cb41b480891cce00cc2898f2d004e3cac3e887cb1e6e3ccc79a87f906f60194798408980660274044859f0036009c0e18f2a8113169401985310a263cb42838f2509f63c9c1428f0f00121b0c03386ef0962237448384888067009c79580331e4e134c7968089053a3c8a044c0271e5600cc79384d31e5a131c79286d722e21f3c79a403b8cda476a019c01d004e3cac380870b1e5a1f2c79a40098baa009c0048f2b1e5a1f2c79a87d71e46026c30d84eb0066006c249803b1d461764793870b09f6277201dc06b075e068c99791e48013009c795861b09d600ec2808f270bae3cd437f80971e6e1fe4004403b8136009c795861b09d6175401d801b0926056c37f80891d46069c79187d51e6647441db829e8113026c01d80271e56186c00d853109d6124c7928cf50062122c46c883d0bb2015c793808909f20e120d3d1ed075e4c842e5415b804e3cac2ea8f351bae175c7518f7f1e4d00ee04d8cf5004e17540008f270e0200ec6eb820b1d4500ee013809b19ea175401d815b03e1026e0138f2b0baa3cb43e587d10fae3cd47998f23258a0a8a019c0271e5600cc75185d91e4e1c2c79685d50fa23cdc3eb8f330ff23c8c8e88f3107be019672e87691e5d00ce796806500661c2c7938001013a33d2032c0271e56216c2698f26806717540194009804e3cac2ec8ea30baa0024019cf2d004e3cac3e887d71e6647b4791400980363cc4013850d0a26000c2b2824523ea156c79885d5004e3cac0198cf50a02144c004809d053a3c9c0018f230bb21594751874b041a073c00d91b3048900ce79886ff0baa009c795809b1e4e17640008ea3034e006c0328f250a0a156400180331b25069e01381cd1e550196018805b004e3cac097808d1e6620cc3c5892d00ca1f0a04dc07d1e621bfc0138f2b09e613e42f99327234a47fc79280031e1e0a7c6f2832100a63a8c2b4809b05fe06ec5a2415b80023c9c0ad82db1e49056e01d8ea300ae00047938701013706a40138f2b07ca04bc8e88f32807700048ff8f268003009c79584d5004e3cac0008ea30bb2026a000c03b1e4a0c340d480271e56000c0ad81d71e46048400081a70faa3cca0adc00302b6399c0168f370ff23cc409089d0834f056c013807d12fe00ec79281a7106624b403292d50baa026a032c389076e0192186c50506190e160908002861b009c7958f2d061a0da63eb8f22861b3cb40138f2b013617540ad807d05464b14435409b82b6016c0d48f37004e3cac04d84b10de6165a114c49f004e3cac18f8913245e12c437786fb1e5a3c3c28284b282b706a4013815b1e5500ee0d480271e5600ec0adcf350bae0ec404dc8e100ff245c18f403b804e127c03e84870a3a1bfc018805b03523cac38d812f011a3ccc41c878b122e0c7c0138f2b0baa17643e18ea307ca0edc9b2402780fe3cb411480270a2213dc2818cf51e4e3c9402d86c3006200ec0d486370bd620d448385330a62169201dc07f1e5a08a4013851119ea140c79284f71e4e016c04d80310076022c098c835120e37e204dc0310d8617ac00d88350a62179a01dc229004e144401d8cf480cb1ed4787403b8226041c0df81b31b26176c6f24027845218c401d80271e4e01fc796800300ca3cd42fa815b0621019603f8f2d00061f14242877511bd00ee11480271e4e13fc67a80031bca042c00a402780060da4792807f093e08b4013800900fe3cb41148015007601fc79686ef045212142c684e100ca019c7518f0f050a0c6c79185ff061900ee36188dd120e1654244402786d201fc24f822d1e4a000c1148f2d0baa025404d8015070a04c446e8907179e364c0548027240e00ea098c6ef0b1a12aa01dc5b500fe3cb424f88dd120e12142ca80c1244600ec73381310c190e168ae801486d30da4114850b19ea13c403f919d0b8a006c0df8e6686d318d411442bb8eea3cba114c07f06c63cb203fc07f1e4e142467a851504520aec00184c51e4a011431986251976002215dc5e90453142467a8e1f0a1233d414e850919ea145403f8f270006131479285c31e66171473385ed1e460e141b482bd0c520aec16382288bdb142467a829d03523c8c0e08e670bda06d475145ed8a1233d428a85c71e661f247318f348a131424001807f1e4e143c2658f2518e647ba2f4c6871e6d142609085088bcf241c29945099e6e01fc79384d10a123c94018805b0116274441a88331e62241c91787f91e6a1bdc270857f09151786481833680ff13f403f84811e6901fe7598cf51ed23a8c38084fd0bc20a1c03f8f0f1e4a13740188003103e37940838a688bc346ec14f45db9cce17bc75145d188aa062c00d822304322aa206dc33d086e036a2d9c7130f621f6a250c4550446062c00d446386c6147c89d41bd894206f20bfc32302fd0f6e1ed8463207a177c82f44638bb2118a259c285050e0922095c0970966))))) (q (q (q (ReplayFast.packedGroup 6 0x11e204cc35b0886153a021c69d040608fa002c41f0036026433b845325324bd4987929f000a14ec782916b11da126435281930076010c2b192750ac21a1c9a281d9238e4c6c623826d267a125a021d2f5261e19dc22992990bde0b3c0c1403b934617bc2e940058cee026400d929f08a64a640028013a50e1b1c0fe40058132006c00991330cee1a2c987929f01b6114c29880430a8e126c2aa803b148a47cc9458277022a248c0948349058213ac1b18d631b963a54882879b000904a627583632019010e04c801b002644cc33b929f08da4c3c97a841f00860fbc1d790f7228a082c98482a88087004c04c801b226619dc94f846d261e114c94c914504160aa41a49309061203bc87b82a511ce08f437181f8802719dc04c801b253e4c3c97a841f0c4a064c00986872636485c188933d061e0c6c02140f39fda3ff42658d1c8027026431281930cee006c94f824d08da4c3c97a841f002608b424d85b70cae14b4094819b07de0d8c82540138cee006c04c868f0c4a4a7c98792f508a64a64943912f0fde16fc079801309360b5c424830512a24c5a0cacd61099642f204cc01511de026206dc0db08520aaa06dca9b03262db419e867708a6064c08a801b25324bd4987816105620b2c54d81951186232420f915711f6229c4a28b591702210c06d8b611692063c192c0ef0306239a165d30f10222dbc3af931b242e167c1888591061e0d8c80f42b18cbe0aaa0cad30f0cee114c94c81930036197c04c841f16b2090c1928b4916c2065407780cb11cd05560c9801b07362a143a282cb06c6146c0aa87570562278c59842b18f0625048a684af163a4d1c5258b2082ab0b2c158815500c10b2e00d82cb07350ac600d839b05620b2e337929e8563064c5428745022a0d8c28d82cb02aa1d5c3c182b1165505562288a850326146c1b1811509d61d141cd866f003614c41c091fb10222cc45958319058e0d4c3438155217d0d4e1cd8811166211441b1866f1fde42cc29d8341216a1cec58e42cb950a064c5928115163e2cac28d913b0eba0ac649f88fb0811064e3bf80bb848a12bc1cc819305560c7c1b48193095e02ec97a801506160aac1cc873b055e0ac419d82cb06a604cc3e1932c86d312bc0c982ab06d208361ac8245041a0e621b4c0150b0603021b2c33b1f150c7e1b9820d87d6005205dc77f0562091405d88ef02c2006c1cd820d06b206f48a28398841b204c00d914505ea0dcc1558015073603640d0839925061d5c10640bb887e02ec2e7801a817713ac477831f058e02ec28f874b102a0e6c2d38a5d00290c7e16380bb21921dfc31c43118cde114c90b931b0e0a14ac32b93390b6e475c2b0430d8686110c15a842113024bac99842f38a8e4a2a16dcd110587132c7f042bb89aa131c68542a98b0215c426484df1fe109ce2019246849b146c28f8a9484531c84370420d87c209b416140af84e602ba105c9b5151e0cec59a41d788920ad495541cf821a049466d41c389d604520ddc1bb1c5238cc2648e46837706ec71284df1c6906ee26384d31c5506c60d880c909aa13a471291cb1c5506c671484e30996391c8e58e32834f068c6e58dc1098e36f20d1c1a31b7613246df41a389a6137c6dc409b8136062a0adc18b02b6026e2b5842312ea026a04bc0970e19056e1c8818a815b423c85d84cb1abd02260568088828f353c2628d5c8213048c08441318262134c26390a08263441c264909a81ff114c33886370eb2051c4ce409d823e0464666409b866a0cec1b24025840a009419d833d08f615ac23a40898a9614ba019c03309ce130468540339a1e03247ef4009800208d4004829d050e01fc044809b09aa03247fd80331f263f7436a86f918e639c47fe8da71fee458c354809d1fea0aa4365824d0e423c8443687af0d25026e03f8d011a1a346c35c87c71a16347468c86d718e639c48b18cc71a2e1aa404d8d15013b154c985409b8df6019c11a86cb049a1c84436892d18b61ebc45b408980fe1bfc0448d0d098e4a7468540898dfe1354064929d1fb901fe03f8d0f09aa3fba03fc4cd09ce343202bc103002900ce7fc87c71ff500263808001053a0a1c0048d01113e342c260803d0da2343c40f8cd50e3a1b4c36a8d151a321f1c68d8d1d004e1fe468b4027846a1bd4256872110f6220c3838f1280130a1c0648009113e3e42004c0270192139c38080e10002227c7ef881f1c061c748b186d31fd21f1c7f580331b4a1fe400440338e02458c7f487c71fd603842fe87010e3a1a8c8b18c910066006c1f283b50f8500ce2028b9e804f032444f8fec801303fc41a883323a624b412684ad204100060138f2b006633d400084e909ce13540648f2d00063c9c792870125390006004803319ea009c79581cd000100b6927808a801300cc67a80271e56015c02c805b1d463c3c79380091e460a1c79687cb011100260198cf500b23c3c02d8f270e1e015c75180271e561f543e78f3323fa3cd2000c03319ea00b479380010036124c0198cf50012009c03f8f2a805b00b47968009006633d40138f2b09e601fe792803100fd00b604d803319ea00b42778f25026217aa016c0271e561f447998711001200cc67a81670b92399c016807f811a01fc41c409b804e3cac3eb8f230e2200240198f2704521472044d1ff1e6900ce01980890a1a) (ReplayFast.packedGroup 6 0x3a746d7402187761b5c019829d1a661c6c36986d900420034024907b1e9600bc6d78875258601640e7829d1a66047c04381cd0ffa41da1ddc0210da61b5c14e8033077634ec36a8d3f039e1c6c006876d1a7a1fe46a087fd0f8e34da1ddc1cf0066003436b86d30e3613541dd87fd21290eee38d84d5039e1b5c36c8021001a00cc02483bb0d0e3d3c017876d1b5e0cc484b43bb80421c6c26a81cf0dae1b64006803300920eec3fe8f4e877700bc6d7886d125a05d419a8014839f00cc14e86d71a86420c36986d70066073c854433190da24b41e342a1a586102a0e7c0330db21b5c7aa871b0dae00840068033009200bc6d7886d125a05d490082f5237e42aa024c2871f5a0a1c7d3829d1a0613543fe8faa806700cc02481cf00621c6c265800d00421b6436986bd0ffa31bc7b290ff21ad073e38d8049099603240108287053a1b6436982771f623d6487f805910da24b490090c32192040e8df87f905ea4c34863404980420a7436c86d30d7a040c67b8d4b007a0122081c00d050e0a7438d84c7039e040c68385a7053a0a1c00686871a11073e467800d0db21c6c35e8033039e079601e8490839f0a7467d85a70d0e33fa081c6d9053a0084033892d02ea058c17a91bf19fa00f4010829d0da61af48df8d73009343fc43a88d7092200ce38d800d0a62168a006c021050e0a741b786d90dae1b4c38d800304ae00cc1c88daf10da24b41dd871b0dae0dbc14e828700421b64001800d009200cc36a814704ae1b4c1c88daf10da24b40e7887511ae132c74389d507ca14c4081809b010a006a0e7cd351f5241d490081750542422a019c0330019040e081801482f744ac00d400d8db20dbc14e86d704ae000c010828705321b4c38d86bd010200340f28d591b5e21d446b84910a62040c00a876d0136356c00d817b039d0796006808101923edc8708daf10da24b490090e302f638ec3f086f921ce1fe4101400d810242148448d351f5236bc166886d10ea24b49619201211605ec71387e1001a1be4847885b0661020604090851a6a135483a40818102032426590b0810335142638d5480930794019804901010f9636c836f0006008414e86d704ae1c6c36983911b5e21d446b86bd02061242040c6d906de000c010829d0dae095c38d86d3072236bc436892d0102006a1c8c391211102060108287053a0dbc36b871b07761c6c1b7829d0dae008414380810812480419691bf05ea099c37c83e50159012601986d906de0a7436b82570006008414386d30e3614c435e80490812103c43d9201065a46fc17a8175216a41d46378dae881f241c8e984911b5e4222024c6bd1a6a01241dd44099f52132c7d743e5a4020cb48df87f905ea05d485e432d865a422a1ddcd351a8a34141dd83c782ea0a8617a91be80673da436c836f053a1b5c12b800300420a1c38d80330a622e7c24086070d7a0a8419d8014854348b443a88d7092234d47d48edd0dce423a019c71b0d421a7c1e34021850e0a6414e836f0db21b5c36986d50e361af400082a11fbe401c0198fff1f2a343c1ef8f691d82400c7ef8235090240243c486f91176008439a85f085430a8436c871b0dae1b5414e829907ca10165cf86a50b4d0a8638d87fd0e36101415091bf0902478c5cf42a18542169a202c299053a1b5c38d84050d0e03ca202c71b0b4d0f9600482db85b63fc21f0c4cb1fe10a86343848102dd073e04281cf1a1d040e298828705320a741b786d90da61c6c2d1800302060b047a2886d125a0f841f283bb237e10b415043e58d421a7c5cf91c10cda005c297856d0d150f8636b86a10d3e00cc7ff8d0f09963fbc1e3cb9f2382368c2b643bb877635146828dd91ab50eee265832d24023eba081c6d90a62168c00186d70da61b5434f83bb06d214c42d1926302060f1c16683df9a1e132c7f743c78a62498c2d189d70d4a029c04b82c7003602146a24103870e470496f810287770e441dbc6a5173d0e4685a84cb1ab109de13b8d4b098e35921c2c0e10f3621e21bdc37f02de46fa1b7c71b0a3e0c8c28d8b090e36146c28f857b0dae1b4c36a92f11f02158c1b78af906f609341c2821915550e1698783c725e90dee45a801486df1c6c28d857b109600521b4c8110fe10b3e1678ca70e7a305a11fc69f047e005c8e0435b91c6022a1a9c35b06a6137426d8d2686b740bc69184e320950d4e68f84e520650cb626584dd216d0c663d2842a860b15fc46d88c10f09072622681c8828f051c85c8d5d0996423217dd09720fa135469e42e99eda0c6440742d9a37e489216bcd7921ae132c85442cf8e761ce460742cb881e195a156c2a51a9635942638d3a854b09dc84a84d520f509de06484cb2181095e0018889007a34d20a3c14720fe134469f414789ba051a123c44b05d2091a11fc6a1093214ba101c203213a43a426e8d6c8407080c84884e71a85080e26080c91ac107e61b184eb0fb5076616384ed0309060e825902f099240ea06dc2570306036c060418381820bec1b9832904ae0ab452582ef08320b64230896f0a6a292c177934704ad036e39d85348133095c04c82fb01b5026612b833b06de089c39d847904ae0dbc113873b08321e543f2896f08c2466405b832d0131036e060846506ba0cec06d88130f2a030423283e108be089c402921d1cd9036e3fb82270e76)) (q (ReplayFast.packedGroup 6 0x354c6988cff19c2342401e8f1b06620e0a010c00d0e361b5436b80210106024c06487d51a61024e3ea9038810735fc06490ac80431b54006871b0b4e1b5c78e80070db20084240837a804342746b6906122363df477f80311e3621bc0dc40078dae1c6c01080070106024c074410385863fc2074c0e9050646ec079810d080103a668481071c01024e041800700420a6c1448f9b021a3802041c00700421c6c2d185310b4e003436c86d70daa1a7c35e868701060a6c144801d01d2024c2a640e99bfe04347cb40838d0e020c0748dff020e341a074c3b7007637ec0838d0281071a1c14191bb1cea00ec074811f09aa3f72003c0210e36169c2d18531001a1b6436b86d30daa1a7c1c380830206001c34381190162108413b815b0506079467d8d1104270d9c166825083cb047c1f0415b9f62132c68341198e36169c00386870106008414d828901263e5a003c0210e361b5c36986d5000e0a6c144825b1f35001e38d81030d3e0e1c0108007010f3ed42658d08800f1c6c2d386d30dae168c054869f070e1a841418073010e03dc3388e1304da03cc012868d07f2046408f8cd30112001c8d141038d3e1c6c1c380210dae040c7d68289050603cc08f8d428207020c010871b0b4e1b5c343815b1a6e3eac08f82831fc1020e34f871b070e008436b86d30106040c0ad81e51a663e9c08f82831fb9079638d86d50dae183c34f838701061b4c006810302b602c426a814c82b7008436b829b0512024c7c841038c1e168c2d39083020601a473d8086820713546a140838d3e1c6c1c380210b4614c400686d90dae1b5435e84c700760a247ce87d51f6500ee064860f020602c2010c71b0b4e003436b86d50d3e056c0f2868700420e1c01d80b10536404c7fc84c71fd100ee36986d70b46169c05486850d0e1b540418069010e03dc227803b0425020e34f83870b461b6436b808303e2032426a87d5205907c634f83870a621af4081814d8faa347a081c4c719ee31ec69040838dae169c343869f070e1b4c2d180a90db210840418d37020333ec6a3803d1e3621b4496822f02ea33bc053c2f522b5020e34f83870b4e1a1c2d185310db21b5c36986d50106044c0538f4f20ee3c6c436892d045e00ec76f40a780b21a7c1c386d909963d646df8f1b10da21d449688d7020627548618e890dea17bc4398ee680431c6c0f285a70d0e056c00686d90dae1b54350869f0042029c080829b003a0f1a080c10119ba37bc7148e1d0106016426581131e3638cc6c4886d173e022449683b524ca393a080c10101921f5470b41018faa335a053ce111c9a38b414d80c919bd008638d81e50b4e1a1c00686d90dae1b4c36a86a10042040408380a71a5a35a40588cd10f9e2e7c04483b51af9029e2d386870d42009c27587d50f8e029c6648d1f1a5e022426383b51a41009e35e8d251a6e33ec6b287c9007a35ac01387f91acd02c6205840480431b5438d85a703ca4c3c010836d0d0e056c12f800d0db21b5c34f829b003a0c841f2880106260c748d4818b0335008602f836d0e36169c0f2868702b6168c298800d0db21b5c36a869f0d7a46fc49380b1095a21ec8e9814d00420a6c03283e507a6093c01e8bd0804312b443d82ff0dea097c11b800d0db21b5c36986d50e361a7c35e849706920b043a4861103e2102c0108797045107c68e984050f2e1e6c370824b0e423dda0a6c01d22d22662058c14d003a3c740f880b0829b053414d82fb08be041c6b3445f8816038409784c71a990db638d85a7102a07920a6cff71fce131c80840b186da0532054c0b101521582215d0ad0996436a1c1cd311af635fc6a18cff095a0b5601e8f4c83cb1c6c2d386d304be1b5c72a842b03ca0a6c16a80ff8b4e168c72a868d00d2021c9a280ff0a510b56346837b0776003436c86d5261e112c3168601033646a41c1831d05a9112e006871b187627cc8df884f0893077423f81e083cb10ac38d85a706f6168c72a868d0902097c1dd86d50a62003436c86d70d3e1af424b844918760e244f991bf05ea0c3c2258d530db21b5c35e817510f6241c67f81e51a85112e041810700b2098c43d91d30896132c7168f1b1bd1112e6f58e3706ce1622224c5a71caa1a3431686010887292c0cd442b8e36169c36a86d70d4a1c6c2d3825f02b60dec72a868d08561204006869f187627cc8df844305363f6a221c497061e34c408384cb1c3110ae00686d7207110866929031099640f220cc41909aa032484144199aa6131c6a1440b881634fc2638d4e881f132c864440b89aa032483f4405a13243142658d6887cb3f3c7e884c71fa90f1e7048e03098e38121ddc00d24163ad48df415b84be0034194809308e61c6c72a85a70126003436c8329053e168c346815b077601a44f393450a510eee98783c684b7168c0348087004a4a1c363927481271c6c00686d906520a7c2d385a30d0e096c98783bb012644cc1e3d145067a0cec1058217171d0eee38d85a704b6003436c8329053e20541dd818b250e08021ddc71b0652168c139890d019e269a12dc71b001a1b64194829f00d21b4c36b85a3010e009400941cfa50e07f2043d26f238a1582024c25b24dd008601090a5098e434a010c02120f640d47a9817506ce4462010c4c71eba41041b38250801b008400686d70daa1c6c2024033805e) (q (ReplayFast.packedGroup 6 0x1fe40054027801a0dbc00386d3004a413436a90f50db2000c36b9089007a3c6c436892d1f761c6c1c890b50536019c0ba809302c60152012c021000e00341b786d90dae1b5438d8025009246fc3fc82f500c6009c01d804c804f3f4c817903b0536009a01dc081010e0a6c01d80ad10da0e3c37c8264810f1f248044081a00e0a6c0a34063809246fc17a80210ff21b641b780070006003436b86d50e361a7c35e801d070e2e7c8e08f1d04ae175402980e900c621ec43f888123a62474961824f0102414476790530df21e241cb87b680c7098c13386f920a60e3477a4049804a1b641b780070006003436b86d50e361a7c35e8049003a0e1c78e825700c6021c05380891c3639048398ddc814f3e7c7df8d0501923edc24080b0811312b46ad904f2682032487d848121c5021e7d4908b095a389a031c87b23a6093c043887b23a6093c44092c3010241447cf8d23209e386c76780c90e420bfc03190490902414a040c3671aba46e472140498db20dbc001800d0dae1b4c36a871b010221ec8e9803b053601247ef4081801a0dbc36b871b01260a6c0448081006502262048d04810302040538d45216e01649a086f5116e02b4439838901123b92053c08100ce08bc3da9265071202b461d85f919da132c76e40939fa63f7c7ca8fef098e019c11787b51ffe49947608389201202262fc8c3a804b008436c836f000e000c00686d70da61b5438d869f0d7a0ca4166829f003a0224436892d014e024c05482f505ee03e401285be81530ca4166808910da24b405440938d3e00748df87f905ea024c074cf9f1f7e02c63e48fc0814f1af436a86d30dae0dbc00680070db2000c19482cd011221c444e886d125a1a7c38d829f003a00843b680a7065202a484590b71f7a413c17a82f7098e08bc2df90e303ba3bca054c76d216e05d47de40a7a37e1fe417a833f0126116c7cf409382ea42ec81d87c921710226024824b010f328c817405585ea46fc879402186de001c36b871b087e008414491bb00a9020e1ef8fde80ab06548484021800e00341b7871b004101367ca840905363412024c03d1e8a1cfc78d9007059a43d201dc00304ae051c78d8033a05e40ec013c4cb1a45008636c80030dae1b5434f86bd21223f0c63e803d049e21b4496837b004246fc17a8175217a0074240820280430e0490b90fd01f212b47224007800e008414480150076009c34f871b003a0a6c00686d90dae1b4c33783bb06f6012407f930f089618b430081ef0065012601d800707d2005201dc007002a1c6c2d1869f00420074144829b001a1b6436b86d30daa1a84343804d011201540418087157e0da401d930f158a2a74049804908a2130c18e879b23522ad2049c5931566038c1e340878e360822041c81500290156350804d0112001c00a871b004e1a7c010801d001a1b5c36986d50e76205400a86870b460a6c1b4803b261e07b419c83e5078e01240cb404d8e36168c00380150dae1b4c34386d5134500ce7ed9039208e3e947a490cd1c45009e34f871b0042007400386d30daa005401390d3009a131c88686872261009e006800700420a6c00a92390e361b4c36b800d000e008434f801d002a009c8209035098e4164343906c804f1c6c36986d70db20034003802105360a2434f801d002a1a840198089004e01547e6902705ea0be48df912c804f168c343803b0092020c2c982c10faa009a041cfe51fea131c80740498626062c0f7403b807e02a4034804880671c6c36a86d30dae001c01080150b461584296803b00d203dc17a803300ab1c6c36986d70db20084144869f003a3f3485490d71f1a0b540ba403b8e36168c29886d50da61b5c36c800700420a6c144801500763f348138f8d1cb202fc6e9403b8b4600ce34389a2804f42547bb90c11c9237547e34021800e005438d802123760a0c003800d0db21b5c36a80270d0e00ec01991bb01e6024c3b6805501d2132c86c831b237d01566988cff1af6116c16690ff237e3aa4438403381e640e47aa8d43039600cc02d908280771a1c36991bb0dae0b5a013c71b004246ec1418007001a1b6436b86d30daa1af402a85a30a6202a41d3802700760bec0418d0b0eda34ea041c2a509aa1db47ee4027804e040c15280870eda016c86140558e3600848dd8283000e003436a86d30dae02c436c86bd0b4614c40418421014e021c02980550361029e6888d3719f6084c6b240838162046401d808709aa015471240279a2235943b68d6680431b5c36a871b0b4e0edc006871b0b4e008434385a30a62001c36c86d70da61b5435e80a70106040405886bd0232009c66e411980760532080cd070076340a041c00d0e361b6436b86d30daa020a053c08700b601647d8803b1f4d021e05880a70842072c0438f4f09963d62053c03b09aa07348168f4b010f00bc74e8f1a810702a405885310d7a020c0f88d36810702c401d815b02021082010c69f001a1c6c2d180070db21b5c36986d500420e1c05480930106350c6a98d3119fe342401e8f1b10da24b41178175014e33ca041c08320723d54841802f1e36072c15088748107021c01884cb00b2411c7b28f1b03963a72010c00d0e361b6436b86d50042020c049c42b1afd020e04180e920723d54717802f012503a601884cb1c72411c7b280939e3621bc8dc40839a86) (ReplayFast.packedGroup 6 0xc216808f0cde011c13680c71ed622548fd4047a36212bc00191b100ee00fc1f7819b00f201ec21684670cde023c023813b03424cd47a191b681371ce45e040798006026c8d89145003601ec03b803f08ce066c1f780ab022a068405d80c1010a143c03c40c199d6088c1e540bb8006068408a83ef03361a1c09b8ed881571894001409b800618c48d88077007e0fbc0cd834100f610b415a914505be0d4c012933281333b7477284c91de101fe0cd809080f70d04001842d056a119c10092c90c0901e61a082a680ef000c02b842d111d01ce28d8323009101c628e822080ab00f413d4047831a325a01fc77f0005005616d803f05763f72001c003002900fe16d82bb01923432019c79b02f2489a011c8e7007e225c0684003818200cc01180470006204c155400380aa106c3ef8033008e091410f839b01b207d42c6802301761e6c038839906764a0c9a380030eae259c4b6896f0f3a229442882af13ea049c1a5843d058901c60238033095d011e01180090a85008e023805506ba00cc01182e080ab011c019805500e20ff4170407180aa111c0384055808e0ae401989cb0579011e0608455103200cc02a87e30562011a02ac1e7065d011e22a8054806700cc0048177042e00cc477815b044e10fc023865103520c2c18084470c361ecc1e7807105de02ac20d879b0c760742038c0092291011e5258047042e00cc21f8813044e11c44ec8523233202dc0e28315228a15440a6404791de00ce0d480f124e500263bf89cb068e00cc0ad821700f5000e477807d0efe000c04b80bb0012011c0dc8ce3031a15140388194808f000c04b88ef02ee068402380090efe02ec08f81cd1d85015e8a280dc808f1dfc0018097036602ea004c0090006025c3bf8073017500260bb877f11de000c04b80bb00120c2c0d0811f0226048408381cb042e06fc06d8e611d7a362c7608ddb008e0f9c94284710aae0262004c77f0006025c05d815b084623bc5258347023e085c0d9884d03fe11c411381a10b8e1e6c7634003949601dc004877f02b623bc4e58627010a0e6c15582bd0f36169c001834700f5000e3138085003601f403c80570b86033c065839904ba091429080d90006381c71382cd099638fc71885510ad901e60848e110216401a03bc77f0012056c08f812100ee01e403f834501360aac15e896b0f36171c2dc90068137189c042407f91de03e203cc42311de25d407c407791de484c07c4073842e00ca004c0090efe01f40b18177028e10fa004c77f00fa056c477800900e616942b5809b194a10fc1ce875307ea11a408d80d702ae38fa039c07d003602142d2807300ee491407c819d04ea0d0c755830d0aea49bc25b899080ef01f40cb81b9032901ce00d85a500e6085c06d4073803601f42ba92df24de06c2004c77f00fa056c21188ef228a46644b58c67018a0524004816111d246d403b807900e616bc07a81b900fe097415190a7136503d62118009228a05240b0896b11de23a403991b500ee319c3bf815b00fa2edc0ca807b8556091418f839880e71dfc47783e7242606541ac839b048a06f41cc40098292451403983e7001101ce3bf815b031a0aac1228399063e1aca004c1490846319c4b591990efe056c47781b9018a451403e807f04ba08f40398e75138e12dc03d82a3023e0022039c07300ea0bac151407f8b5e01f40ee815101ea01d496385cb0aaa056408f807e83bb4b1c04283c1055506e6234843e836301f40cbc1cd1ce906560e68107039638720c6c1cd260d058e04b83e30c15056e409877f087d053623880db0131035e1b980d701b5051e234839506e60bd400a83470066085c10682aa8233178427040e7867a039a081d099218a132488240ff8c5203fa080c0f30bc61c7207fc929031a46ec3e082d281e7001c8b840d587aa0e12024c0d50092174457b40d581aa23bc57b40d581e62aa497a841f261e269456e80d5157903ce10285d081ab03cc2298455002a10d45758379003607ac44683391996035458740f38cbe484458740e98a2a4a9a058d047003602b60e581c1036a354c74781d51dd902a6053800708a245c416c88068127012405480491572024c02e8015043210a454e40a983162a1a049c09300922ae2053c00711d9024e22a8093014e2a72049c093083e2ad2053c18b04322a1a049c093014e2a1a049c41304322a7432f80931589029e024818a8127012455c83d3002a1e6c0c5866f150e186c10c8a9d25ea114c0b082152532024c0698ab7031e029c4ab8961229a20bc1d28f61157a0c9455940a7802a19bc3ee87d906c61eac94f880f157a2afc3ab86670715024e21a87b3060e4b346c34091a0ce40e4264904681133ff42648fec810f02443a94083858e42fa040c419213a103c6b6406380ea08b202ac18b1ca10136165840c80931dfc00a403b887610ca019c8ef068e036a013c2670bf61382012c6fd0043001c38e401d805e022a006c00d003a432c26290ea803b136c26490b4801b427c83d84cf2111001e1b780070dae1c6c00e91bb05121b4c1c882830106008400680ad0ff21db41968d5a801b0dbc00386d50dae1c6c00e91bb0512051c00687c90065007601086d906de001c001800d0dae1b4c36a871b0d3e0094826908921ea3eec01e8f1b10da24b4013801d070e356471f93410112)))) (q (q (ReplayFast.packedGroup 6 0x46648a2820104e6164a0bfc0e9028e05fc116403981d2051c116803902ff4b3c65d40398e620ca4106865101d2051c11682cd058a04341e182cb0eee0b1c251817f0ac61fe454a9287007201ac2ef809882ff03a40a3822d003601240bf928700da01ac7dc809902d24a3a162c2c5099238f2166c777210d0b2e3bb90b2858b38d471884db1c490aae063836a84371fe4063821b0b4509ee36d83b88493144c2d141f1823607c2113c03f031507c6079802503e108463589322833f0aac010410b844e01040ea8cbb10a500660858cbb013e084400c819e847f02ac13d416782ce08fc12440758b5e097403a42bf87ae249a15ec2ed057e024a132c259138e075403842298af601cc114810b02ad08a6132857f0452006c2ca8aab007e086457c4265857a00fc13242bd89420122114c57b0452025a05cca9501722d9a03bc099035601da056c0ad208d08f614d828913ce0c820cacef709b63c0a04cc099047a065476d40b18036024405881b51dc61324781426785aa3bb211ec4db098a3ba20cac2cd013101d6055816700e216bc0a886570a5a152c11e807512f246640558167020e01c48dd8195228a080420184070ff20c9c064c3490b26032211ec0ab047a096203bc07704cd081e0b48aaa82e707f479d8657009605ca0c1c20703050ac626284db1fe5081e10384c509b640fa103d033099e40b200ec86f00390786794808a809f012c02781fc8263151c16c407780ee133c26d8e7c80ef3a2c2628e828073081c01c8077058a136c267908080ef038401c8077040e035c85784c921b901de09890c6807301dc10380e10352011401c90c7013e133c03590e71dfa3a8400581e1052e1ddc2c241e181c206d482f4039840e00e42e282b100ee01140d582bd099e078477542bd808a078477a42b19d1a133c749403980ee170c02281e101ae05242e280390dca0bf203bc20701c20af415880771aa2139485d42b181ae437406b84d71b01081e0709107219e081c6b784cb214206fc2e28e96840f433c0d482b121de1314850804505963c0404f8cbb00da394c7e485670df606d410390650d2e0a5c80e42cb81c2441c15890ef098a428402281e08563038488380d722510abe2a48bf882df0b2c8004081802a020400f816e855b0b5c868908309c6354a0b7c2ad0eda0abc17d84c7056105160f8816f02890b5e16b84c909ae350a03fc3ef00fd0b660a4924c85af35c426590a285ab3b8c2628ef6829f3cec0a7886085a73f7c7f184cf1fb9099e1338e90859b133c77042cb9fde13247ef42c5a17643bc264908e803f0b0c00f8257828e006a00fc2c301ae007c1628020803f06a4161814d003e035c12b82cb059a450c06f85ba859b1d4c9a5919285973cec1654257845a495c2db801104ad0b2e5ae8752803f0b0c06b801f09720b160d8898c803f0b0c00f80171b2215b200fc2c3029a47043548ea5003e2182161c5a302f10af66b5910709ae431a153c47f2455093e2c983490551050e12782a68197035c0688143182903260658fe3201a032468942bb9dce3b7c2648ef884cf3a1c2648e7e847f26ec2d781510cae08fc24e83d9001e099a13dc151097903a613d80e885731bf437f82b9057643dc0d085af13650aee37e86a90d3e031c22b42b98dfe0a6438183bf0c12045422183da8563132c6b342afa1860bec0648d4c85571bfc0ee42a1867a0ccc54f429f85423a52127c24f20ae131c819424f893e132414f4127997a093a084c151024e04220b1c163032a16bc2d1854704050a9e153903e821303c4084818a854f40b426f903c8507241c29b427b8506136413d428385061334260907885070a0c84342a59d123a042648e9485430a8426384df1d150a8674184d31cf90a7e81884d320590a0e26390b284f703a426984df20e909de380802084eb164c00a42679cb600442fb426584ca01242c68c8c84cb16542bf8af884bf05442d4425d82a20084079878e84b7127c0e542598b5e173212bcd910cad09467f88fff098a3f82074c0e9210a41dc267909281d303a485884c921bd03a626284db217d000e0748002825704ac001424ba266000a122c311000506060c08002833f067c00142418482000a115d2af000508a65938002844f14a400142258852000a110c4250005087e12c80028437239400142158436000a109c22500050836959800282df05bc00142039f0e000a0efc1df000507ce4c1800283e30dfc00141ed8f72000a0f5c9e3000507a68d9800283cf0b7400141e59166000a0eed209000507461f48002839712ec00141c5a54e000a0dece7b000506e6352800283632dbc001419d9096000a0cbc22b000506560f48002831b1d7c001417985e2000a0b1cf670005056e94f800282b349c400141578eaa000a0a8c66d00050536341800282931a0400141478c66000a09dc6310005049e3168002823f18ac001411b9022000a085c6710005042640a8002820f167c00140f58d22000a078c68d0005036e345800281b31a2400140d78d0e000a068c6850005032e0658fe109c63442065c4e909be342a063c66f000503162af80028177000c33780ba8183159437981188177114405340798dfa256c89c876680ef133c26b8d5e808f10b40ff800300ee10b404784510cde223c023826f068209b415a8877112a030c0f991fa80ef) (q (ReplayFast.packedGroup 6 0x3bdc03e8065008201c477f85c90fa23c2a020c13b007b000c2d18ef68013000c77b8249001100de0208eec801333cc0018ef70b461414771803109f23bb402d850f1dfe00dc78486f30e32002401e808d1e1620cc91783b109623c342ea878b0f86031c4f940419e1a18240208114807b000c77b84f91dda016c2828ee30a1e04bc77f403799e600240018ef70a0a3b8c01884f91dda016c2878eff025e023478588351066241c91783b11e1a014c78386c90a6d002667980031dee143c0e68efe8007000c7718009006e00f477684cd09a23bfc67985c31e160a740798ed90f923c3201ec037001215ec0f28b9e806f00240018ee31e06139426784d919e63bb477f85c305c63c2c3e28f0c8013000c771857b00d603d2001c0030012121c2bd84dd04ce3acc6794003800633cc004803709fa3bb402f8f0900b600c4114803d090e15ec03185671bc201a4765877902463c1c02e895b1e7e129c17a835b1d7501a6187807880c7017c784805b045214c400484870af601e40318eb710aa233c469922f120a138419b83c90df6048c6f08ebb06123b2a031c05b045214c4004827d1d761bec147811902463b2a02fc05b045214c400485650de6030478c812311ba3b2c483828f10aa3ada01bc1c50451000e1148003001308a42bd8195090e00dc0048d8f0aba045c08e81050ca614b46798ecb1bc208ac14684ff00d203dc75b8eed061204b475d4009806e3c0c3ba877b0ede3c1c7658f0905ca0024984810f1bc100de02f857b032a00f42988f03090e363c2ae8037179e1dec29688d30ede3b2c42289051e120cdc03b80631bc2028c05e406380d2018a03bc0b51dda159c6fa8de080bf3c0c3ba8f070ede3c243bd8ecb05ca021c2a8857b032a00f42988725090e017c968918f02663c2c75b885511b2209c4ca8e6513ba031c2dd405f8af607cc78187751e0e1dbc784877b1d960b9404385310e4a1d1c6bb827b1e1a1bb47a092ef1d76378402f80771dda051424140778ace0462035c50304190196679806509d2138c77f8ee300d604c423e825680cb041c27b8065036d01b6063865680d713dc2e284e31dc5019603280f519e63bdc272811f00d617cc75d406b9dee13942788ee31dee1b0c0908e6f0a6208a2032ccf300ca13a42718eff0b8a3b8a032c10709ee0194095801a80cb3bfc0e68cf280af1da478340418bbe175c77f403d82a2047c115403b8076067c006403b801a0a5414d82a7022a00f4079801b0076082c491842d019e209201ec2a7001a001c14e8101022a13b40068289052a0a7414d81a100823b9c76f8ec31d5a3ae426284a3007a1b44777805710f6474c6d78de71e8a3bec6c682c10aae4d2a02bc1750fc20bd46ef4041822a13b41e5804104a201941f28ff11fc23e5c36883d1007a049a01cc2c3007e062c06391450072042c02b84bd0019015e4f3829d01e6009414d823d0556164c1f283c703de0afc0304039807e062c038802101e6009415c80c504e900d62aa82f303f9005e0e8800d001f17142db80c703fa4b840b9400d801a003c1948035028e052406b806d00d609b44c98057055a4b3c04f8cbb002e09cc01c918c80d7003c035800d0412164a036c06b001a00d406b8147149601fa035c00d006a05244b591990b76152c2d14035806a1c32029c72504f501060b4816b176a0cf409b4035806a003c04b82c4806b00d427682a500e206a40d582bb00d6073a01ac071001e0ca411386c703aa01b403481bb006a1c34276810b057605a4086813702ee2a94150833903ae2a7201ac2270326082c03d8922801f0034007807700e200fc08a82970286022414684eb00e2089c363806d03aa0a5c0a18091008200d409c82b709923ec2020cee709923b7a01ac87b23a601c414b814303aa024401a81a300820b1c0388227021606d405c404180e2010483b8f59007a3d1478d90c90582040c90185c1040500d643d8907110201c411386c700d206ec0368053014600d483b8fb10d8600dc11b867b02ca05ea01ac0a310fa4ae443d91d309920b1c7d58f4f046e1b1401a8655245a05b416080ed05ea093a048c071044e1b1c03481bb00da014c2c390bf21263be47e282350da200f4117887b1102241c8e98f4505821244298801b269605940d380a30cf5022601f811500ee01c40078363053e022485f9093094a128c04885871b3a21b449682811f8a08bc45b8ef90712025c12a4091851a01c2044c03f038501de0078019001a051c0c980d7055a0a5c04880ad038206d403b81d506c63c0a00cc019001d01de74284c91d3100e610081ff0a9616ea00cc00d01ae0ab414b809105020a340a48147003211240588a4b228a066c1a4814b13e60d5c10081ff0b8e04f200cc0d7188e09142d1401381ae264a007c00d0552035c80f800d0552035c044400d845a0034009806b0132003c0da8183052e0b4c158816e801f08b400980e9028e083400780190ca2064c12685a10171004e0748147002608b2006c0e9041a053401c80730ef2003403b855d0a5a239c01c851f01d2051c1068125152a1944116800f00d60064103809880ef01cc0748147045a4a1c2a8806b049a16ec03b4039841a03a40a68147045a00e4006817f250e037c03585bb00ee0b160c984af041505fe1068039001a007c0bf8329045a157429688e700da) (ReplayFast.packedGroup 6 0x8fc12e803c8053031c21785af0156046c01480690d560fdc401400988aa002408a80ab031a11540048115044a017c025809280bf10d400a859b00360ce4022803a8097005421a859b0036017c02283330432012c525804680bf00542cd803b0035015e21680e71292011a01dc2191561002621a80150b36006c1eb861b0f6605ac004833301f6011402b88af1156229c48788c712aa1174183803b08221e5402f806080af10d40048333008a1ecc00a859b003605ac07d861b07ae0124118839f07e608ec1a6826108ee230c463819110560c1c02b87da80c310d400483330f6600542cd801b02d603ec1eb8049115222ac47988c71722024c29e88db14962b7a022c0150b36006c1eb858f0091002600a859b003605ac3d9843507ae012400480fb0b1e002400a859b003605ac3d9861b086a0f5c022845d1186231c45388ff105608c41cf8185060e1f6c1a681750e2a0eaa022c0c7001200542cd801b0f66186c21a83d707e6104420a8231012622a445688af114e23cc4a2890f10ba25540fc83070fb616cc29e879502ae15ec022805f8e621fdc5258ae4808b1c540b5861b0f66061400a80490f0214fc02288cf11aa24ec4a7879f0d3616b42b98760808b37e43f681d2801311643d980150b36006c30d843507ae012400486450c8e192c32685270af2242448888ff229a22c44aa886508de08c418387db0b660d3438a823906a9002600a859b0036017c19c809302d61ecc30d83d7009200243b887730fb625544ab88ff11e6011202fc0150b36006c0b587b30c3610d41eb80490e6e1ccc3bb87db12aa229c47f8231073e061411d834d0df617c40ba4009802a166c00d8339012605ac3d9861b07ae0124004839f115222bc45388f3121e25543ed877b008b14f42a0803b8c764b72004c0150b36006c10c816b0f66186c21a83d7008a08c445488af114e243c4aa818503f216cc01d800900c6199c4b285e503ee02943248822808b08dc00a859b003605ac3d9861b07ae01241ff834d069601140c2890911fe453448c895510ca0c1c3ed85b300af1c541aa404586960d341ff8237002a166c00d87b30c360f5c02486fb02ea21ec4a6803b008a1c54370891b12de2574432879f060d01161de877c8077005402483230afe002200bc01501ba2a8a006c06b001900560638057002e1154022914500be089c03a803b0029017e0638035008a036a01ac0c70069005602f8b9f0176005202fc0c700e2032422882e88077031c981800d014e114c113803a802b164c1a4801480af07a4022c0c7008a114c055813b001e010c053800c80a3031c09d80ab008607c400685c307424dd2022c017228a024c0a381eb008a015c5428ab1153e0f5c39d81a500a202dc90a8aa080af01140a3801708aa07ac8a28093067207d410c8a9515362a24030807d0eba017c0f78056808b051c00b845100fe08640228a9480ff114455580458156022402e4017818e01fc043844d011a2be404880ff06c6029c28f8a8f01c2005c05590de802f024403f8087011a03fc54780e10c02035c0cc8045093e005a048c181011b031c02e807f010e02342268af903d2020e0638363014e13ac1748082811b017403f8087089a2be4044c0c702760d8c05382e9058e147c006936f2165021e06381dd0f7e0884220824b033a041c25c80a70262003203fc03f00fd02165258ad880ff01fc02e8ae70f66062c54783cf02d62be4063815b03b2257c0fc407f8302062c54780e1015601fc24f846d008901fe063818b151e03841b181ef002e114c0539057004b107c1f74017818e036c54780e1004a11440538017007101160638aa506c60094228818700fe029c0b090bf070e0502012c36315f22b2c07c80450eba392c0128e4680ff031c2288187014e42fc4bb8ef880eb08fc03a407d88aa164c1a4807b00fa01fc0a380ff022a07c4094407f80fa01ec544807f03922a2a03fc243119225142318a9480fb115403e8a9b150e2a2421b807b0b2648445458a89152a09343ae8acd043e018203ec07b08aa164c1a480c701fe04540a3844d014e04a203dc0c702b501e6213804680ef0b9c057406f8156097a035c0ab04c900a608d802880d302ac0d6406782360c5a032c0ab04b1018e33385aa80a30cac028405f886e08ca02bc3fb0605014e27c8276808b0114552404b953e088c58f404581c605f200bc03502a2034400b404180960f1201ec5a302cd00de2d780ab035202140708363047e09746b140278eae14944be40098df6019c013400380063bdc0048107007a3c0c01b82771dd900de0018ef70012041c01b8cf309aa132c77f81311dc500de24f803d1e06000c77b8009020e010401f814701e600da020c03d1e06000c77b8009020e14c414d829505123b2c75b8ebb00823bfc2638ee318e601146c78cbb017e3782020c03d1e0600240018ef7020e0524054403d80063bdc0048107007a3bfc0a480411dda132401a8ee2808300f477f814700063bdc004810700ca0d7c037879926063c24008856d055e015a01ec0031dee002408384df09a613a47718eed19e6211c08484f48013014c679805f1d6e00f40018ef709f63bb42838ee300823bfc0048f030fae3b6414282971d763b2c03386f080bf0024781805319e6010477f82910fae3b62029c04100fa06dc0048f030006))) (q (ReplayFast.packedGroup 6 0x58c03a4031928a01ec018403b844e0814010803f0171000e08d81ed000500de08d80690e4e019a019c13b0389005e39d80170f821e743ab803305a224fc31f863b11f6096c2b74001806e0002019c365000100c61d98000805f0274000402d818e029a015c3f10001009e4d78000804b0fac0004021842e000200fc21d00010076111800080330cf400040178b1a000200ac3350001004e07e800080231cf440440038342054c001400b818e46b4473914301de0d22004c0011a22044c6d54001807e000457c81e715fe00240c5801111f6002c02e80150036186c333800100920e4c97a841f261e12fc55c8ad901a609ac2de848f0f561d5c1554011802a01240008aff0cba1ce4478896711b614f4088400b80022a940fa80150316006c57c800900ba199c02481e715fe19743ef852511f6229c45e8a4b15b2459c2bb8ae70f56177401382aa80130054024800103ce2bfc32e873915f200248a180b711b623d44b7891f010900260008225154a16bc05580150316006c02481e715fe197439c8af91572044420e81e312da25bc45288f511b60acc05b8487242a06e42e68ad907da1e5409f83710d82028457389db087100060638009002a166c00d8455000204ec055800b002208640098af315621134053846d001e0062009c011000204ec00a80490e7221948a7859c80230ce40498333000204ec004801100421bfc37e827105562b22008c3390126000409d8363002a01cc2cd801b07ae004406b801d2095004603985a321e1002e00080130361000606380f1002a166c00d83d70022017400582190002186c00484550236005c00a926306920bd43a99059220209fc14b828b06c63f1c6b28f7700b2098c017881a802f0ca400483931562011421b8017153d002e00a859b0036004402e861b0092002c16083390e7a405c807811b0ea5002e00f8001002a166c00d801100ba186c005812907ae3f5404984551496450c0a7807707dd007e06380150b36006c008805d0c36002c000900d202e024c375900f0eea3ffc3fc90150f8a14f48098dab1e2e195c2e08f3a8017024c00080150b36006c008805d0c360124005801f2212440439c811b00ad007e00a859b0036004402e861b07ae1ddc82c801d843211545259143117e0fbc02381df0541002e199801501260004005859b0036004402e861b07ae00741b18771003e009401587f9043200b42d887c3075e4bd4235402d818e005408d8c148057031c06c821b222d009600d83d7003e00942c59117028a1b6c3928134804b115401291150f8a444c3f58a4b01c9009639293390236200415a874d10b2037424a83ef06ee084a00fd06120b61fe408d885902e1007600a859b0036004402e861b0002442400f83d720ae0ccc0498009003a0b9c13c82911b963f146b1802b00b2078200ec0c7002a007c00d8f7500aa424c06d85071ac60a8c0d981bf1df2478474a4001801600542cd801b0022017430d8711004200940168299052605e494e80010076405c7be909d06720152000c00b02f24a740298025005a0a1c14e829305321b4c00a859b0036004402e87110042186c00e85cb0b621c8c10c87290e4a000419c8d1120263f847cb901100621b342cc88cf0a6d0006398809307520b240198fe100aa0002019c333001200542cd801b07ae039c1508ac9006615f4563401da18a3d647f88d471f621b3c017833900b20074916403b801200542cd801b07ae1e543f587dd01ca255c1ee914d03b500b6012800b002a166c00d801100ba186c1eb906102f2008400a8053253a144c81e90310196349467180310b82016c045905d106a1b341414025802a166c00d801100ba002c010861b00120f5c024802520b21ce439e8737012605e4029929d0a2640f4818803d1a4a00c4254802c804b031c06d80150b36006c008805d0c36002c0108053253a144c012803a807b2bb40cb8b14807743046b2909500b600c41498f770da200b60168536804b002c94e801500921cf40498025085e1d241b08299026a0a4c92d4025802a012439e80930e72166c00d82190079002e00a859b0036004402e861b0dd21aac34f86a900161bfc38086fd0e0605e4012803b053a005439182990526020413482bc807700542cd801b0c3600241eb8049207a417c7d090590f5a08dc39b87330c25009606380f1002a046c4c6400b818e005401d898d0d521a7c2cd801b0022017430d80250f7e115c226870900160d3c0fd400b802a166c00d80490432002c39c9263007b0e4c558400ba202002c3e2910c804b00542cd801b0c3600241eb845500922bcc39c821920b20094551403b8d521a7c00a859b0036004402e861b07ae115418c811b04822712008c0c70b3600542d7801100761ef4301403b896a1c0411f803c8023063400880c7001200542cd801b07ae2bcc20b81db12e620bc7b08ac912de23d4024865d0e7216bc57682b3090e2764228806503720dd4026837d0422086435d930f1545004600a818d0b36012c114806f0b5e006c1eb80490f3a1f044ec8189089a083c3ab88990e56222c0e5852f0ece0044059803b00be018c8f4879900c1018e00a804900a603ac1234061838e07343e58d2680bf412482c8db509de14e4818403b818e0054114859b003601241d683a3063a0134194841112c600ea025c5af002a) (q (ReplayFast.packedGroup 4 0x14028818d000b089c00180010009000e000803f003e000c1138b2480070004113801b228a000400f82270036055459581e71662105c00c8b1d0e76005c5918435079a117401888c8800300fc0d48001044a0e4c32f8115261e12fc30d80070006042c967807b250a008c3a9800b01de164c8078dab003a00441678c93004e0094601400788a604ec007802d08da0032001c4bf261e0e4c0ac800308da00e401a804f0011000e0de84bf261e4bd432f8393044a292c03d826b0086063c0098215000e00240ae800304250026942800880270104004c00b005e0022001c7a90b621732000c0030026046c01980008007004c00185af00da00a401b4003803a004c21881a90005000600f801d0026292c5d383d506c6000421881a903da07c41f7815303423b4a009c01300f6007c009801d179203841b18a4b228a2e9c9bb8b8e8027007c00e8bc917821974009836301aa292c5d34013803e007409d8013004222fc2168329002a2e74023808f056a11441a8807902be193c129848d019a1112010c01f003a004c5e1801f17922f0432e809b00562e74023845106a2485405b80c3060a1c4404a834104de461a00fc2270042006c00f81810079007e113803f0042007c2578b350076006c0f581af004a2d04228870d00f60224041403d8156) (ReplayFast.packedGroup 0 0x2270006000400d40038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37138 : (runProg 6 (evenMask 217) (s37138,get4 s37138 0) p37138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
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
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h56 h60 h64 h72 h78 h80 h84 h103 h106 h120 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37138 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3246 127),Z7661,(R u1 Z3 1)⟩,⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4234,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1483 29),Z5454,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2235,(R Z7106 u64 64),Z2235,Z2235⟩⟩,⟨⟨Z150,Z3505,Z7739,Z150⟩,⟨(R u84 Z1021 84),Z4702,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5700,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2466,Z7250,Z2466,Z2466⟩⟩,⟨⟨(R u16 Z355 16),Z3688,Z7818,(R u16 Z355 16)⟩,⟨Z1171,(R (R Z4860 u72 72) u103 103),Z1171,Z1171⟩,⟨Z1854,Z6806,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z7386,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z542,(R Z3984 u72 72),Z542,Z542⟩,⟨Z1354,(R Z5034 u103 103),Z1354,Z1354⟩,⟨Z2034,(R Z6883 u64 64),Z2034,Z2034⟩,⟨(R (R u56 Z2864 56) u64 64),Z7553,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3320,Z7678,(R u65 Z29 65)⟩,⟨(R u16 Z787 16),Z4350,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1528 93),Z5510,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2262 60),Z7123,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z194,Z3563,Z7757,Z194⟩,⟨(R u84 Z1037 84),(R Z4771 u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1770,(R Z5762 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2507 113),Z7307,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3756,Z7834,(R u16 Z371 16)⟩,⟨Z1197,Z4924,Z1197,Z1197⟩,⟨Z1870,Z6830,Z1870,Z1870⟩,⟨(R u49 Z2682 49),(R Z7500 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z561,(R (R Z4019 u72 72) u103 103),Z561,Z561⟩,⟨Z1385,Z5229,Z1385,Z1385⟩,⟨(R (R Z2078 u72 72) u103 103),Z6957,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u106 Z2978 106),Z7581,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3372,Z7700,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4451,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),Z5575,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2301 45),Z7148,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3613,Z7777,(R Z273 u14 14)⟩,⟨Z1095,(R Z4807 u72 72),Z1095,Z1095⟩,⟨(R Z1817 u103 103),Z6683,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2524 49),Z7335,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z3827,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨(R u84 Z1228 84),Z4968,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1948,Z6846,Z1948,Z1948⟩,⟨Z2759,Z7516,Z2759,Z2759⟩⟩,⟨⟨(R u16 Z577 16),Z4077,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1411,Z5259,Z1411,Z1411⟩,⟨(R u106 Z2172 106),Z7003,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3044 127),Z7610,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3463,(R Z7717 u64 64),(R u1 Z101 1)⟩,⟨Z954,Z4547,Z954,Z954⟩,⟨Z1641,Z5638,Z1641,Z1641⟩,⟨(R u45 Z2383 45),Z7176,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z316,Z3647,Z7798,Z316⟩,⟨Z1131,(R Z4832 u72 72),Z1131,Z1131⟩,⟨Z1833,(R Z6747 u64 64),Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z7356,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,⟨Z1315,Z5000,Z1315,Z1315⟩,⟨(R Z1975 u110 110),(R Z6862 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2813 u63 63),Z7536,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z605,Z4115,Z605,Z605⟩,⟨(R u84 Z1444 84),Z5298,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2210,(R Z7067 u64 64),Z2210,Z2210⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7645,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 (R Z3259 u125 125) 127),Z7665,(R u1 Z7 1)⟩,⟨Z750,Z4247,Z750,Z750⟩,⟨(R u93 Z1489 93),Z5459,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2239,Z7111,Z2239,Z2239⟩⟩,⟨⟨Z163,Z3530,Z7743,Z163⟩,⟨(R u84 Z1025 84),(R Z4737 u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1733 u42 42),Z5712,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2482 u110 110),Z7258,(R Z2482 u110 110),(R Z2482 u110 110)⟩⟩,⟨⟨Z359,Z3718,(R Z7822 u64 64),Z359⟩,⟨Z1180,(R (R Z4868 u72 72) u103 103),Z1180,Z1180⟩,⟨Z1858,(R Z6817 u64 64),Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R Z7394 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z546,(R Z3998 u72 72),Z546,Z546⟩,⟨Z1360,Z5208,Z1360,Z1360⟩,⟨(R u56 Z2038 56),Z6894,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u49 Z2895 49),Z7558,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z35,Z3331,(R Z7686 u64 64),Z35⟩,⟨(R u16 Z797 16),Z4379,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5521,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u106 Z2272 106),Z7130,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨(R u65 Z221 65),Z3574,(R Z7762 u64 64),(R u65 Z221 65)⟩,⟨(R u84 Z1041 84),(R Z4775 u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1783,Z5802,Z1783,Z1783⟩,⟨(R u113 Z2511 113),Z7311,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z406,Z3762,(R Z7842 u64 64),Z406⟩,⟨Z1201,Z4928,Z1201,Z1201⟩,⟨(R u45 Z1886 45),Z6834,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2714 113),Z7504,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z565,(R Z4032 u72 72),Z565,Z565⟩,⟨Z1393,Z5237,Z1393,Z1393⟩,⟨(R (R Z2082 u72 72) u120 120),Z6974,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2994 u124 124),Z7589,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3378,Z7705,(R u65 Z67 65)⟩,⟨(R Z904 u20 20),Z4495,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1590 93),Z5596,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2307 45),Z7153,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u78 Z290 78),Z3617,(R Z7781 u64 64),(R u78 Z290 78)⟩,⟨Z1106,(R Z4814 u72 72),Z1106,Z1106⟩,⟨Z1821,Z6720,Z1821,Z1821⟩,⟨(R u49 Z2528 49),Z7341,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3831,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4977,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1953,Z6850,Z1953,Z1953⟩,⟨Z2778,(R Z7521 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z581,Z4081,Z581,Z581⟩,⟨(R u60 Z1417 60),Z5266,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2182 106),(R Z7015 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z3056 60),Z7621,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3471,Z7724,(R u65 Z115 65)⟩,⟨(R Z960 u20 20),Z4582,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1650,Z5654,Z1650,Z1650⟩,⟨(R u45 Z2395 45),Z7204,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z323,Z3653,(R Z7802 u64 64),Z323⟩,⟨Z1142,(R Z4839 u72 72),Z1142,Z1142⟩,⟨Z1837,(R Z6763 u64 64),Z1837,Z1837⟩,⟨Z2575,Z7364,Z2575,Z2575⟩⟩,⟨⟨Z519,Z3874,Z519,Z519⟩,⟨Z1323,Z5006,Z1323,Z1323⟩,⟨Z1987,Z6866,Z1987,Z1987⟩,⟨(R u56 Z2841 56),Z7540,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z612 u80 80),Z4202,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1451,Z5420,Z1451,Z1451⟩,⟨Z2214,Z7085,Z2214,Z2214⟩,⟨(R Z3182 u64 64),Z7649,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3293 127),Z7669,(R u65 Z20 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z4327,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1500,Z5475,Z1500,Z1500⟩,⟨Z2247,Z7115,Z2247,Z2247⟩⟩,⟨⟨(R Z167 u20 20),Z3536,(R Z7747 u64 64),(R Z167 u20 20)⟩,⟨(R u84 Z1029 84),(R Z4741 u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1737 u42 42),Z5720,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2487 u80 80) u110 110),Z7266,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩⟩,⟨⟨Z363,Z3724,(R Z7826 u64 64),Z363⟩,⟨Z1186,(R (R Z4877 u72 72) u103 103),Z1186,Z1186⟩,⟨Z1862,Z6822,Z1862,Z1862⟩,⟨Z2628,Z7490,Z2628,Z2628⟩⟩,⟨⟨Z551,(R Z4007 u72 72),Z551,Z551⟩,⟨Z1370,Z5212,Z1370,Z1370⟩,⟨(R u56 Z2044 56),Z6946,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2934 113),Z7568,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3341,Z7690,(R u1 Z39 1)⟩,⟨(R u16 Z802 16),Z4426,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5533,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u106 Z2279 106),Z7137,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨(R u65 Z233 65),Z3579,Z7769,(R u65 Z233 65)⟩,⟨(R u29 Z1051 29),(R Z4782 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1789,(R Z5826 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2515 113),Z7316,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3774,(R Z7847 u64 64),(R u65 Z434 65)⟩,⟨Z1209,Z4935,Z1209,Z1209⟩,⟨Z1924,(R Z6838 u64 64),Z1924,Z1924⟩,⟨Z2734,Z7508,Z2734,Z2734⟩⟩,⟨⟨Z569,Z4055,Z569,Z569⟩,⟨Z1401,Z5242,Z1401,Z1401⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6982,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u60 Z3007 60),Z7598,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3395,Z7709,(R u65 Z71 65)⟩,⟨Z908,Z4518,Z908,Z908⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5602,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2318 109),(R Z7157 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3633,(R Z7786 u64 64),(R Z296 u72 72)⟩,⟨Z1112,(R Z4820 u72 72),Z1112,Z1112⟩,⟨Z1825,Z6728,Z1825,Z1825⟩,⟨(R u49 Z2532 49),Z7346,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3854,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u93 Z1286 93),Z4982,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1960,Z6854,Z1960,Z1960⟩,⟨(R Z2783 u120 120),Z7525,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z585,Z4087,Z585,Z585⟩,⟨Z1425,Z5272,Z1425,Z1425⟩,⟨(R (R u106 Z2187 106) u110 110),Z7029,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u60 Z3066 60),Z7634,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,(R Z7731 u64 64),(R u65 Z125 65)⟩,⟨(R u84 Z969 84),Z4614,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1656 u80 80),Z5661,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2412 109),Z7209,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z343,Z3671,(R Z7807 u64 64),Z343⟩,⟨Z1146,(R Z4844 u72 72),Z1146,Z1146⟩,⟨Z1846,Z6775,Z1846,Z1846⟩,⟨(R u49 Z2579 49),Z7371,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z531,Z3878,Z531,Z531⟩,⟨Z1333,Z5016,Z1333,Z1333⟩,⟨Z1999,(R Z6873 u64 64),Z1999,Z1999⟩,⟨(R u56 Z2847 56),Z7544,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z616 u80 80),Z4211,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1468 29),Z5433,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2220,Z7089,Z2220,Z2220⟩,⟨(R (R Z3205 u110 110) u125 125),Z7653,(R (R Z3205 u110 110) u125 125),(R (R Z3205 u110 110) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3316 u120 120) u124 124),Z7673,(R u65 Z25 65)⟩,⟨(R u16 Z783 16),Z4335,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1505 29),Z5494,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2251,Z7119,Z2251,Z2251⟩⟩,⟨⟨Z182,Z3545,Z7751,Z182⟩,⟨(R u84 Z1033 84),(R Z4746 u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u106 Z1755 106),(R Z5730 u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2497 49),(R Z7282 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3733,Z7830,(R u16 Z367 16)⟩,⟨Z1192,(R Z4892 u72 72),Z1192,Z1192⟩,⟨Z1866,Z6826,Z1866,Z1866⟩,⟨(R u84 Z2664 84),Z7494,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z557,(R Z4012 u72 72),Z557,Z557⟩,⟨Z1381,Z5220,Z1381,Z1381⟩,⟨(R u56 Z2049 56),Z6951,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u60 Z2950 60),Z7573,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3355,(R Z7696 u64 64),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4434,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),Z5540,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2293 u124 124),(R Z7144 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z263,Z3589,Z7773,Z263⟩,⟨(R u93 Z1077 93),(R Z4802 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1812 u103 103),Z6475,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2519 113),Z7325,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3817,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 Z1216 56),Z4957,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1943,Z6842,Z1943,Z1943⟩,⟨(R u56 Z2748 56),Z7512,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z573,Z4065,Z573,Z573⟩,⟨Z1407,Z5252,Z1407,Z1407⟩,⟨(R u106 Z2165 106),Z6992,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 Z3037 127),Z7606,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3422,Z7713,(R u1 Z91 1)⟩,⟨(R u84 Z923 84),Z4534,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u16 Z1620 16),Z5620,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u45 Z2331 45),(R Z7166 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z309,Z3641,(R Z7793 u64 64),Z309⟩,⟨Z1119,(R Z4827 u72 72),Z1119,Z1119⟩,⟨Z1829,Z6738,Z1829,Z1829⟩,⟨(R u113 Z2552 113),(R Z7352 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u106 Z501 106),Z3860,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u93 Z1299 93),Z4989,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1969,Z6858,Z1969,Z1969⟩,⟨(R u56 Z2791 56),Z7532,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z595,Z4103,Z595,Z595⟩,⟨(R Z1434 u20 20),Z5283,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2198,Z7054,Z2198,Z2198⟩,⟨(R (R u60 Z3075 60) u64 64),Z7640,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3498,Z7735,(R u65 Z129 65)⟩,⟨(R u84 Z1017 84),(R Z4643 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5681 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,Z7243,Z2435,Z2435⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3679,(R Z7811 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨Z1155,(R (R Z4851 u72 72) u103 103),Z1155,Z1155⟩,⟨Z1850,Z6798,Z1850,Z1850⟩,⟨(R u49 Z2590 49),Z7377,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z536,(R Z3975 u72 72),Z536,Z536⟩,⟨Z1347,Z5024,Z1347,Z1347⟩,⟨Z2003,(R Z6877 u64 64),Z2003,Z2003⟩,⟨(R u56 Z2856 56),Z7548,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u78 Z714 78),Z4216,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1472 29),Z5441,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2225,(R Z7094 u64 64),Z2225,Z2225⟩,⟨(R u127 Z3242 127),Z7657,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3254 127),Z7662,(R u1 Z4 1)⟩,⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4235,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u93 Z1484 93),Z5455,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2236,Z7108,Z2236,Z2236⟩⟩,⟨⟨Z154,Z3506,(R Z7740 u64 64),Z154⟩,⟨(R u84 Z1022 84),Z4703,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5708,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2467,Z7251,Z2467,Z2467⟩⟩,⟨⟨Z356,Z3689,Z7819,Z356⟩,⟨Z1172,(R Z4862 u72 72),Z1172,Z1172⟩,⟨Z1855,Z6808,Z1855,Z1855⟩,⟨(R u113 Z2605 113),(R Z7387 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z543,(R Z3990 u72 72),Z543,Z543⟩,⟨Z1355,Z5042,Z1355,Z1355⟩,⟨Z2035,Z6887,Z2035,Z2035⟩,⟨(R (R u56 Z2865 56) u64 64),Z7554,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3321,Z7679,(R u65 Z30 65)⟩,⟨(R u16 Z794 16),Z4351,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5515,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R Z2264 u42 42),(R Z7127 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨(R u1 Z195 1),Z3564,(R Z7758 u64 64),(R u1 Z195 1)⟩,⟨(R u84 Z1038 84),(R Z4772 u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1773,(R Z5763 u103 103),Z1773,Z1773⟩,⟨(R u113 Z2508 113),Z7308,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z372,Z3758,Z7835,Z372⟩,⟨Z1198,Z4925,Z1198,Z1198⟩,⟨Z1871,Z6831,Z1871,Z1871⟩,⟨Z2705,Z7501,Z2705,Z2705⟩⟩,⟨⟨Z562,(R Z4027 u72 72),Z562,Z562⟩,⟨Z1389,Z5230,Z1389,Z1389⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6958 u64 64),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u106 Z2989 106),Z7583,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3373,Z7702,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4463,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z5587,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2302 45),Z7149,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u78 Z281 78),Z3614,Z7778,(R u78 Z281 78)⟩,⟨Z1096,(R Z4808 u72 72),Z1096,Z1096⟩,⟨Z1818,(R Z6687 u64 64),Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z7336,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),Z3828,(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,⟨Z1229,Z4969,Z1229,Z1229⟩,⟨Z1949,(R Z6847 u64 64),Z1949,Z1949⟩,⟨Z2768,Z7517,Z2768,Z2768⟩⟩,⟨⟨(R u16 Z578 16),Z4078,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1413,(R Z5260 u103 103),Z1413,Z1413⟩,⟨(R u106 Z2176 106),Z7004,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3049 u124 124),(R Z7611 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3464,Z7720,(R u1 Z102 1)⟩,⟨(R Z957 u20 20),Z4555,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1643,Z5641,Z1643,Z1643⟩,⟨(R u45 Z2384 45),Z7181,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z320,Z3649,Z7799,Z320⟩,⟨Z1135,(R Z4833 u72 72),Z1135,Z1135⟩,⟨Z1834,Z6748,Z1834,Z1834⟩,⟨(R u113 Z2557 113),(R Z7361 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z513,Z3866,Z513,Z513⟩,⟨Z1316,Z5002,Z1316,Z1316⟩,⟨(R Z1976 u110 110),Z6863,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u127 Z2828 127),Z7537,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z606,Z4194,Z606,Z606⟩,⟨Z1445,Z5301,Z1445,Z1445⟩,⟨Z2211,Z7082,Z2211,Z2211⟩,⟨Z3158,Z7646,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R Z3260 u125 125) 127),(R Z7666 u64 64),(R u1 Z12 1)⟩,⟨Z767,Z4318,Z767,Z767⟩,⟨(R u93 Z1490 93),Z5462,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2240,Z7112,Z2240,Z2240⟩⟩,⟨⟨(R Z164 u20 20),Z3531,Z7744,(R Z164 u20 20)⟩,⟨(R u84 Z1026 84),(R Z4738 u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1734 u42 42),Z5715,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2483 u80 80) u110 110),Z7259,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z360,Z3719,Z7823,Z360⟩,⟨Z1181,(R Z4870 u72 72),Z1181,Z1181⟩,⟨Z1859,Z6819,Z1859,Z1859⟩,⟨(R u113 Z2615 113),(R Z7396 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z547,(R Z3999 u72 72),Z547,Z547⟩,⟨Z1365,Z5209,Z1365,Z1365⟩,⟨Z2039,Z6920,Z2039,Z2039⟩,⟨(R u113 Z2921 113),Z7559,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3333,(R Z7687 u64 64),(R u1 Z36 1)⟩,⟨(R u16 (R Z798 u14 14) 16),(R Z4391 u103 103),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R u93 Z1533 93),Z5522,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2273,Z7131,Z2273,Z2273⟩⟩,⟨⟨(R u65 Z226 65),Z3575,(R Z7765 u64 64),(R u65 Z226 65)⟩,⟨Z1042,(R (R Z4776 u72 72) u103 103),Z1042,Z1042⟩,⟨Z1786,Z5805,Z1786,Z1786⟩,⟨(R u113 Z2512 113),Z7312,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3763,Z7844,(R u1 Z408 1)⟩,⟨Z1203,(R Z4929 u103 103),Z1203,Z1203⟩,⟨(R u109 Z1905 109),Z6835,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z7505,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4042 u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1394,Z5238,Z1394,Z1394⟩,⟨Z2083,Z6975,Z2083,Z2083⟩,⟨Z2999,Z7590,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3382,Z7706,(R u65 Z68 65)⟩,⟨(R Z905 u20 20),Z4514,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1591 93),Z5598,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2309 45),Z7154,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u78 Z291 78),Z3619,Z7782,(R u78 Z291 78)⟩,⟨Z1107,(R Z4815 u72 72),Z1107,Z1107⟩,⟨Z1822,Z6723,Z1822,Z1822⟩,⟨(R u49 Z2529 49),(R Z7342 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u106 Z489 106),Z3842,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u29 Z1255 29),Z4979,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1954,Z6851,Z1954,Z1954⟩,⟨Z2779,Z7522,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z582 16),Z4082,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1419,Z5268,Z1419,Z1419⟩,⟨(R (R u106 Z2183 106) u110 110),Z7016,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u60 Z3060 60),Z7625,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3472,Z7725,(R u65 Z116 65)⟩,⟨Z962,Z4583,Z962,Z962⟩,⟨(R Z1653 u80 80),(R Z5655 u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2397 45),Z7206,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z325,Z3654,Z7803,Z325⟩,⟨Z1143,(R Z4840 u72 72),Z1143,Z1143⟩,⟨Z1838,Z6768,Z1838,Z1838⟩,⟨(R u49 Z2576 49),Z7368,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z522,Z3875,Z522,Z522⟩,⟨Z1327,Z5007,Z1327,Z1327⟩,⟨Z1995,Z6867,Z1995,Z1995⟩,⟨(R u56 Z2843 56),Z7541,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z613 u80 80),Z4203,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u84 Z1453 84),Z5426,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2217,Z7086,Z2217,Z2217⟩,⟨Z3195,Z7650,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3294 127),Z7670,(R u65 Z21 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z4330,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1501 29),Z5476,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2248 60),Z7116,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u84 Z175 84),Z3540,Z7748,(R u84 Z175 84)⟩,⟨(R u84 Z1030 84),(R Z4742 u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u106 Z1749 106),Z5723,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2490 49),Z7270,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3725,Z7827,(R u16 Z364 16)⟩,⟨Z1187,(R (R Z4878 u72 72) u103 103),Z1187,Z1187⟩,⟨Z1863,Z6823,Z1863,Z1863⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7491,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z554,(R Z4008 u72 72),Z554,Z554⟩,⟨Z1374,Z5213,Z1374,Z1374⟩,⟨Z2045,Z6947,Z2045,Z2045⟩,⟨(R u113 Z2939 113),Z7569,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3351,Z7691,(R u1 Z40 1)⟩,⟨(R u16 (R Z803 u14 14) 16),Z4427,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1553,(R Z5534 u103 103),Z1553,Z1553⟩,⟨(R u106 Z2281 106),Z7138,(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨(R u65 Z239 65),Z3581,Z7770,(R u65 Z239 65)⟩,⟨(R u29 Z1057 29),(R Z4799 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1791,(R Z5830 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2516 113),Z7317,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3801,(R Z7848 u64 64),(R u65 Z440 65)⟩,⟨(R u56 Z1210 56),Z4953,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1936,Z6839,Z1936,Z1936⟩,⟨(R u56 Z2737 56),Z7509,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u16 Z570 16),Z4056,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1402,Z5245,Z1402,Z1402⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6984,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u60 Z3009 60),Z7602,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z88,Z3399,Z7710,Z88⟩,⟨(R u84 Z920 84),Z4519,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5603,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2319 109),Z7161,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z300,Z3635,Z7788,Z300⟩,⟨Z1114,(R Z4821 u72 72),Z1114,Z1114⟩,⟨Z1826,(R Z6730 u64 64),Z1826,Z1826⟩,⟨(R u113 Z2549 113),Z7347,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z497 78),Z3855,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u93 Z1287 93),(R Z4983 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1962,(R Z6855 u64 64),Z1962,Z1962⟩,⟨(R Z2784 u120 120),Z7526,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z589,(R Z4091 u103 103),Z589,Z589⟩,⟨(R u60 Z1426 60),Z5275,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z7030 u64 64),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u60 Z3067 60),Z7635,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3493,(R Z7732 u64 64),(R u65 Z126 65)⟩,⟨(R u84 Z970 84),Z4615,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1657 u80 80),(R Z5664 u103 103),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7233,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z347 u72 72),Z3672,Z7808,(R Z347 u72 72)⟩,⟨Z1147,(R Z4847 u72 72),Z1147,Z1147⟩,⟨Z1847,(R Z6778 u64 64),Z1847,Z1847⟩,⟨(R u49 Z2587 49),Z7373,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z532,Z3879,Z532,Z532⟩,⟨Z1336,Z5019,Z1336,Z1336⟩,⟨Z2000,Z6874,Z2000,Z2000⟩,⟨(R u56 Z2850 56),(R Z7545 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z617 u80 80),Z4212,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1469 29),Z5434,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2222,Z7091,Z2222,Z2222⟩,⟨(R (R Z3207 u110 110) u125 125),Z7654,(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,Z7674,(R u65 Z26 65)⟩,⟨(R u16 Z784 16),(R Z4338 u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1507 29),Z5497,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2252 60),Z7120,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R u84 Z183 84),Z3546,Z7752,(R u84 Z183 84)⟩,⟨(R u84 Z1034 84),(R Z4749 u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u106 Z1756 106),Z5738,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2499 49),Z7284,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3735,(R Z7831 u64 64),(R u16 Z368 16)⟩,⟨Z1193,(R Z4896 u72 72),Z1193,Z1193⟩,⟨Z1867,Z6827,Z1867,Z1867⟩,⟨(R u84 Z2670 84),Z7495,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z558,(R Z4013 u72 72),Z558,Z558⟩,⟨Z1382,Z5222,Z1382,Z1382⟩,⟨(R u56 Z2050 56),Z6952,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 Z2959 60),(R Z7577 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3357,Z7697,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4435,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5561 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2297 45),Z7145,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z268 u14 14),Z3591,Z7774,(R Z268 u14 14)⟩,⟨(R u93 Z1082 93),(R Z4803 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1813 u103 103),(R Z6529 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2521 113),(R Z7331 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3818,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u56 Z1217 56),Z4960,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1945,Z6843,Z1945,Z1945⟩,⟨(R u56 Z2749 56),Z7513,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z574,Z4070,Z574,Z574⟩,⟨Z1408,Z5253,Z1408,Z1408⟩,⟨(R u106 Z2166 106),Z6994,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u127 Z3038 127),Z7607,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3427,Z7714,(R u1 Z92 1)⟩,⟨Z926,Z4535,Z926,Z926⟩,⟨(R u16 Z1623 16),Z5623,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2332 45),(R Z7171 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z310,Z3642,(R Z7795 u64 64),Z310⟩,⟨Z1121,(R Z4828 u72 72),Z1121,Z1121⟩,⟨Z1830,Z6740,Z1830,Z1830⟩,⟨(R u113 Z2553 113),Z7353,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z502 78),Z3861,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1304,Z4991,Z1304,Z1304⟩,⟨(R Z1971 u110 110),Z6859,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u56 Z2794 56),Z7533,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z599,Z4104,Z599,Z599⟩,⟨Z1440,(R Z5286 u103 103),Z1440,Z1440⟩,⟨Z2199,Z7056,Z2199,Z2199⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7642 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,Z7736,(R u65 Z130 65)⟩,⟨(R u84 Z1018 84),Z4675,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5682 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u16 Z2442 16),(R Z7247 u64 64),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3680,Z7813,(R (R Z351 u72 72) u103 103)⟩,⟨Z1158,(R Z4853 u72 72),Z1158,Z1158⟩,⟨Z1851,Z6799,Z1851,Z1851⟩,⟨(R u49 Z2591 49),Z7378,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z537,(R Z3976 u72 72),Z537,Z537⟩,⟨Z1349,Z5027,Z1349,Z1349⟩,⟨Z2030,(R Z6880 u64 64),Z2030,Z2030⟩,⟨(R u56 Z2859 56),Z7550,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4219,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1473 29),Z5443,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2229,Z7097,Z2229,Z2229⟩,⟨(R u127 Z3243 127),Z7658,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3255 127),Z7663,(R u1 Z5 1)⟩,⟨Z724,Z4236,Z724,Z724⟩,⟨(R u93 Z1485 93),(R Z5456 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2237,Z7109,Z2237,Z2237⟩⟩,⟨⟨Z159,Z3527,Z7741,Z159⟩,⟨(R u84 Z1023 84),(R Z4734 u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5709 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2469,(R Z7256 u64 64),Z2469,Z2469⟩⟩,⟨⟨Z357,Z3691,Z7820,Z357⟩,⟨Z1173,(R Z4863 u72 72),Z1173,Z1173⟩,⟨Z1856,Z6810,Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z7390,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z544,(R Z3991 u72 72),Z544,Z544⟩,⟨Z1357,Z5045,Z1357,Z1357⟩,⟨(R u56 Z2036 56),Z6889,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R u56 Z2866 56) u64 64),Z7555,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,Z7680,(R u65 Z31 65)⟩,⟨(R u16 Z795 16),Z4362,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1530 93),Z5516,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u106 Z2269 106),Z7128,(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨(R u1 Z206 1),Z3566,Z7760,(R u1 Z206 1)⟩,⟨(R u84 Z1039 84),(R Z4773 u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1774,(R Z5791 u103 103),Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z7309,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3759,Z7840,(R u16 Z373 16)⟩,⟨Z1199,Z4926,Z1199,Z1199⟩,⟨(R u45 Z1873 45),Z6832,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2708 113),Z7502,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z563,(R Z4030 u72 72),Z563,Z563⟩,⟨Z1390,Z5233,Z1390,Z1390⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6972,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u106 Z2991 106),(R Z7587 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3375,Z7703,(R u65 Z65 65)⟩,⟨Z883,Z4474,Z883,Z883⟩,⟨(R u93 Z1582 93),(R Z5590 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2303 45),(R Z7151 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u78 Z282 78),Z3615,Z7779,(R u78 Z282 78)⟩,⟨Z1101,(R Z4811 u72 72),Z1101,Z1101⟩,⟨Z1819,Z6713,Z1819,Z1819⟩,⟨(R u49 Z2526 49),Z7338,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z483 u42 42),Z3829,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u84 Z1232 84),(R Z4971 u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1950,Z6848,Z1950,Z1950⟩,⟨Z2769,Z7518,Z2769,Z2769⟩⟩,⟨⟨Z579,Z4079,Z579,Z579⟩,⟨Z1414,Z5262,Z1414,Z1414⟩,⟨(R u106 Z2177 106),Z7010,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u60 Z3054 60),Z7612,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3465,Z7721,(R u1 Z103 1)⟩,⟨(R Z958 u20 20),(R Z4559 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1645,Z5645,Z1645,Z1645⟩,⟨(R u45 Z2386 45),(R Z7187 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z321,Z3651,Z7800,Z321⟩,⟨Z1137,(R Z4836 u72 72),Z1137,Z1137⟩,⟨Z1835,Z6753,Z1835,Z1835⟩,⟨(R u113 Z2558 113),Z7362,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z516,Z3868,Z516,Z516⟩,⟨Z1321,Z5003,Z1321,Z1321⟩,⟨Z1983,Z6864,Z1983,Z1983⟩,⟨(R u127 Z2831 127),(R Z7538 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z607,Z4195,Z607,Z607⟩,⟨(R u84 Z1447 84),Z5305,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2212,Z7083,Z2212,Z2212⟩,⟨(R Z3180 u64 64),Z7647,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R Z3261 u125 125) 127),Z7667,(R u1 Z18 1)⟩,⟨Z768,Z4319,Z768,Z768⟩,⟨(R u93 Z1493 93),Z5471,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2241,Z7113,Z2241,Z2241⟩⟩,⟨⟨(R Z165 u20 20),Z3533,Z7745,(R Z165 u20 20)⟩,⟨(R u84 Z1027 84),(R Z4739 u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1735,(R Z5717 u103 103),Z1735,Z1735⟩,⟨(R (R Z2484 u80 80) u110 110),Z7263,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨(R u16 Z361 16),Z3721,Z7824,(R u16 Z361 16)⟩,⟨Z1182,(R Z4871 u72 72),Z1182,Z1182⟩,⟨Z1860,Z6820,Z1860,Z1860⟩,⟨(R u113 Z2616 113),(R Z7397 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z548,(R Z4002 u72 72),Z548,Z548⟩,⟨Z1368,Z5210,Z1368,Z1368⟩,⟨(R u56 Z2040 56),Z6925,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u113 Z2928 113),(R Z7560 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3335,Z7688,(R u1 Z37 1)⟩,⟨(R u16 (R Z799 u14 14) 16),Z4415,(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5526,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2275,Z7134,Z2275,Z2275⟩⟩,⟨⟨(R u65 Z227 65),Z3577,(R Z7767 u64 64),(R u65 Z227 65)⟩,⟨(R u29 Z1044 29),(R Z4778 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1787,Z5809,Z1787,Z1787⟩,⟨(R u113 Z2513 113),Z7313,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3765,(R Z7845 u64 64),(R u1 Z414 1)⟩,⟨Z1204,Z4931,Z1204,Z1204⟩,⟨(R u109 Z1906 109),Z6836,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z7506,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z567,(R Z4043 u72 72),Z567,Z567⟩,⟨Z1395,(R Z5239 u103 103),Z1395,Z1395⟩,⟨(R u45 Z2095 45),Z6977,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u60 Z3002 60),(R Z7596 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,Z7707,(R u65 Z69 65)⟩,⟨(R Z906 u20 20),Z4515,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5599,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2310 45),Z7155,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z292,Z3620,Z7784,Z292⟩,⟨Z1108,(R Z4816 u72 72),Z1108,Z1108⟩,⟨Z1823,Z6724,Z1823,Z1823⟩,⟨(R u49 Z2530 49),Z7344,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z491 78),Z3843,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1267 29),Z4980,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1956,Z6852,Z1956,Z1956⟩,⟨(R Z2781 u120 120),Z7523,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u16 Z583 16),Z4083,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u60 Z1420 60),(R Z5269 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R u106 Z2184 106) u110 110),Z7017,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u60 Z3061 60),(R Z7626 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R Z7726 u64 64),(R u65 Z117 65)⟩,⟨(R u84 Z967 84),(R Z4591 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1654,Z5657,Z1654,Z1654⟩,⟨(R u109 Z2409 109),Z7207,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z326,Z3656,Z7804,Z326⟩,⟨Z1144,(R (R Z4841 u72 72) u103 103),Z1144,Z1144⟩,⟨Z1839,Z6771,Z1839,Z1839⟩,⟨(R u49 Z2577 49),(R Z7369 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z525,Z3876,Z525,Z525⟩,⟨Z1329,Z5010,Z1329,Z1329⟩,⟨Z1996,(R Z6868 u64 64),Z1996,Z1996⟩,⟨(R u56 Z2844 56),Z7542,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z614 u80 80),Z4209,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u84 Z1456 84),Z5431,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2218,Z7087,Z2218,Z2218⟩,⟨Z3199,(R Z7651 u64 64),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3300 127),Z7671,(R u65 Z22 65)⟩,⟨(R (R Z774 u77 77) u80 80),Z4331,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1502 29),(R Z5483 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2249,(R Z7117 u64 64),Z2249,Z2249⟩⟩,⟨⟨(R u84 Z177 84),Z3542,Z7749,(R u84 Z177 84)⟩,⟨(R u84 Z1031 84),(R (R Z4743 u72 72) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u106 Z1752 106),(R Z5726 u103 103),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2493 49),Z7272,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z365,Z3726,Z7828,Z365⟩,⟨Z1190,(R (R Z4881 u72 72) u103 103),Z1190,Z1190⟩,⟨Z1864,Z6824,Z1864,Z1864⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7492,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z555,(R Z4010 u72 72),Z555,Z555⟩,⟨Z1377,Z5216,Z1377,Z1377⟩,⟨(R u56 Z2046 56),Z6948,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2946,Z7570,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3352,Z7692,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4430,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5536,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u106 Z2283 106),Z7139,(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨(R Z244 u77 77),Z3585,Z7771,(R Z244 u77 77)⟩,⟨(R u93 Z1070 93),(R Z4800 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1799,Z5855,Z1799,Z1799⟩,⟨(R u113 Z2517 113),Z7318,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3803,(R Z7850 u64 64),(R u65 Z441 65)⟩,⟨(R u56 Z1211 56),Z4955,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1937,Z6840,Z1937,Z1937⟩,⟨(R u56 Z2738 56),Z7510,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u16 Z571 16),Z4062,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1404,Z5247,Z1404,Z1404⟩,⟨(R u109 Z2122 109),Z6985,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3015,(R Z7604 u64 64),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3413,(R Z7711 u64 64),(R u1 Z89 1)⟩,⟨(R u84 Z921 84),(R Z4523 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R u109 Z2322 109),(R Z7162 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z303,Z3637,Z7789,Z303⟩,⟨Z1117,(R Z4824 u72 72),Z1117,Z1117⟩,⟨Z1827,Z6736,Z1827,Z1827⟩,⟨(R u113 Z2550 113),Z7349,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z3858,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨(R u93 Z1292 93),Z4985,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1963,Z6856,Z1963,Z1963⟩,⟨(R Z2786 u120 120),(R Z7530 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z593,Z4099,Z593,Z593⟩,⟨(R u60 Z1429 60),Z5279,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2189,(R Z7035 u64 64),Z2189,Z2189⟩,⟨(R u60 Z3068 60),Z7636,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,Z7733,(R u65 Z127 65)⟩,⟨Z988,(R Z4627 u103 103),Z988,Z988⟩,⟨(R Z1658 u80 80),Z5670,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2421 109),(R Z7237 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3675,Z7809,(R (R Z348 u72 72) u103 103)⟩,⟨Z1148,(R Z4849 u72 72),Z1148,Z1148⟩,⟨Z1848,Z6794,Z1848,Z1848⟩,⟨(R u49 Z2588 49),Z7375,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z533,Z3881,Z533,Z533⟩,⟨Z1343,(R Z5021 u103 103),Z1343,Z1343⟩,⟨Z2001,Z6875,Z2001,Z2001⟩,⟨(R u56 Z2852 56),Z7546,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4214,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1470 29),Z5437,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2223,Z7092,Z2223,Z2223⟩,⟨(R (R Z3208 u110 110) u125 125),Z7655,(R (R Z3208 u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3318,Z7676,(R u65 Z27 65)⟩,⟨(R u16 Z785 16),(R Z4339 u103 103),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1509 29),Z5501,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 Z2259 60),Z7121,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u84 Z187 84),Z3547,(R Z7753 u64 64),(R u84 Z187 84)⟩,⟨(R u84 Z1035 84),(R Z4769 u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1761,Z5741,Z1761,Z1761⟩,⟨(R u49 Z2505 49),Z7285,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z369,Z3738,(R Z7832 u64 64),Z369⟩,⟨Z1195,Z4922,Z1195,Z1195⟩,⟨Z1868,(R Z6828 u64 64),Z1868,Z1868⟩,⟨(R (R Z2675 u120 120) u124 124),Z7497,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z559,(R Z4014 u72 72),Z559,Z559⟩,⟨Z1383,Z5224,Z1383,Z1383⟩,⟨Z2052,Z6953,Z2052,Z2052⟩,⟨(R u60 Z2961 60),Z7579,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,Z7698,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4439 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5564 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2298 45),Z7146,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3594,(R Z7775 u64 64),(R Z269 u14 14)⟩,⟨(R u93 Z1083 93),(R Z4804 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1814 u103 103),(R Z6531 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2522,Z7332,Z2522,Z2522⟩⟩,⟨⟨(R Z455 u77 77),Z3823,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u56 Z1221 56),Z4961,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1946,Z6844,Z1946,Z1946⟩,⟨(R u56 Z2750 56),Z7514,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z575,Z4071,Z575,Z575⟩,⟨Z1409,Z5256,Z1409,Z1409⟩,⟨(R u106 Z2170 106),Z6995,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3042 127),Z7608,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3437,Z7715,(R u1 Z99 1)⟩,⟨Z934,Z4536,Z934,Z934⟩,⟨(R Z1628 u64 64),(R Z5626 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2337 45),(R Z7172 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z314,Z3644,(R Z7796 u64 64),Z314⟩,⟨Z1124,(R Z4829 u72 72),Z1124,Z1124⟩,⟨Z1831,Z6741,Z1831,Z1831⟩,⟨(R u113 Z2554 113),Z7354,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z3862,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1307,Z4992,Z1307,Z1307⟩,⟨(R Z1972 u110 110),Z6860,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u56 Z2797 56),Z7534,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z600,Z4113,Z600,Z600⟩,⟨(R u84 Z1441 84),(R Z5287 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2203,Z7060,Z2203,Z2203⟩,⟨(R (R u60 Z3078 60) u64 64),Z7643,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3501,Z7737,Z141⟩,⟨(R u84 Z1019 84),Z4686,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5693,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2453 16),Z7248,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R Z352 u103 103),Z3682,(R Z7814 u64 64),(R Z352 u103 103)⟩,⟨Z1165,(R Z4854 u72 72),Z1165,Z1165⟩,⟨Z1852,Z6802,Z1852,Z1852⟩,⟨(R u113 Z2602 113),Z7381,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z539,(R Z3982 u72 72),Z539,Z539⟩,⟨Z1352,(R Z5030 u103 103),Z1352,Z1352⟩,⟨Z2032,Z6881,Z2032,Z2032⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7551 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R Z4223 u103 103),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1474 29),Z5444,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2232,Z7099,Z2232,Z2232⟩,⟨(R u127 Z3244 127),(R Z7659 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 (R Z3258 u125 125) 127),Z7664,(R u1 Z6 1)⟩,⟨(R u16 Z729 16),Z4246,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1486 93),Z5458,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2238,Z7110,Z2238,Z2238⟩⟩,⟨⟨(R Z162 u20 20),Z3528,Z7742,(R Z162 u20 20)⟩,⟨(R u84 Z1024 84),(R Z4736 u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1712,Z5711,Z1712,Z1712⟩,⟨Z2478,Z7257,Z2478,Z2478⟩⟩,⟨⟨(R u16 Z358 16),Z3716,Z7821,(R u16 Z358 16)⟩,⟨Z1177,(R Z4866 u72 72),Z1177,Z1177⟩,⟨Z1857,Z6811,Z1857,Z1857⟩,⟨(R u113 Z2613 113),(R Z7391 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z545,(R Z3994 u72 72),Z545,Z545⟩,⟨Z1359,Z5049,Z1359,Z1359⟩,⟨Z2037,Z6893,Z2037,Z2037⟩,⟨Z2893,(R Z7556 u64 64),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,(R Z7681 u64 64),(R u65 Z34 65)⟩,⟨(R u16 Z796 16),Z4363,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1531 93),Z5519,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u106 Z2270 106),Z7129,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z218,Z3572,Z7761,Z218⟩,⟨(R u84 Z1040 84),(R Z4774 u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1782,(R Z5794 u103 103),Z1782,Z1782⟩,⟨(R u113 Z2510 113),Z7310,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z376,Z3760,(R Z7841 u64 64),Z376⟩,⟨Z1200,Z4927,Z1200,Z1200⟩,⟨(R u45 Z1879 45),Z6833,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2713 113),Z7503,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z564,(R Z4031 u72 72),Z564,Z564⟩,⟨Z1391,Z5236,Z1391,Z1391⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6973,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u106 Z2992 106),Z7588,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3376,(R Z7704 u64 64),(R u65 Z66 65)⟩,⟨Z900,(R Z4483 u103 103),Z900,Z900⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5593,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2306 45),Z7152,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z283,Z3616,Z7780,Z283⟩,⟨Z1102,(R Z4813 u72 72),Z1102,Z1102⟩,⟨Z1820,Z6719,Z1820,Z1820⟩,⟨(R u49 Z2527 49),Z7340,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z3830,(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨(R u84 Z1238 84),Z4974,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1951,Z6849,Z1951,Z1951⟩,⟨Z2777,Z7520,Z2777,Z2777⟩⟩,⟨⟨Z580,Z4080,Z580,Z580⟩,⟨Z1416,Z5263,Z1416,Z1416⟩,⟨(R u106 Z2178 106),Z7011,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z3055 60),Z7613,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3469,(R Z7722 u64 64),(R u1 Z104 1)⟩,⟨(R Z959 u20 20),Z4571,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1647,Z5653,Z1647,Z1647⟩,⟨(R u45 Z2393 45),Z7203,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z322,Z3652,Z7801,Z322⟩,⟨Z1140,(R Z4838 u72 72),Z1140,Z1140⟩,⟨Z1836,Z6757,Z1836,Z1836⟩,⟨Z2574,Z7363,Z2574,Z2574⟩⟩,⟨⟨Z518,Z3873,Z518,Z518⟩,⟨Z1322,(R Z5004 u103 103),Z1322,Z1322⟩,⟨Z1984,Z6865,Z1984,Z1984⟩,⟨(R (R Z2836 u103 103) u120 120),Z7539,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z611,Z4199,Z611,Z611⟩,⟨(R u84 Z1450 84),Z5418,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2213,Z7084,Z2213,Z2213⟩,⟨(R Z3181 u64 64),Z7648,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 (R Z3263 u125 125) 127),Z7668,(R u65 Z19 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z4326,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5473 u103 103),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨Z2242,Z7114,Z2242,Z2242⟩⟩,⟨⟨(R Z166 u20 20),Z3534,Z7746,(R Z166 u20 20)⟩,⟨(R u84 Z1028 84),(R Z4740 u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1736 u42 42),Z5719,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7264 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨(R u16 Z362 16),Z3722,Z7825,(R u16 Z362 16)⟩,⟨Z1184,(R Z4874 u72 72),Z1184,Z1184⟩,⟨Z1861,Z6821,Z1861,Z1861⟩,⟨(R u113 Z2617 113),Z7489,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z550,(R Z4006 u72 72),Z550,Z550⟩,⟨Z1369,Z5211,Z1369,Z1369⟩,⟨(R u56 Z2042 56),(R Z6931 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2933 113),(R Z7566 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3339,Z7689,(R u1 Z38 1)⟩,⟨(R u16 (R Z800 u14 14) 16),Z4422,(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨(R u93 Z1535 93),Z5532,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2277,(R Z7136 u64 64),Z2277,Z2277⟩⟩,⟨⟨(R u65 Z232 65),Z3578,(R Z7768 u64 64),(R u65 Z232 65)⟩,⟨(R u29 Z1050 29),(R Z4779 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1788,(R Z5823 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2514 113),Z7314,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3767,Z7846,(R u1 Z415 1)⟩,⟨(R u56 Z1205 56),Z4932,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z1920 u103 103),Z6837,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2726 113),Z7507,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z568,Z4054,Z568,Z568⟩,⟨Z1396,Z5241,Z1396,Z1396⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6981 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3003 60),Z7597,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3393,Z7708,(R u65 Z70 65)⟩,⟨(R Z907 u20 20),Z4516,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1593 93),(R Z5600 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2312 45),Z7156,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u78 Z293 78),Z3632,Z7785,(R u78 Z293 78)⟩,⟨Z1111,(R (R Z4818 u72 72) u103 103),Z1111,Z1111⟩,⟨Z1824,Z6726,Z1824,Z1824⟩,⟨(R u49 Z2531 49),Z7345,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z3847,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u93 Z1281 93),Z4981,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1957,Z6853,Z1957,Z1957⟩,⟨(R Z2782 u120 120),Z7524,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u16 Z584 16),Z4084,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u60 Z1423 60),Z5271,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R u106 Z2185 106) u110 110),Z7028,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u60 Z3062 60),Z7633,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,Z7730,(R u65 Z118 65)⟩,⟨(R u84 Z968 84),Z4603,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1655 u80 80),Z5658,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7208,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z340,Z3660,Z7806,Z340⟩,⟨Z1145,(R Z4843 u72 72),Z1145,Z1145⟩,⟨Z1845,Z6772,Z1845,Z1845⟩,⟨(R u49 Z2578 49),Z7370,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z528,Z3877,Z528,Z528⟩,⟨Z1330,(R Z5013 u103 103),Z1330,Z1330⟩,⟨Z1998,Z6872,Z1998,Z1998⟩,⟨(R u56 Z2846 56),Z7543,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z615,Z4210,Z615,Z615⟩,⟨(R Z1462 u124 124),Z5432,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2219,Z7088,Z2219,Z2219⟩,⟨Z3202,Z7652,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3306,(R Z7672 u64 64),(R u65 Z24 65)⟩,⟨(R u16 Z782 16),Z4334,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u29 Z1504 29),(R Z5486 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u60 Z2250 60),Z7118,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u84 Z181 84),Z3543,Z7750,(R u84 Z181 84)⟩,⟨(R u84 Z1032 84),(R Z4745 u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u106 Z1753 106),(R Z5727 u103 103),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2494 49),Z7281,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z366,Z3729,(R Z7829 u64 64),Z366⟩,⟨Z1191,(R Z4889 u72 72),Z1191,Z1191⟩,⟨Z1865,Z6825,Z1865,Z1865⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7493,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z556,(R Z4011 u72 72),Z556,Z556⟩,⟨Z1380,Z5217,Z1380,Z1380⟩,⟨Z2048,Z6950,Z2048,Z2048⟩,⟨(R u60 Z2947 60),Z7571,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3353,Z7694,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4431,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5537,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2286,Z7142,Z2286,Z2286⟩⟩,⟨⟨Z247,Z3586,Z7772,Z247⟩,⟨(R u93 Z1076 93),(R Z4801 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,Z6473,Z1800,Z1800⟩,⟨(R u113 Z2518 113),(R Z7319 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3806,(R Z7852 u64 64),(R u65 Z446 65)⟩,⟨Z1215,Z4956,Z1215,Z1215⟩,⟨Z1940,Z6841,Z1940,Z1940⟩,⟨(R u56 Z2746 56),(R Z7511 u64 64),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u16 Z572 16),Z4063,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1406,Z5248,Z1406,Z1406⟩,⟨(R u106 Z2164 106),Z6987,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3025 u63 63),Z7605,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3417,Z7712,(R u1 Z90 1)⟩,⟨(R u84 Z922 84),Z4531,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u16 Z1612 16),Z5619,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z7165,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩⟩,⟨⟨Z308,Z3639,(R Z7790 u64 64),Z308⟩,⟨Z1118,(R Z4826 u72 72),Z1118,Z1118⟩,⟨Z1828,Z6737,Z1828,Z1828⟩,⟨(R u113 Z2551 113),Z7351,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z499,Z3859,Z499,Z499⟩,⟨(R u93 Z1293 93),Z4986,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1966,Z6857,Z1966,Z1966⟩,⟨Z2787,Z7531,Z2787,Z2787⟩⟩,⟨⟨Z594,Z4102,Z594,Z594⟩,⟨(R u60 Z1432 60),Z5280,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2197,Z7039,Z2197,Z2197⟩,⟨(R u60 Z3072 60),Z7638,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,Z7734,(R u65 Z128 65)⟩,⟨(R u84 Z1016 84),(R Z4631 u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5674,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7241,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3677,Z7810,(R (R Z349 u72 72) u103 103)⟩,⟨Z1154,(R Z4850 u72 72),Z1154,Z1154⟩,⟨Z1849,Z6797,Z1849,Z1849⟩,⟨(R u49 Z2589 49),(R Z7376 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z534,(R Z3974 u72 72),Z534,Z534⟩,⟨Z1345,Z5023,Z1345,Z1345⟩,⟨Z2002,Z6876,Z2002,Z2002⟩,⟨(R u56 Z2853 56),Z7547,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4215,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1471 29),Z5438,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2224,Z7093,Z2224,Z2224⟩,⟨(R (R Z3209 u110 110) u125 125),Z7656,(R (R Z3209 u110 110) u125 125),(R (R Z3209 u110 110) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3319,(R Z7677 u64 64),(R u65 Z28 65)⟩,⟨(R u16 Z786 16),Z4346,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1527 93),Z5509,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2261 60),Z7122,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R Z189 u72 72),Z3550,Z7754,(R Z189 u72 72)⟩,⟨(R u84 Z1036 84),(R Z4770 u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1765,Z5745,Z1765,Z1765⟩,⟨(R u113 Z2506 113),(R Z7292 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3739,Z7833,(R u16 Z370 16)⟩,⟨Z1196,Z4923,Z1196,Z1196⟩,⟨Z1869,Z6829,Z1869,Z1869⟩,⟨Z2681,Z7499,Z2681,Z2681⟩⟩,⟨⟨Z560,(R Z4015 u72 72),Z560,Z560⟩,⟨Z1384,Z5225,Z1384,Z1384⟩,⟨Z2067,Z6955,Z2067,Z2067⟩,⟨(R Z2971 u42 42),Z7580,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3366,Z7699,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4450,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5572,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2299 45),Z7147,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z270,Z3596,Z7776,Z270⟩,⟨Z1091,(R (R Z4805 u72 72) u103 103),Z1091,Z1091⟩,⟨Z1815,Z6681,Z1815,Z1815⟩,⟨(R u49 Z2523 49),Z7334,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,⟨(R Z1222 u20 20),Z4964,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1947,Z6845,Z1947,Z1947⟩,⟨Z2754,Z7515,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z576 16),Z4075,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1410,Z5258,Z1410,Z1410⟩,⟨(R u106 Z2171 106),Z7002,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3043 127),Z7609,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,Z7716,(R u1 Z100 1)⟩,⟨Z936,Z4546,Z936,Z936⟩,⟨Z1639,(R Z5627 u103 103),Z1639,Z1639⟩,⟨Z2382,Z7174,Z2382,Z2382⟩⟩,⟨⟨Z315,Z3645,Z7797,Z315⟩,⟨Z1125,(R (R Z4830 u72 72) u103 103),Z1125,Z1125⟩,⟨Z1832,Z6745,Z1832,Z1832⟩,⟨(R u113 Z2555 113),Z7355,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z3863,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1309,Z4997,Z1309,Z1309⟩,⟨(R Z1974 u110 110),Z6861,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2803,Z7535,Z2803,Z2803⟩⟩,⟨⟨Z601,Z4114,Z601,Z601⟩,⟨Z1442,(R Z5290 u103 103),Z1442,Z1442⟩,⟨Z2209,Z7061,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7644,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z146,Z3503,Z7738,Z146⟩,⟨(R u84 Z1020 84),Z4687,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5696,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2456 u64 64),Z7249,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z354,Z3684,(R Z7816 u64 64),Z354⟩,⟨Z1167,(R Z4857 u72 72),Z1167,Z1167⟩,⟨Z1853,(R Z6805 u64 64),Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z7382 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z541,(R Z3983 u72 72),Z541,Z541⟩,⟨Z1353,(R Z5031 u103 103),Z1353,Z1353⟩,⟨(R u56 Z2033 56),(R Z6882 u64 64),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R u56 Z2862 56) u64 64),Z7552,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4231,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1477 29),Z5448,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2233,Z7100,Z2233,Z2233⟩,⟨(R u127 Z3245 127),Z7660,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37138 ok37138)
