import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s15271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1044925283906158628) (lf 57349) (lf 57349)) (lf 1044936279962468516) (lf 6241755165) (lf 783712100156669968)) (node (node (lf 92919001325703) (lf 129752305074196) (lf 92919001325703) (lf 92919001325703)) (lf 9002839869819446395028) (lf 15638241449) (lf 10201333784)) (node (node (lf 47832447000599) (lf 1153040265150922822) (lf 47832447000599) (lf 47832447000599)) (lf 12684992669) (lf 3162383) (lf 810742496027377708)) (node (lf 303139) (lf 5839167571) (lf 3211625) (lf 14362083414))) (node (node (node (lf 1089541) (lf 1062958374113345606) (lf 1089541) (lf 1089541)) (lf 130303739076749) (lf 1990885) (lf 94564442800144)) (node (node (lf 80999653353768227677749252) (lf 118758396592166) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 9076653869361651925158) (lf 17248919785) (lf 117658213859356)) (node (lf 6715326495144419672198) (lf 1564831) (lf 3227941) (lf 11543511084)) (node (lf 99517413499013) (lf 119311441748167) (lf 3252619) (lf 738675560435449868))) (node (node (node (lf 13221601413) (lf 1153029265873731592) (lf 13221601413) (lf 13221601413)) (lf 96218677297294) (lf 7047258149) (lf 6443040784)) (node (node (lf 96217938911367) (lf 17181474884) (lf 96217938911367) (lf 96217938911367)) (lf 101717107974297) (lf 134706416615604) (lf 95668115193886)) (node (lf 101715094462601) (lf 97926681115941660810297348) (lf 3506487) (lf 819754094670823476)) (node (lf 100617059360903) (lf 6510288983) (lf 13087522846) (lf 747682759824424974))) (node (node (node (lf 10134560903) (lf 135249326424076) (lf 10134560903) (lf 10134560903)) (lf 12148170899) (lf 7449944167) (lf 7084333434206809341976)) (node (node (lf 29139004497941) (lf 16375513198) (lf 29139004497941) (lf 29139004497941)) (lf 1564843) (lf 2097398) (lf 774711499985092648)) (node (lf 1269899) (lf 57730333745223) (lf 3457353) (lf 105558754000960)) (node (lf 57728185999397) (lf 761939) (lf 12080930868) (lf 1044920335768289302)))) (node (node (node (node (lf 1204357) (lf 882796796832153638) (lf 1204357) (lf 1204357)) (lf 11745468587) (lf 6376054815) (lf 783713199668314128)) (node (node (lf 756688309476966532) (lf 108861718052886) (lf 756688309476966532) (lf 756688309476966532)) (lf 31339772698647) (lf 129758144315562) (lf 86871887822876)) (node (lf 87421443301523) (lf 4362592287) (lf 3162391) (lf 819749695282135084)) (node (lf 1400995) (lf 64327403610181) (lf 3178861) (lf 738675560167014408))) (node (node (node (lf 4630585349) (lf 127553751597160) (lf 4630585349) (lf 4630585349)) (lf 1062952877763674252) (lf 1990887) (lf 95662612267024)) (node (node (lf 85771370446980) (lf 135251071254566) (lf 85771370446980) (lf 85771370446980)) (lf 3825655861) (lf 17181802728) (lf 7084306415907579953182)) (node (lf 13745439023113) (lf 140750441922748) (lf 3162407) (lf 819750794525327406)) (node (lf 8412490009117514285188) (lf 135804250415255) (lf 3187075) (lf 891797947766325260))) (node (node (node (lf 1105927) (lf 8560262102494514708488) (lf 1105927) (lf 1105927)) (lf 4362461229) (lf 6778560549) (lf 688144)) (node (node (lf 783713206178758790) (lf 17181491270) (lf 783713206178758790) (lf 783713206178758790)) (lf 101716973658265) (lf 16577880279) (lf 819741998700740638)) (node (lf 119307280490633) (lf 125357547602052) (lf 3408193) (lf 105565196386356)) (node (lf 8486322021408760414342) (lf 6510288981) (lf 810742501865848876) (lf 85221681512462))) (node (node (node (lf 11208351879) (lf 107761669537806) (lf 11208351879) (lf 11208351879)) (lf 8929043885775664726162) (lf 7449927751) (lf 98966247473176)) (node (node (lf 83417800140907063963435012) (lf 17181868148) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1400987) (lf 3162371) (lf 95668786282536)) (node (lf 121506572181645) (lf 48933166948361) (lf 3359063) (lf 105559559405632)) (node (lf 7046766601) (lf 1810643) (lf 13086916684) (lf 13154607172)))) (node (node (node (node (lf 1204359) (lf 882806692436803640) (lf 1204359) (lf 1204359)) (lf 15772016811) (lf 193520556818524) (lf 86867861291024)) (node (node (lf 1006739467) (lf 17181098006) (lf 1006739467) (lf 1006739467)) (lf 93696104730989123407855638) (lf 15906726061) (lf 94568469331996)) (node (lf 118208171548823) (lf 12953575607) (lf 3391773) (lf 94563100852268)) (node (lf 88255274414894044227608610) (lf 102762974726248130400632900) (lf 3342701) (lf 891797947497889800))) (node (node (node (lf 4630683653) (lf 101164197019656) (lf 4630683653) (lf 4630683653)) (lf 3154436111) (lf 1925315) (lf 12080021520)) (node (node (lf 1171471) (lf 127555697705016) (lf 1171471) (lf 1171471)) (lf 35737953542169) (lf 16577880275) (lf 6641602572536254922782)) (node (lf 48932092846103) (lf 581699) (lf 3326247) (lf 105564793733166)) (node (lf 88858040197222780681601030) (lf 972895731106496662) (lf 107213926793232) (lf 85221547294732))) (node (node (node (lf 4764803079) (lf 91268860657676) (lf 4764803079) (lf 4764803079)) (lf 4362461201) (lf 16443613413) (lf 86871619387416)) (node (node (lf 1140957193) (lf 134154915053656) (lf 1140957193) (lf 1140957193)) (lf 864792845495894168) (lf 16577650871) (lf 10603790366)) (node (lf 972861642219094152) (lf 12027736542807803314182) (lf 3547567) (lf 12080382004)) (node (lf 2751782921) (lf 53332287234073) (lf 94563100622883) (lf 828747553519894548))) (node (node (node (lf 13356032135) (lf 129751902421006) (lf 13356032135) (lf 13356032135)) (lf 64324987297813) (lf 16577798375) (lf 864774697781821464)) (node (node (lf 99516339658901) (lf 1153040263003439142) (lf 99516339658901) (lf 99516339658901)) (lf 4362575901) (lf 3547567) (lf 963862685005971496)) (node (lf 10551816850382935736334) (lf 1925323) (lf 3408225) (lf 12885688384)) (node (lf 128104447402149) (lf 1728667) (lf 1597536) (lf 15838961772)))) (node (node (node (node (lf 1335435) (lf 1044942876092203076) (lf 1335435) (lf 1335435)) (lf 7315234853) (lf 843843) (lf 11274616848)) (node (node (lf 24740957921293) (lf 129753378816036) (lf 24740957921293) (lf 24740957921293)) (lf 135801968418983) (lf 1648378493627318318) (lf 105563585773596)) (node (lf 100615985488019) (lf 12819292319) (lf 3440927) (lf 963864884029259820)) (node (lf 99517413531813) (lf 48934106488855) (lf 3285391) (lf 698136016963354636))) (node (node (node (lf 11074084997) (lf 135249057988616) (lf 11074084997) (lf 11074084997)) (lf 61026049777679) (lf 8929278100447367282850) (lf 105558217064464)) (node (node (lf 9961448974183116652550) (lf 135252279214136) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 4362543145) (lf 7852433461) (lf 774706002963824670)) (node (lf 48932092846089) (lf 1728707) (lf 3309873) (lf 117659421818926)) (node (lf 100617059377319) (lf 1777753) (lf 774708756306296856) (lf 698139315632504846))) (node (node (node (lf 2617434119) (lf 118756651761676) (lf 2617434119) (lf 2617434119)) (lf 4362412049) (lf 16443547813) (lf 7084324427007554584600)) (node (node (lf 14161207443) (lf 134155988795496) (lf 14161207443) (lf 14161207443)) (lf 1548467) (lf 7852466233) (lf 117658348077086)) (node (lf 253979) (lf 1035945575395639430) (lf 3162439) (lf 12214435894)) (node (lf 57727112241161) (lf 14564376728) (lf 878307492130979886) (lf 85222084165652))) (node (node (node (lf 79791760605864921497911300) (lf 17181032462) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 134702591025301) (lf 15503777959) (lf 83569326751768)) (node (node (lf 810731505810817156) (lf 1153030369411907652) (lf 810731505810817156) (lf 810731505810817156)) (lf 12953559213) (lf 3227913) (lf 783720898263105580)) (node (lf 855771350710796430) (lf 1663175) (lf 3514795) (lf 688204)) (node (lf 101716168319113) (lf 6510321749) (lf 864774695634010128) (lf 747687708499165220))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1062939682415673380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1044928033423917192) (lf 1810588) (lf 10469212176)) (node (node (lf 92919001325701) (lf 134150351650836) (lf 92919001325701) (lf 92919001325701)) (lf 9002857884217955877012) (lf 128108541542568) (lf 6715326497336932417564)) (node (node (lf 30238650327059) (lf 1153049062452035672) (lf 30238650327059) (lf 30238650327059)) (lf 1564735) (lf 3211535) (lf 810742496564248620)) (node (lf 319523) (lf 14430134419) (lf 3228009) (lf 698134917183275016))) (node (node (node (lf 872488965) (lf 108862053924934) (lf 872488965) (lf 872488965)) (lf 846771849111306380) (lf 1876163) (lf 11543085072)) (node (node (lf 95118293049483) (lf 127554489745446) (lf 95118293049483) (lf 95118293049483)) (lf 9076653869361651925142) (lf 1941737) (lf 10469769244)) (node (lf 7895918115861830975622) (lf 1581121) (lf 3260709) (lf 7084360467899201519662)) (node (lf 125906229502117) (lf 135804250415315) (lf 3424633) (lf 747682759690207244))) (node (node (node (lf 11074183301) (lf 7969885227341442498568) (lf 11074183301) (lf 11074183301)) (lf 104465350082702) (lf 7315693637) (lf 622608)) (node (node (lf 10671480967) (lf 118760544075846) (lf 10671480967) (lf 10671480967)) (lf 101717107875993) (lf 16443539636) (lf 7084360459103108497438)) (node (lf 119307280507017) (lf 97926681115943859833552900) (lf 3359035) (lf 100067638165556)) (node (lf 127005875364007) (lf 53332287348761) (lf 11275624488) (lf 882790748645785614))) (node (node (node (lf 11208302727) (lf 9002749775282748817420) (lf 11208302727) (lf 11208302727)) (lf 16308936883) (lf 7047274567) (lf 95667712540696)) (node (node (lf 46731190542357) (lf 16509747310) (lf 46731190542357) (lf 46731190542357)) (lf 1564827) (lf 2097342) (lf 774711500521963560)) (node (lf 1286173) (lf 48933166964745) (lf 3391821) (lf 105559559307328)) (node (lf 57727112224777) (lf 778323) (lf 12886237248) (lf 85222218383382)))) (node (node (node (node (lf 1335429) (lf 1044926383417786406) (lf 1335429) (lf 1335429)) (lf 11611234443) (lf 1585320401457348696) (lf 819741997224149008)) (node (node (lf 92369178402950) (lf 118757322850326) (lf 92369178402950) (lf 92369178402950)) (lf 65424633159703) (lf 1941613) (lf 6420223628153316507676)) (node (lf 100615582834835) (lf 4228309039) (lf 3375385) (lf 100067101294636)) (node (lf 1466531) (lf 48933972254741) (lf 3195245) (lf 747682759421771784))) (node (node (node (lf 2483134469) (lf 129752774852716) (lf 2483134469) (lf 2483134469)) (lf 8707709974640019669132) (lf 1892547) (lf 95663954444304)) (node (node (lf 94567463469188) (lf 17181229094) (lf 94567463469188) (lf 94567463469188)) (lf 35737953558553) (lf 1990771) (lf 756691603649003550)) (node (lf 31337759301653) (lf 140750441922744) (lf 3211559) (lf 100067235512366)) (node (lf 8412526037914533249156) (lf 135804116164807) (lf 3219847) (lf 972862741059141644))) (node (node (node (lf 1006706695) (lf 1153040260990173192) (lf 1006706695) (lf 1006706695)) (lf 3154485265) (lf 16443580645) (lf 14362001424)) (node (node (lf 9346855575561) (lf 127557845188696) (lf 9346855575561) (lf 9346855575561)) (lf 106115288604825) (lf 16577880247) (lf 100066161770526)) (node (lf 119309428007061) (lf 125357547602052) (lf 3440961) (lf 12080185396)) (node (lf 8486322024707295297670) (lf 5973385289) (lf 810742495423397932) (lf 698140415546802196))) (node (node (node (lf 13355835527) (lf 108861181181966) (lf 13355835527) (lf 13355835527)) (lf 1482805) (lf 7449927719) (lf 7084369463003828371480)) (node (node (lf 86321931657363) (lf 17181884534) (lf 86321931657363) (lf 86321931657363)) (lf 855787295240175770) (lf 3187075) (lf 810740296735686696)) (node (lf 846763051944411276) (lf 57729259970569) (lf 3424599) (lf 12885590080)) (node (lf 57728185999369) (lf 1810635) (lf 13087014996) (lf 13288824902)))) (node (node (node (node (lf 1335431) (lf 101165472530488) (lf 1335431) (lf 1335431)) (lf 8633859947400709554314) (lf 193520556818520) (lf 10603446288)) (node (node (lf 9597722763) (lf 91270471270436) (lf 9597722763) (lf 9597722763)) (lf 101717107859607) (lf 15906676909) (lf 95667980976156)) (node (lf 100615582834823) (lf 12953575599) (lf 3440925) (lf 94564443029548)) (node (lf 88255274378863047984037892) (lf 102762974726248130400632852) (lf 3162479) (lf 1044920334828765192))) (node (node (node (lf 4630814725) (lf 118756383326216) (lf 4630814725) (lf 4630814725)) (lf 7449468967) (lf 1925283) (lf 864791188308672528)) (node (node (lf 17043571204103) (lf 129754720993336) (lf 17043571204103) (lf 17043571204103)) (lf 4362543157) (lf 16577880243) (lf 6715389548831227346974)) (node (lf 31337759285257) (lf 1614019) (lf 3178801) (lf 95663149383726)) (node (lf 88859811120685952419553314) (lf 1108004270019068054) (lf 107215269134352) (lf 1098963530625744908))) (node (node (node (lf 1543626759) (lf 101164465455116) (lf 1543626759) (lf 1543626759)) (lf 4362444841) (lf 15906676933) (lf 6420223625954293252120)) (node (node (lf 1543675923) (lf 135254426697816) (lf 1543675923) (lf 1543675923)) (lf 499763) (lf 1112522164304265398) (lf 10603823134)) (node (lf 972878684850667656) (lf 98531217821732469624815622) (lf 3195205) (lf 864791188845625398)) (node (lf 7046766631) (lf 6510288921) (lf 94568939356204) (lf 882790749048438804))) (node (node (node (lf 1122313) (lf 9530359822) (lf 1122313) (lf 1122313)) (lf 93091568025198314593337364) (lf 15638257831) (lf 105563317338136)) (node (node (lf 99516339626117) (lf 9002983986652628320312) (lf 99516339626117) (lf 99516339626117)) (lf 4094074909) (lf 3383707) (lf 117659019165736)) (node (lf 10551960965571011592206) (lf 1663115) (lf 3440993) (lf 622664)) (node (lf 101716168335497) (lf 1663131) (lf 774702701744422928) (lf 1269870)))) (node (node (node (node (lf 1597579) (lf 1062957274601717828) (lf 1597579) (lf 1597579)) (lf 7315234829) (lf 106994141370981130044981282) (lf 819749693805658128)) (node (node (lf 42333143965709) (lf 135250937036836) (lf 42333143965709) (lf 42333143965709)) (lf 135802505322663) (lf 1648378493627318318) (lf 10469572636)) (node (lf 118208171532435) (lf 1564855) (lf 3522847) (lf 11543347244)) (node (lf 125905692598437) (lf 65426915254295) (lf 3309935) (lf 698139315498287116))) (node (node (node (lf 13221568645) (lf 7305793433487435923464) (lf 13221568645) (lf 13221568645)) (lf 96218744414351) (lf 7315726437) (lf 105558753935376)) (node (node (lf 96217938911371) (lf 118760409858116) (lf 96217938911371) (lf 96217938911371)) (lf 4362543129) (lf 16443654372) (lf 94568603549726)) (node (lf 10330573028832560988180) (lf 1613893) (lf 3424565) (lf 11677728814)) (node (lf 96218610196615) (lf 53332287348821) (lf 774708756574732316) (lf 698140415144149006))) (node (node (node (lf 4764917767) (lf 127552744914956) (lf 4764917767) (lf 4764917767)) (lf 1369119578441187344) (lf 15369543845) (lf 774702703892070424)) (node (node (lf 7748434236364146507923) (lf 135255500439656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1548459) (lf 7047159865) (lf 10603986974)) (node (lf 1286299) (lf 48933166964805) (lf 3211591) (lf 12214501430)) (node (lf 3825541157) (lf 14564376728) (lf 107214061240366) (lf 1107970730417373204))) (node (node (node (lf 79791760605869319544422404) (lf 101165002326036) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 6936804533563976614036) (lf 1908841) (lf 10201169944)) (node (node (lf 1237015) (lf 8560262135479863541828) (lf 1237015) (lf 1237015)) (lf 12953559197) (lf 3293449) (lf 783720899605282860)) (node (lf 87421510402190) (lf 1663119) (lf 3539297) (lf 14362001484)) (node (lf 128104447385737) (lf 6510321741) (lf 83567715745808) (lf 828752501791981604))))) (node (node (node (node (node (lf 1106053) (lf 90170356252708) (lf 1106053) (lf 1106053)) (lf 1044936279962468488) (lf 6510338135) (lf 756691601501437968)) (node (node (lf 83572078723204) (lf 135249863294996) (lf 83572078723204) (lf 83572078723204)) (lf 9002857885867424645268) (lf 7449976939) (lf 7084261378811794538524)) (node (node (lf 47832447049751) (lf 1153051261475323992) (lf 47832447049751) (lf 47832447049751)) (lf 4362592311) (lf 3244303) (lf 98967589650476)) (node (lf 1351843) (lf 16309182611) (lf 3309929) (lf 698139315229851656))) (node (node (node (lf 1409359877) (lf 1044953871208480856) (lf 1409359877) (lf 1409359877)) (lf 1062952877763674276) (lf 1876131) (lf 864786790262095888)) (node (node (lf 95118293049477) (lf 11140972582) (lf 95118293049477) (lf 95118293049477)) (lf 1515577) (lf 2105581) (lf 6346436652957855711262)) (node (lf 7896026202252887867526) (lf 1441187619047702584) (lf 3309861) (lf 98967723868206)) (node (lf 125906229436549) (lf 135804250415303) (lf 3449251) (lf 828747552983023628))) (node (node (node (lf 13221666949) (lf 8560181037701221892104) (lf 13221666949) (lf 13221666949)) (lf 104465350049934) (lf 7315693605) (lf 117653516222480)) (node (node (lf 11745222791) (lf 134153707094086) (lf 11745222791) (lf 11745222791)) (lf 106115288703145) (lf 2023543) (lf 810734800788160542)) (node (lf 119309428007063) (lf 15302435010) (lf 3350935) (lf 864790089333997620)) (node (lf 6715398561535624495238) (lf 5973401625) (lf 783720904101576748) (lf 972862741193359374))) (node (node (node (lf 13355786375) (lf 90169483231246) (lf 13355786375) (lf 13355786375)) (lf 12282388627) (lf 7047274535) (lf 6715425574329711493144)) (node (node (lf 46732801155093) (lf 2097262) (lf 46732801155093) (lf 46732801155093)) (lf 1466539) (lf 2015422) (lf 7084333443002902364200)) (node (lf 10478164998020038606868) (lf 57729259986953) (lf 3391829) (lf 12885491776)) (node (lf 3825541129) (lf 1007711) (lf 13087801408) (lf 11007123492)))) (node (node (node (node (lf 1597573) (lf 1062940781927301158) (lf 1597573) (lf 1597573)) (lf 15772000427) (lf 1585320401457348696) (lf 864777994168942608)) (node (node (lf 92369178402948) (lf 134150485868566) (lf 92369178402948) (lf 92369178402948)) (lf 93694038668630720082395158) (lf 1639370194860933164) (lf 774704902915325980)) (node (lf 118207768879251) (lf 4228309023) (lf 3424537) (lf 864785692898099244)) (node (lf 1351717) (lf 64327403610133) (lf 3244397) (lf 828747552714588168))) (node (node (node (lf 4630618117) (lf 76974940848136) (lf 4630618117) (lf 4630618117)) (lf 1062952877763625100) (lf 1892515) (lf 11677319184)) (node (node (lf 94568470126730) (lf 108863999754296) (lf 94568470126730) (lf 94568470126730)) (lf 4362543159) (lf 16577896691) (lf 92369580261406)) (node (lf 48929945346069) (lf 140750441906360) (lf 3227943) (lf 864786790799114286)) (node (lf 8412526040113556504708) (lf 135804116164759) (lf 3416479) (lf 1044920335097200652))) (node (node (node (lf 1543577607) (lf 78074720927756) (lf 1543577607) (lf 1543577607)) (lf 4362461225) (lf 15638241477) (lf 786448)) (node (node (lf 1140973581) (lf 129756868477016) (lf 1140973581) (lf 1140973581)) (lf 864792845495992488) (lf 16577781975) (lf 864777996316704798)) (node (lf 119309428007049) (lf 1630279) (lf 3506497) (lf 12080218164)) (node (lf 1384489) (lf 5973385241) (lf 878307491996762156) (lf 738675560972320788))) (node (node (node (lf 11208417415) (lf 118756785979406) (lf 11208417415) (lf 11208417415)) (lf 31339638464533) (lf 7986798663) (lf 100065759117336)) (node (node (lf 99516339626131) (lf 1153040262869221412) (lf 99516339626131) (lf 99516339626131)) (lf 4362575925) (lf 3350935) (lf 98967321215016)) (node (lf 990895282651873428) (lf 57730333745161) (lf 3318163) (lf 963875879816708160)) (node (lf 101716168335525) (lf 1810587) (lf 1335380) (lf 14496784472)))) (node (node (node (node (lf 1597575) (lf 891820488761327684) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 193520556802136) (lf 774711497837576208)) (node (node (lf 11476787339) (lf 118758262374436) (lf 11476787339) (lf 11476787339)) (lf 135802102669479) (lf 130307833233580) (lf 98966515908636)) (node (lf 118207768879239) (lf 1581247) (lf 3522845) (lf 11543314476)) (node (lf 88255274414891845003001860) (lf 1761367) (lf 3211631) (lf 1062934733338279944))) (node (node (node (lf 9463472261) (lf 127552476479496) (lf 9463472261) (lf 9463472261)) (lf 7449468943) (lf 1990851) (lf 100062001020944)) (node (node (lf 25840603766799) (lf 12348932152) (lf 25840603766799) (lf 25840603766799)) (lf 31339638497305) (lf 1108019665060905138) (lf 7084324430306089467934)) (node (lf 48929945329673) (lf 1630403) (lf 3211569) (lf 11677564974)) (node (lf 88859811084653856798556166) (lf 1108004270018969750) (lf 1335312) (lf 1107970729880502284))) (node (node (node (lf 2617368583) (lf 107761535320076) (lf 2617368583) (lf 2617368583)) (lf 3020234769) (lf 15906676901) (lf 756688305114120216)) (node (node (lf 10134659219) (lf 17181638744) (lf 10134659219) (lf 10134659219)) (lf 94905178124558540946620442) (lf 7852597337) (lf 10603888670)) (node (lf 972878684850651272) (lf 12027736550504384708614) (lf 3293509) (lf 864791190456238134)) (node (lf 31338833174537) (lf 5973286937) (lf 107213927055404) (lf 972862741596012564))) (node (node (node (lf 22541666230281) (lf 134149948997646) (lf 22541666230281) (lf 22541666230281)) (lf 101716973625493) (lf 16577781959) (lf 83568521445400)) (node (node (lf 6641530511650192507012) (lf 7969885260326791331908) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4094009373) (lf 3178761) (lf 11275075624)) (node (lf 10551960982613777399830) (lf 59928551661581) (lf 3473761) (lf 117653516222536)) (node (lf 128105521160359) (lf 120960373571738) (lf 783709901133381648) (lf 16510050422)))) (node (node (node (node (lf 1335443) (lf 107762542297156) (lf 1335443) (lf 1335443)) (lf 59926403915789) (lf 1892581) (lf 94563100622864)) (node (node (lf 42334217707533) (lf 17181212708) (lf 42334217707533) (lf 42334217707533)) (lf 135801968320663) (lf 201218077835310) (lf 10469605404)) (node (lf 100615985488007) (lf 12819226783) (lf 3178789) (lf 11543412780)) (node (lf 99517145063557) (lf 65426780905495) (lf 3342703) (lf 698140415009931276))) (node (node (node (lf 10000375941) (lf 7969876220142187741192) (lf 10000375941) (lf 10000375941)) (lf 855780147877691534) (lf 7852597349) (lf 105559559241744)) (node (node (lf 10671480971) (lf 134153572876356) (lf 10671480971) (lf 10671480971)) (lf 106115288719541) (lf 134706416615604) (lf 6715398556030482104350)) (node (lf 10330573028832560988168) (lf 46734412161093) (lf 3359031) (lf 7084369478396991160372)) (node (lf 127005338443943) (lf 5973401685) (lf 878296495806578716) (lf 10403037198))) (node (node (node (lf 4765048839) (lf 129751768203276) (lf 4765048839) (lf 4765048839)) (lf 3691421747) (lf 9003074085041038983332) (lf 94568200896536)) (node (node (lf 1220629) (lf 134156257230956) (lf 1220629) (lf 1220629)) (lf 1548443) (lf 1693418338862694456) (lf 6420241649148895789096)) (node (lf 1302683) (lf 57729259987013) (lf 3293511) (lf 117659958689846)) (node (lf 2751766537) (lf 1777816) (lf 107214061273134) (lf 738675561106538518))) (node (node (node (lf 79791760605869320014209030) (lf 107762072190996) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 9002857885867424759972) (lf 7047028777) (lf 83569326850072)) (node (node (lf 30238650343447) (lf 1153040265016705092) (lf 30238650343447) (lf 30238650343447)) (lf 12685058221) (lf 3326217) (lf 95669054717996)) (node (lf 104464276209814) (lf 1630351) (lf 3162467) (lf 117654187327572)) (node (lf 128105521160329) (lf 6510321693) (lf 83568521052176) (lf 882795697320525860))))) (node (node (node (node (node (lf 1138821) (lf 1107975678689460260) (lf 1138821) (lf 1138821)) (lf 1044936279962452104) (lf 6510338079) (lf 774706000279355408)) (node (node (lf 92368171745412) (lf 101165136543766) (lf 92368171745412) (lf 92368171745412)) (lf 1499191) (lf 15906726059) (lf 7895918118056491204636)) (node (node (lf 84023517546404981246148614) (lf 140751984771160) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 4362592303) (lf 3277077) (lf 7084369473998944649260)) (node (lf 1368227) (lf 1089988771729391762) (lf 3342697) (lf 10402988040))) (node (node (node (lf 2483101701) (lf 1062977065811017832) (lf 2483101701) (lf 2483101701)) (lf 1062944631225090188) (lf 1925351) (lf 95662343831568)) (node (node (lf 774704907278172292) (lf 134151559610406) (lf 774704907278172292) (lf 774704907278172292)) (lf 35737953558581) (lf 2105577) (lf 6420223629252828135454)) (node (lf 1253401) (lf 106115624304824) (lf 3326245) (lf 7084369475098456277038)) (node (lf 8412526040113757855906) (lf 119311441649815) (lf 3506553) (lf 882790748511567884))) (node (node (node (lf 13221798021) (lf 1153030365385375752) (lf 13221798021) (lf 13221798021)) (lf 3154485289) (lf 7852564549) (lf 6443139088)) (node (node (lf 11745353871) (lf 135253218738246) (lf 11745353871) (lf 11745353871)) (lf 106115288703129) (lf 7986667575) (lf 98966650126366)) (node (lf 101715094446217) (lf 13222035588) (lf 3375425) (lf 864790090944610356)) (node (lf 8486285992611741450374) (lf 53332287332425) (lf 878297596391964716) (lf 1044920335231418382))) (node (node (node (lf 10134610055) (lf 101164599672846) (lf 10134610055) (lf 10134610055)) (lf 16308953267) (lf 7986864231) (lf 7084360455804573614104)) (node (node (lf 46732801187861) (lf 135256305746036) (lf 46732801187861) (lf 46732801187861)) (lf 1466523) (lf 2105537) (lf 783718699776720936)) (node (lf 10478164998020038606860) (lf 57730333745221) (lf 3539285) (lf 12885524544)) (node (lf 7046897705) (lf 680011) (lf 1597512) (lf 11141341222)))) (node (node (node (node (lf 1138823) (lf 91269867880486) (lf 1138823) (lf 1138823)) (lf 11745452171) (lf 1585320401457348696) (lf 86867055984656)) (node (node (lf 1138699) (lf 135249997512726) (lf 1138699) (lf 1138699)) (lf 93696104730989123407855654) (lf 13429720636300764741676) (lf 7895981168451274506268)) (node (lf 100615985504407) (lf 4228243487) (lf 3375389) (lf 105564659515436)) (node (lf 88253503491431971867082756) (lf 64327135043605) (lf 3309933) (lf 882790748243132424))) (node (node (node (lf 2483200005) (lf 91268592222216) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 1990891) (lf 864790088797028368)) (node (node (lf 94568470126724) (lf 118759604551736) (lf 94568470126724) (lf 94568470126724)) (lf 3825655833) (lf 16443662515) (lf 6420241643651337650206)) (node (lf 31337759301641) (lf 565315) (lf 3309863) (lf 864786792409727022)) (node (lf 1368103) (lf 135804116066455) (lf 3383707) (lf 1062934733606715404))) (node (node (node (lf 2617319431) (lf 90169349013516) (lf 2617319431) (lf 2617319431)) (lf 3154452497) (lf 15638241445) (lf 711652309645639704)) (node (node (lf 1140973577) (lf 14496415832) (lf 1140973577) (lf 1140973577)) (lf 864792845495992472) (lf 16577781943) (lf 105563719991326)) (node (lf 828746454143238280) (lf 12027664485213765386246) (lf 3522881) (lf 12080283700)) (node (lf 2751782949) (lf 6510288969) (lf 107213927022636) (lf 747682760227078164))) (node (node (node (lf 13355901063) (lf 127552879132686) (lf 13355901063) (lf 13355901063)) (lf 64325255864357) (lf 6912794663) (lf 864774696976515096)) (node (node (lf 86321931657349) (lf 8560118003799113007142) (lf 86321931657349) (lf 86321931657349)) (lf 4362575917) (lf 3449251) (lf 105564391079976)) (node (lf 990895282651873420) (lf 12101532535098123534344) (lf 3375457) (lf 117660629778496)) (node (lf 92919941079177) (lf 1728715) (lf 1335392) (lf 15570526312)))) (node (node (node (node (lf 1204363) (lf 972885282054144068) (lf 1204363) (lf 1204363)) (lf 3020201997) (lf 876647) (lf 783718697226534928)) (node (node (lf 7453250302387237781643) (lf 127554355527716) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 135802102669463) (lf 201218077835366) (lf 864776896805077020)) (node (lf 118209782161559) (lf 12819292335) (lf 3359007) (lf 94563637755948)) (node (lf 88255274414894044026257412) (lf 65426915254343) (lf 3244399) (lf 85221278859272))) (node (node (node (lf 10000343173) (lf 134149546344456) (lf 10000343173) (lf 10000343173)) (lf 25841409253391) (lf 1990819) (lf 12214255632)) (node (node (lf 81604190059559036492267526) (lf 134152767569976) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 3825639449) (lf 2007157) (lf 774706002158518302)) (node (lf 48932092846101) (lf 1663171) (lf 3244337) (lf 11677630510)) (node (lf 88859811120682653817520134) (lf 1108003719927611542) (lf 878294296514854936) (lf 140747891376140))) (node (node (node (lf 4764852231) (lf 108861046964236) (lf 4764852231) (lf 4764852231)) (lf 4362444817) (lf 16443547845) (lf 6715389545532692463640)) (node (node (lf 12013723795) (lf 15570157672) (lf 12013723795) (lf 12013723795)) (lf 1564861) (lf 7852597305) (lf 963857188119035934)) (node (lf 237595) (lf 14430036103) (lf 3342661) (lf 105565330604086)) (node (lf 57728185999399) (lf 1777878) (lf 11544059948) (lf 1044920335634071572))) (node (node (node (lf 79790579942186610048679940) (lf 135249460641806) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 134702591025317) (lf 16577781927) (lf 963853888912949272)) (node (node (lf 702645114753925252) (lf 8560181070686570725444) (lf 702645114753925252) (lf 702645114753925252)) (lf 12953559221) (lf 3211529) (lf 7084333445201925619756)) (node (lf 10551960982613777399822) (lf 12249052438445024641036) (lf 3490145) (lf 6443139144)) (node (lf 128104447402121) (lf 1810525) (lf 819738698689216528) (lf 2097307)))) (node (node (node (node (lf 7158066364012550996100) (lf 1107993270875504708) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 95119232770189) (lf 1925349) (lf 963864884028997648)) (node (node (lf 42334217805837) (lf 101166210285606) (lf 42334217805837) (lf 42334217805837)) (lf 7010591510958326464662) (lf 201218077802542) (lf 10469670940)) (node (lf 118208171532423) (lf 1564847) (lf 3195173) (lf 117659287601196)) (node (lf 125906229469349) (lf 103367511432038939215151126) (lf 3482023) (lf 10403020812))) (node (node (node (lf 11074117765) (lf 8560172030501967134728) (lf 11074117765) (lf 11074117765)) (lf 104465350082726) (lf 7047258181) (lf 12885426192)) (node (node (lf 11745222795) (lf 135253084520516) (lf 11745222795) (lf 11745222795)) (lf 101717107974313) (lf 16443654324) (lf 7084333437505344225310)) (node (lf 84122774184073) (lf 97926681079912863791333380) (lf 3424567) (lf 819754093060210740)) (node (lf 100616656707719) (lf 48934106603545) (lf 878297595318222876) (lf 738675560569667598))) (node (node (node (lf 9597689991) (lf 9396142092) (lf 9597689991) (lf 9597689991)) (lf 12282405043) (lf 1892455) (lf 6715398552731947221016)) (node (node (lf 29139004465171) (lf 135255768875116) (lf 29139004465171) (lf 29139004465171)) (lf 1564851) (lf 1693418338057388088) (lf 774711499716657192)) (node (lf 1269907) (lf 40136939708425) (lf 3342663) (lf 12214599734)) (node (lf 7046766629) (lf 778333) (lf 11678277678) (lf 882790749182656534))) (node (node (node (lf 79791760605869320014209028) (lf 118757188632596) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 9002857885867424759956) (lf 13282128667113555558440) (lf 963853889584152600)) (node (node (lf 47830836387863) (lf 8560262136579375169606) (lf 47830836387863) (lf 47830836387863)) (lf 12685058205) (lf 3195149) (lf 6715425585324827770924)) (node (lf 104464276209806) (lf 13557612686) (lf 3178857) (lf 786516)) (node (lf 828755251310133384) (lf 6241820701) (lf 10200743952) (lf 891802896575283236))))))
set_option maxRecDepth 524288 in
private def p15271 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x55c0b34343865e0d0a2b6c2a7123505d60ac817482e705640b941b1830606c21a9c33106a506d60c181b48367060c0d9435586620d522a8c367134114562a885148ac715e42bb455d8ada15722b0c59f0ac114f62d6856289ff16bc29e44e98b5613fa001c5a909d2000a142c14d0509072e0c381ca832711140c9495380ba25fa0f0c1e112c524c6199895c86270c4c498452780de149a4a2c06912a5036e0af80da8427062410941c7830e071a0b5c15b02d506b60c281ac835706140d541a7830a069a0d4c185035107160c381c4868f0ccc1a34359866a0d62134c18b04d10e1e19c838682f705740bd417982ba05e2036c06d1289270623a89c092b301b44ac493b80e224ea4a4c333129108b617282e10541089e11382db0459268601889a092e3074c4b849cd88a60d22492c317124903e613580f88a8b018c0f984fc8a63151429849cb83ce11fa4b8c183046625c24a2c187053a25124d4c9a908fd13f60c384fc8acb16b42b249a1865e10fc4d04341865e0d020dbc183036d272606580788b4b01b40c3829d0b49271e05f801e934f060c4d349c588ca26c24dbc43f08c211fa03ec4ad08ae01f227ec477136d13ae27e84eb08fd26ee27584fc828f051c4dd49c392ee01da4e0c33500de0ebc1ac45a1830611ac11c8485136a06da2c5c5ab0b1514062d485008b2f16842cb49ab8436110c1ba89aa937f14a412d49bd829226ee01b8088936b126c29885450b39150e22689b485ab16bc2a182d49367049c1ed4329862a139c19449b1830607444d9434f86620d3a4bcc149006e0212488c315122114ce02e853312f121fe0c3887e8a6726c4298434b86660d2a294c5330a5101fe23981f700fd14262d4850886930ccc020834893571214247446d81a6041a145c331051611b44bc89ab0ab9255619a847112a91306234849a853701441a8429985320a6c17541c9830e072203fc44d090501f613c84c0800301f4000807e937308cc24d49b7852a07224dac3331369269601489a4936b01141a54979830611bc0db495988e62562097c183025e0a244bc807c936708c40da49b18a8a157c4bf49af864205f24d6c5530ab526ae2b6852e9353225c2bf49a7846606d2217c42f09752696197844707120d024b5c33512d5268e2568457087126861c58340933f115c4b64939851624e2236c46d073a0d4a27dc56d09f5267601a898e9337112c24149638302258a49cc18312710b1e18a82c6933304940048084932f14b4282c5a10a0926560048005024124e62328059036d0a160fe808a85030a1416c828090ff01c449c487b863e138a261c2ed05de1c1209ac4c310f604d445744c3826604e443f44bf8986108425f499389721daa4c8c0bd003d072e18c831d0395161e18b829e89d715142c3421d89d615fa0c9c181005608740c94093812603224c7c093015503660ae80d907e926360c385a588ee072a29fc5a50a7d2466199891893170894116820b015105fe18e817e82df056c0b74989812602a24c3c16102b602a24c2c1890416007a4b7c05112dd260e48882cb01e91566189832689d713ac2ac83509303004c21c497f88de0d461988350868b0ccc1a2497d866201741a9497b84be0baa111c2dd05d2088a4bcc1b712ef15f427a49758c6212e4324497380f2147e28f85ab09ed14de2d0853692e311fc0da857d0afd14ce2d4853292df0cc41a880790ab216a427a496d866625ae01d834a895f12bc25d45a385e20c92277c4ef0b450cfe197833e92d3147444bc5a90ab1224e44988a3039e225a449c1df03a6224a4b3c18103252596030808492c709b4220802f032925861048095019102be19084e2815b02b400380ae821f0c64087495f82b20c3407e8174873f15dc2bc854c82fb05740be432d862a138a195c39f0ad6146216bc1850072116413b81f90355023619682d70655022e04680050115257602283468a1b1694286495b863e13924acc187052607d40e449578882064a293c3350a4d25561d2835892a7025411d80c892a3099c175494f86660614023801e8b2716a42c9494d8f920fd24a5c9410b01252622d8047069115562b68554928316ac28f4527874e0d62276c4ed0a4d025e0b080968a370df412144f18a361044278857a8a2f250428b4947839611dc272494588ee07224a1c1870395035e06b8120928316bc2b7493f8412090a49ec4c9099a10e20bfc15d018e05fa49dc18708f2072a2ccc4e70ee1141e2cc85068b1b16842c645538b56154a49cc479039115a62d78568926f14442b8456b89de15aa49ac5550ada149229dc53b0b4a144a26cc209047d135626c84d509ae22ba26cc8b109b2232a499c8b711a2136c46c493185f20c9a163c2c7121d24be0c4818b05d524b6104822892370c1448d492b8a9214462d685108e2b0bbc38a40d981b205f2494c3bd07020e4a493c381073d249612f892092470bc434d492184120bf4175491f85fe2476078816c89e713cc2b4839e8e530c1c182872892370974148410f82ba043c0be491988ae0d2a2bec5a90a51153e278854e883713ac2be841a922f05740bf49158a8e244e2d7851692230b14487c2f7064d243617e8224884f10bc213815d02fa044408784d282db056c0b6490b82ae0ff41788164882b0564203830902e9104e20a83df0825242624482e907e9) (q (ReplayFast.packedGroup 6 0x14dc4d585b101921f0a2d8c235019a096a2d5c03b02c205743fe83750df208d406487be854700ec15187fd06ea16aa151c1cd0076077c0e785ab06ea206415188088b5716ac37c452981061f64071865a81ef03dc3f942a388e6071a07bc16102be253c04f803905ba0ba41148485054614a43d38783088603dc3d181c708be11cc3d681e9146503de0e880f68a53086c29483750df21b842d5c24f0c3914a610d878f0a5220240e3847908e6205440c836503d21b7a294c23303a21b72151c043007205840af894f004207340ce85b1043616f43c787d301a20a8c404823308d6013c12d852903690a8e0e6816102be253c0f681f1102220640998461054616ac4dd89f285470b8c173836506da205440b893b123611e429383a5054516f610d815b06ea110c4d586f90d1a1c042c782330aaa0cfc1a180e70f9e1e140f8836b0fad16c60e68485007205840af894f0f4e1e0c22180f70f4607c43d68461146503de119846b009e26d40da409f85ba0ba4114815f05c605842d88185031a253c51c801f066a16f404f821b01ee1ec43d387a90f46171c11f82330f5a07ec3c1835f0bb5027e19a82e902b60b8c3d7882b103620842e2823f101a08cc2ee809f0b7d1716234802d039a07bc0f88795104e03441af805100f226ec4ab45bd8fe20b74174822902c2057c2d88185003e063417180f7047e17122d8c2dd05d208a40af82e302c2200c2e98a3d047e061c00f85b10b7a173c3d684a70f6d16f619983750fd116c6401815b0b7a16c43d74a3d900617162e28a3d07e6057c0b08a3b030e007c51fc33506fd28f60b0815d019128d611a80c90f31200e4018a350f5d200e10b821b100528ee51d82350462203a51dc3f307da0fc43e08233129928e60af816103520614211801e8bab0c2419245d382be05842e985d5003d1e2e51c81cf03ba1e2a51cc7f903a21e2251bc1df13b327640b240f788460cd4199815b01ee086c2ea85bd0b63026c2d840f782be056c3d387a90f42110c0d481cd03da07bc0f887a50f061eb4014836b00a2118c23f858509f601ec093813301ee1e6a2e7c2dd05d208a43d7815f02c21ec42e381870b9e007c0e681df084606a43d045c78f621ebc21d82dd05d208a40af82e302c21e8c11f82330b8a08643d08185129e007c3d383350f5201741ae85ac8b8b057c0b085c70b8a007a2e7c4610876057c0b08187003e0ccc19a87a70f520d7423f857f112e0a6c2e78a3584321e8214dc18702be058414d81cd03d21e0c01c801f084606a214dc16102be253c3d38461030e28cc00f833508461ea40d4835d03de0a6c3c14a3382c2057c4a787a7004200e402187830f360dac4b1847f071e16143d984fb08b228cc09987a503da069a519c07b13ee01443cc8a3186fa1ea22e7c3350f520d742e74a2f81fe05ca0d3c277034d28b604f8166945706e4161820486730ce419a83b08a7f14fc2a54a2987fa280a08dc11b023e007a513c3dd076928961078242944704440be4a21926e104250fc1770a2f145c207409985ea02640b34a1d8372090250dc381077e0e4a50cc0f1050109161ab837e84830914170824094270bfc509473f85660ab439f422d837208b411f4a058566281250bc0391341285607583838706036a04bc373012d284e078816a8ceb0f2433a4a1187f20f242054a0f87920e4a506c1c10b0d282e24984910871169e2b185a69413114c1a5456d89fe131c2b641bf837e0a7a28cc53f0a31159e18f823f00d2090a28ac5150acd281e0cc827c940b12e426e49ff8102081a0fcc1f913fd280e070815694030404148408d859602324ffc039011127f618882bd121d27ee0dc823c93f3112401549f78096033c03b49f588de06d24b9c02701a225cc4f549f381a20002223c38f088d27c622d834893df00fc0d449ed84da063a07cc44901f127ae220802a93d300a403d49e7888211844ec802a9393008c02589c893cb0e9c48d44eb89d601e21d0c3a107e9269e0208346843f087c1754579889a0d2224fc46b134d12762358578882f127420b849e8dd709b437549e388e6120a4f0c479038d14ce02a8532805700ac10b896693bf00c413681948a6702440668532835711640d549dd84be0c5c15149db80c2050404449d99282160423f496b889a25aa2abc0330892275c136855709da06524ebc38b068127564a9851c926b077c1b3844912ce24d41a049d38392071c0d58925035103e601980f90329076623281d90369274600f811901910e161c284b301b5273e12f827a8423084421c464587820f2432249cb86360baa4e2c5111215254e44b8952888f111c1a046ab8caa1bc407f86aa936310fc2d649ad846206d24a3c25f04f914ce118894685130a2429949a384c2036a4d0c063010d26664d68352932f00ec4bfc44d069525c63ff83f492c7255c21f80310b02154c1a0467787820f4c33b495d80aa08c423281b492af10fc23f455f8abe254a1edc14307b5251e05c89970369157e2af8531036924ce1908916923711e41ac45a180aa16822d7c067133104be0ea812e8b5b11944b845ab8876272a2d4c187128d135626a89328b3f012c4e24579809e26c22bbc33313450a2e02e828a82cb06044ab415782ae05920b8c15902e105de0ac8176832306040c841978302065a0c7c181031d06560c0819482cf) (ReplayFast.packedGroup 6 0x146c27a84fb0afa161405b859f093a20a205bc80b101e26dc4044043883225241db8525016e0dac25588090fbe010c2cf87d30a5e13ec0ed40b78a4a0edc3d687e11016117c40c809106d202da292c7c706d61f0a05bc0b7104a13d402181db0fad146e4e4879e891f027c0358071083228ec171809f00d60ba4038823d08da185a20cc7f1039a128c20c848f0a36140404f8071039a128c20c851b0a02027c24780690765140601f8500883310643c3451b8fca078c3f7450188aa08840d444198a02073420c80868a03017c03283b289d7001420cc035013d0b760208986836b0ba416e815b02c202a4056803f044906c61af8350830700d4043410382be05840c38071003d02de0c185010afa06d40d880b70832040c00144c1922a0c9225ac09f000a1fbc1b5836514122052255c36b06da205a24dc07113c1123e0e881e910150a6e151825b8536096a239c233137e127a236c09f0f3e033406887bd00be1e1a04fc09f094a1fda229c45312d9069e0d387e888cf1eb410b8800889f113c3d3445f8f8e08c4405444f842e1ff2226c2e905c605840ae823f019107960f289ec83ff0b240ff41398faa04e43e8441b80f225dc24f40f5809e270c24f404382be056c0218275029603d21dbc02300521e9a1d9c3f306fd0e7601380230f410e3e229834486a71f243ec87e30b3e034c094880f020e0a1c4a14343809601343e285270f750cc60f887de85cf01742d642a383be27aa138c05106a507c60af815d074e048a0f6c44d13c5079628f8076813f027c3f841db809a04a403b41a78fd60d743f740f780a210ec0f4836508c613aa04fc09f0016003416e82e904520fcc17183ed05ce0fc448480f7047e07b40e681db03ba07a40f2827103e2201441481a7102509c617383f10f421eb43d281a7889e11cc27e81a683e30fb41f9809f07e2242417482e301ee08fc0f681cd03b607740f481e503e2090c010800b001a0b7411480d104e20a8c1ba846c8547086c30e427184e2206422189ab06ea0d7c2c78555067d09c623483310436121423982710ff62044227844313560dd421c85890ba212ac20d427188e60b9c1f8895909fa09c422781a78872069c25a4271869a0fc41db87fd0fba201c1ba839d0e3107c6005800d05ce0fc4023880106861fea0edc1ed039a0ba417180f7047e0fb41f983f11212027c005800d05ce09c4151833b03e2077c0ed87930f1a0d0e239844d09fa10e44cd84b4854709c43c180f70fe61214117878f135616242c984c10a4909c604f8039100600ec16e82e904520b8c07b823f03da1fcc0ad83f104e207c43d381df03b62064408854512b20a1440f87df102e0ecc1cd868f0e32026c30f427185d20b8c07b809f0072200c1f683f3006e12140f6823f045e008416e822907e209c43d089ab0b12164c24d84690a3625c2138c1cd05ba0b9c0ef81db05460dd43d6879b08e6266c3d98283071e09c438142a3888612140ad868d091e16242c785910b261554276849b0686065c22f846701ce07243e882950fb507b607b809f004207b415181f1043211144b3851d0b2614a43cb803b103914a611782e905c6121424d84690a4a00ec28d88148a4b0ba4171851b0f210a8e16e82e9045208bc17182430546149424285290f0626ac2c4851b0b2613043c8452980721f92292c79700722012151c4430042056c10c89670a3a148429285930b1a155415187b10f2e0dd401b868d0dc214a41a142a3890a126c4d5846914610a6e4a0853483e307c4023803b0f1107c63c780390ff907b617482e301ee08fc121822f013e00840f68803054611144b3851d0a42164c29b825b05d20b8c11780d10f62146c242849b08d21ea20f6c2e905c603dc11f8243045e027c16e822902be05844a781ed01a21ec414d851b090a1ea4234805109360d442ae859a83db010c0b0815f129e08bc010815d0b7a07b40f8829b0436096c29a85390b1613ec4d580770fa6049c09481330fbe20442dfc29313290a6e3d3835f146107c60b0815f129e01e427b84f509f2154c44b853704b6086c3d3879b0886111c3d9829b0f5a07c4239899a83db1ec440e821b06ea1b840ce81b903da1c0438482a9102516f60b0815f129e014451885bd06fa208a2dec21b04b614d42c589ab08db0df440a42a380420fcc1f683f110061e8440280d104b614d429c858b09f626ac3fe80450f9a071c1518076838f057c0ae8127026604a43fd87dd0526048207bc0f7038e1f92151c05106fa25c20e3c2a301ee11b40e6878b03ba077c0e384730f2511b623680f70fe6200c0c985210a6e16c40b0815d01921ef22d5c407143d11b615182dd05d208a404f80f70fe6200c1f683f307e2242401087a10f0611140ee89670a3a15f42d5846d0f46013c24f446d890a1e84222802103ba259c4a085810a4a13ec28e85090302002c006846d0f5a11cc0fa89430f4a16f43d3832f0b7e106c2558481087116fe23384690f6a1ea44aa837d0f561e6409c89f68b7b1e943d081810016003416e82e7008a11343cd827b087209b425585cb0836119c26587b488db118423f836b06ca0db43d387a90f5601144f2891b12761e6c3ce8395050e0134094846c8b570b74174822902c2057451a86dc85471e7c04f803b05ba0ba411480f70fe6200c0b0815d054616ac0c985210b1a))) (q (q (ReplayFast.packedGroup 6 0xc4e17e81a101e609ea145c61f05161dc418982c509f9187e145877106260b1430f45d180ce2582189c5d105161dc4189861f8dea093c39d4617801204922f7c1c3047d174614589110ee1164e031898c837f04740df444d892611321dfc3bf124d124618d85d08517096417e8593041217bc2f886f50332089424584930922000418f828a8c030c1415583248bbb0c8429345db84c2035413d45d385ca0a0a2e8c4d109c9173e18c817d052e13922e5c199044d171e084855e89db13b42ce45c5833a09ea2dfc31f047e11dc24745bd898a256a2cfc2570e41164e128873a89fb08242b3831f09fa256a2c8c05f00ce054227ec4fd09b1163e10682ea8b1b017c0434589807e02aa2afc0c3132115560cc82008aa30c3c0bb4545818a271a0afc15f04c2248205dc0c101750e1617f826101da09fc1c284ba88bf02d4187845e8a73024c002898e8a6b12ec13f452f81da03cc00f4529896e1372293c5a900d2245a174c2e505b60ba410840bb8176007a292c337147d146e18f80c7127d14061b8848889ef1c34125872e88db133c23643ab847e1404121416f92b60fd423a84b10756134a0b6c16d09ee05ba108c92f04220baa284c25104ae1bea280c069039113de01e80aa89eb01a410144eb863e24fa25ac26305d51086210841d09a508ae1158282895713044af449d80be05ea24cc0950425123e19084e488db132c21c4467852e05f222fc40902ed115618c82ea84570b94115444f85fe05b2226c2fd0346111e104822480f70d7403d443d87f2283a20dc0331269076620281d8836301440d84419881228ba1f9c2f314050fc617e8a0687db00bc4f643b783be279a1d9c03113ad0e761e7867685eb01544d642e385ea0b8a1a9c06503050d0e02e89f486770da44d243318062111a196c1d312b9041e2348235020d0cae038891a85c7100451642dd87fa0bcc1e9840f126e28a2149c1b90b0d04e6200813882f30c740638178851708e421c8263124108e60de84d88447139c196422181fa105210ec40507fa103a0f8c32b02e9076e20480ff02e907661dd892683970c5c4fd41a785ca0b640cc8224832b01a44c6416589e205da09cc09b02cd04a61e4876080f700a421f8463025201ec27b84f50aa6225c1a083bd04e104a62318029087e0f341e289990681041e24284988207072c0be40f9809e076207ac94101f1037e03080d5027e0492024c15f02c2012203ec43f06ce16b2000c0df000201942758987013d010e0428087029a0802000c0010f0e13ac02187f105d20b8c229898700fa027c031805f047a03d402f87bc81eb018c0d387e70462189a03cc05d00f1037e0008786816f00cc224896680fb261c2364015802a260203cc46f0abd0006000804389461fc2010c44913bd000620c87f105d2056c1718043000227343f7836506d612ac40a8987000a008401e803f0fa61ff440e837d048611043e1804b019e08d4300807900ee03d427b84f5101225042848479123624ec0ca8527072a0a1c06f81070fbd01e60938129066101260c2803f003d00063f7804300e61fc40248335000200840148027004a040c4e6807c8003010c0248001066a106403c8103008200f401f8165019e0df43e140798086000409c84190fe22734404844d009e1f0c0678079147602da000c043000204e600289868003000421f833b009210642268a3b0272012c05b81c7819e01e205bc4f509f615f42c281d9016d04e63e08139009e16b2000c049066a010c081803d0002033c0e3837d0f71071e19a8103007e11e4038843f0832033c09c81db08c216042c28963128213ec1c581c700f60df41a140018086012419a8103007e00f421f8419000207c44db87d883e3106402483350206010c01e803f087e00040f884f709ea154c2be85090aa20cd4081803f007a01cc17482e3043a090c24d893b040e0a4c23c834300e226dc1a983951235087605881da83e30cd4081803d007e10fc00080790096076e4db813987e60fb41f8837d12990006002815d0b0216142a9894109f60d0403c8001009a049c0e387cb0b7e07c409c41c7825e071a0b2c15d0ffa1f4c220881d08c211fc2c08585128213ec0f0800103b6204409385bf0fbd04be072819480fb1ff43e984550a0208840d6827504090126021841902b60124028846300fa261c0568021007e0854402816512d20d4203ec4630832056c03e8987015a0084020803f042a1ff422089d880fb118c0288419043a26da024c41902b6208c4c382dd015a008401f8815042a1ffc4db894b02c9010e20c87f1013e11b400280490086088c03484b500fa1e8c011807909f6161450480b680fb106404f822300d21fc402184b50516019c024846d08ca0e741db8023004a1ea43ce82390f621e6c173812f087a1e9403e87b2873b027c024846d083201e427a857d03b208cc20c846508da25bc411428b813e012423687ad101620a4011841a84731eb43ce87a30f6a0d9414542238766010e039809f00e2010c10182e300d60ba411e8049000a10643f88a090446202c3fc87a304722022111c09f0092088c41488050f62207411cc36b12e5088e1ce8223013e0124236849f0a5e13ec03c852504721b74227836b08cd010e04f806b00e201bc024846d00e6123c10289490832010c22f87c90f8e1f044d887c288bf) (ReplayFast.packedGroup 6 0xc6c12f82eb0922139409183d9099e132c49780bd04220a5c15f8295124a163c4b0801300d6068c14189190896087a091c25f05fe03c416080bc80cf044418d84e509960bfc0ad892f04be0bac248806107b208440768067023a031411d8333066a048c2538587057e09d4449817b07a616da033c31b09ca132c248806102b60bfc12f82eb125e044410880ed07b202541098431083e007c033806b00d20d2c14f82bf04ea129c10fc39d02f5084612f82ff017a0a5c15f81a90846107c24c811d01b60fa422741a98352187a088c00501e604440eb83eb089d075e18d84e5099e12441ac837e8223124417f831b09ca097c07980bd05820e7408841a5879219ba088c49105fe0c6c272825f01e602f416083d9052a0afc14b84cb001a133c0ad8061022208440d2816b05060104225837d02f7222c45d88cb1126230c1ae86aa822300140eb40c3880e0c2450f406180c224ca05ec27f095a05c2030c061017a05ec0888321091e0bfc0ad892f0502030c16a821f0abe049421a8423075209ca10fc2ff02b60984076821f0bb50b5616a838306730f7419c42d588420e1416a855e82230c8424782ff02b624bc14083210a36149c27382d1033204420bdc0bd00c20bfc0ad8321125e123c248825f021e132c0bd82eb01860f642e7817101da261421182738976129c26a411b84a2096432940bd8cee01860bf811b05fe056c190892f091e018412f82eb04e605ec23380bc82f7123c292817a817b02f424c8431083e157c08c838484e7097c24784cb04e60afc1c8c3e70c29018608d82ff02b60c84497848f00c20a9403c8391050313f40be4079857601e415685f680f30ab432b824b0cbd018619089170642149c08d8079131e284c140806108e218b42fc84a704090a0650983210a4e139c16882810223018408843838abe09841c1428185fe1a3a03cc3210236123c26280f300f20e4423885ff0c5a0c1c23a83250a9613bc2fc819d050212dc1e984dc88eb0bbc311447187ce046a1c8c2ff1446284c1c88421095e00f203cc32100f205f2213c481094210e425d83710ba612221f3c251051b095c37e407981e60c8429382ff09ce05ac4ce8041007e01e41688111894e080a03cc3210a4e046c24782ff02b6288c21381110592051424c84b509a611c423a889300f20f041e786f080f3228441988c3117609441af807882f705ec08c837313820dfa139c2ff01e605c61f38534826b13742d384128237185c17f815b064224bc24784e7126605fc0be868d017a16cc08d89d104be132c14b80f307ce05c43cc411b8b660a342d2823704e60ea4253811b055e04d22d9c5d90b9a092c2d9413585fe03cc0b5899d007e080c16881351061185e247832105fe056c273810f02fe288c5098427126610844c78499096a12ec1c882c90589044617f8321126602f40be848f02fe056c4978111084e13f42108213096a12ec1c882c90c2b18b42fcc249049a185227ec11109fa0b5621a842b09a50b1631f86ef04aa093c37b428d8cb2198412585f884e70bfc092861701da05aa11bc7270c66092c38341718862107c16289d082b30c3c0ac817083ab12e41394171922613fc16a8171046e0a32052c4bf11d200563cd87508027004c00a84388037017c0eb8084802300440ea4017814a03bc0b54011802e00440644015802a006c0644269896609a2204c30d08111e1606282408217042c3c2453f81ca286a147c25d060a19f429f828e8f3b066c100427385e609cc3bb40138032004c064479b89721dfa3ccc46d09c91e5e153867c8e1b1e5c38687468f2f0acc15487548543099c150479583720c5c26c4793830a061c100427381ce09ca3c8c03501511e3e268895a8f1b0ef4502470d855a1d020e5c70d03951c86273887a8e1b0b9414945098a121c82289c70d0a251e2e15983248f0b0994149477785e60ffc07381568cfb0c1419245198412127426c4409820a1024148851902e914ee22584bc84e714ec13941ab807e06aa01ec03f007a09ea30bc67d0c2e02aa381c2eb0506083c0ce80aa8cfb003c00280aa8cf30d7403c43d585fe0f52162c4bb07210a2e1458721058a142612b8770858b0a2c38182c50f090f56078850914250f3633c83d5079a1dda33cc67d079619e23c4c99512c91c0e381831f121d1e1e0638240870703b41c147858e42095437a478388ee134a3bec189030e08fa08ec5450ef9046608e8119003d1df61208a250382007a3b0c3eb06e605b2397c3cd0ef9018603080848e33131c50045c585fe03cc2e2470d8a1a04ea29ec4b701ba286a284c3e713de09ea1f3c27b08b209fa1c8c2ff01e60a0401f816a86ef14f42b2837707ce0e420dfc319037d115612f845489ef142427b47098402081c03189428e070a2c111870904a21c0a384c22305161424397470384961c320eac067024107460ea81d110611bee49583248df3131c1c081f1881207c2071c3ff01c51b7604980051311038e07181568227044c50641d183d2074447745019416140421c468f84ea05aa24ec95b08ee0eaa030c06109391a360be8067122d19de17e80f3014a05aa10fc21f02d5171e17e85c688e311c4272465b92c2024c1144627806a021230fc4bb0505171e0d1844b04f9075e00380c883ab171c0eb81d51069171e45181eb105d13f60be85c7122d)) (q (ReplayFast.packedGroup 6 0x6640d842619186233446788cb035211a42428949092e22ec2cb835d0b0626da0a9c4e7000e100c1bd80d9016201ac0a983b907ae1244108831f12b6031428c8245015a093e04f83f482a7001c201837b01b20df405884a7094a09ac0a981a902460bf411381b1844a082436e41a9918623344678895119611a422284850432077c24b819189da06420a9c4e7000e100c1bd80d906fa02c403584a7094a25240d481b10246041c17e81a1015626240af82290ba2054a0d8c8c31066233446788cb117611a41b281b1087607a44d440d982ba0c84247817d07ea036425883ad070d092e03382510492188a122c3a307ad08e617882ef0d2108ae248832a83ff101c28b8174835300e42c641a584be272a0b8c9a3003d054e0a8827502a505b61e983cf0ca9011617e8041008a08aa049c1a90125053e248831b06b2133c2724129834a053c094415584a21ba2094c0c30251053e061825902d9018631482490c39015e1fd86d2801f0fec3b34007800e01ac007806105fe139c02b80f1142624741f5837f069a129c0b8893b03fe092c1a98245047205540a783a707ad091612281068473104c10885750472158410f86e50c4a1cb4067847d06dd092e1648554848b08e42aa80da84730b2406d41ff85fe003c003805701e224741f5837f02e2018427381ff0236048c0838013016a019a0b8c24102e20b2443f41ff85fe24741f5837f01e201ac0ff82c902e224ec11b8079043e1cc211bc1a900ce084c10fc235046222920ffc87f0482075e1c882c482e30c7c4ad823704850476128825907921b9a08dc3c90c91036e06d8251043d036e31682590dd1024e35a86bf0496183203cc2130239019e146862c80af001c035800f00c2139c02b817b02be101c03384eb0cee12942538411073a0d1c2b78913082a03ec03c80930332069c38483f101af10a420e84ba812705ec1e9811b079217f203cc6770a4a0bfc1688199034e08941708189041a139426684c90872117413c844f07d20fac06d82451309019e0af8309080e01ac29282ff0ec210441ce857b048a153c03382a500f20c7c4ad877d144a090c264852f05ca05c2033c06703ae0c9202bc007001e024c2758677094a129c1ee8347119a232c467886d1176121423084970b3a166c298855d065a228449d88c300ae0d741a84093800e149400782ff02b61d841bf83dd094a129c46788cd119621b4209848508c215cc24b84ef0b3a14c419688a1030e24ec038887f06560c7c4ad8a25048614bc26284c905ca05ac0b88703054a14a2003c00709ce041c06b4007800e003c030815b01ae0ee411c80f1142616440ff80928473035c03580b100c202ac0afc3d30792193a06bc06b000e003c030815b09ce035c509815f03ff0c7c28c8921089a0664127415f8162024c02f806903fe084206bc0070cee003c03082ff02b6098418f895b0a3224840af82090efa031411c8545096a035c19c84d284c301ac00380b1001e018417f84e7094a129c00d82110cb6066427a425587921b52127c4af0592286211dc5a9040508de17280bc84230844109c2130b55087e126861882230c1c08841ff833207fa109c0c3061e0c3439342118426084412882590d4d084e304860d049a1812108c6bf049e1aa2003c007063e0c0c058800f00c2139c09041d78e2a0f4432e412180d604842d581a9023b08dc08e86be835306a435782510c0d06a612482570c1105961e086d8800f001c05880610247139c0358121820e004c055c40706120592009c12304ae0f24307400789ca0bfc0ad892f0352031405f8007086a075a003c00f05fe056c49784e5035202fc03580b100c2139c253812107ba0f5c0788a13075202ac01a814f007e001c1648945034a224c009416d84ae1a92094c60704a61812090c061001e0bfc0ad892f09ca06a406280bf094e0df40b683e9045e02c420988c3119e232c20b859d0a620844450894508ee0bac2698261076203ec090812901e2001c2a2421183a60d0a0ebc263095a14bc141858902d506a6030837d094a129c29c8a1300360f74461883310b22334465802301a203da0d2c6ef034a16ac186863304aa1c1a0d2c6b504aa18320bdc3d3034905ce260817682d30c3c2d541298ade244c2e0840702e5048e35b83cb0d71047618585ab0c1a092c35a4111860a1af2083c3cf0251001e2728007001a0014064823f093a11dc164819d0106109c103406f8dbe0f2c371406b87f60fe43bc406785de0c9433e82570612182a009c0c30d4a030c12b8604801f004c007852509220c6c272812307b2044426784cb05fe056c497825f05d6019c0768387023a01ac109846d1416068c113816907ea01bc13e85c70aee0de41ce886d119e22ec46688cb11862254457810703ce03d42ca406f84f2129c498845c80d7004c007811105fe056c18d892f0a4a019c076801f09ca124409183d904be0bac1438371090e0dfc038806f094e0a7c13a806a80cf003c29284910636139409183d9099e132c17f815b125e097c1758287017a0afc14a824100ce163c505846d03460a0c225806b91260e7443688cf11421684466400f801e0dcc0eb40678426107c0d4401382b60bfc18d825f09ca048c08884cf09961244030806b01da0e1c03389250b1e004c0d1815b0026124c113816906f60fd2035c15b05fe) (ReplayFast.packedGroup 6 0x178c2ef82510b69067602c849f11c624e446b4187880e13c405f4185863e0baa053c1870312029a09cc2f30271029e18f823e80f3085c20d401d820a067200cc54d0ac61042005c31504360bec17b85d7003a0a042128437097a002c0c28019014e01e210dc5d7003a06240c582eb030a08643f2407984360864431401d800224bc00e81870312175c123823f0bbd00762e182fb0016006405382f700f200743c98437030a21744598899051214ec2e4826f11b9007617d82f7001600740c282cb1306217444082890b9216e407085ba8513086c10b88988503178425c85ec84ff1334270427d8ac615020cec3bd0df105d626081748137100404d819c847703fc1e181fe843b02c4275420d8786103a0a7c405029d05be1e1821c817f101c0b740978412028c05f8096838f244c20a40e385e20aec37d80e281cf0ffc073823a825f00bc2a98941025e083203bc04b038d008e025802300ed053e1fc840e801b00340a74119801a046205dc00d017509e600682e884ef00342364275801a282a07ac00d1309007e006801e81ab035409f803701e909ce4a581e084c707cc044422988c608a20b3c4430066086451b409f819a027a0a9c2f107fa054c0b340b3856202ca130c2e505b609ea04fc1df042e0a6a024c00d0092027a122c9c50ae1081e17682b1064906b617685d4801b00342f84111835a081a062c2fb064d02ce0c889150ba900360628245001a02cc1ee8110848b09142e04243863e090a122c245066a0cdc1bf80b10155093e1cf83248497001c27142458446179211dc7770a2a0e4a11bc321144507ee456883106ca22c20fbc25d0552131c20441c985f60ca2088c5e702220f3c1e585ea823b11140e44111849e0474088823b03f623b411b81f700ba093c08e8245039a0ccc47e8905049614742be849f120d07de1278111023a08ec0fb88f0849f129c11d424b843202da11dc23b1195091611d84a3094a240a11dc23706ba0ccc45d4237866a230a08ec335118610ac2118483023906f617c8328823b0ccc465835d117504461998335023a044425381bc822304441b1836d06d223da08ec23b094e08dc08e423b86660cd40de4237866a0ccc11b835b06c220fa08ec3350666047211bc83b06ce2112115c2891171051e18e89168197018c0a34077819601da114c44108fd00b6221802c843f087c444839b118d087e1cc8397111d084e109887d0712220a109c38d071622f2106c033068102260a68088805b00b410640df850e0e5406f42118e7e1d4c1548744841b0dd419f420386d627a20edc3a7028616ba043c06303e6021a0e4c21912cd0716031803903de021a074c2ad0cf900c609580d3006203a20d5c277035506f60de884711f20da448041bd837a212c1af88fc837b0d6c1b18840836b11bc4be41978066065a0d8c3d3082506a607e830d03fd069e192839f08250686176878a80f7014403d410b8586042a0cfc2f31451067617886fb02cd05a605a816883230c240ed41718612168a0b7c0b50aa1054e2038a20808b01141a3414f88720834280411d907a04744244121830a0482094c3cf07a617ea091c15d08a9044608888fb06be23fa090c189044904761ae884282230d941b588f481b70fec1fc873281b31144217849480c3018431c4045808e0112062c3fb07f217a2059c32100e305f4190848f1446043c03884fc815b1ad4171868480f31094219849480e310dc21684d280df0ff41fc869e80270c6c26582a0800f001c27384a5094e100c03c8525126601bc00983b907ba0f5c1648491018a1e4c1bf83ef06e601c44ff8207028625e4041817080e30dfc1b98949033a067c0cc80a900e202b431f81cd022203340f7885710b62154428821f0cf102b6292806b015a092c18f895b048606f426482e8815b090411b407190de21c44358869109a0d7410d83750e21004e2738007094a129c03c806f039a24cc135807106fe09841b98013015a0bf42e584eb034e262c1128791000a00f41708203057e16a2056c4e7020e129405681230236095c12880cd0165004e25284a700f2139c003807104d601bc0e682610026046a038c4e7000e1294253807900de0734201826b06f201c408d810704ae094400980d9019a02cc05682fd09d6262c1128005006a0b840a7823a8167213c42f885d088a02ca06cc86f10e6219422080b38322105a009c4a5094e139c0038079126601bc0838949033202b409180130222033405981ef10a2217c42d807d10a901c643688cf11961fb411a84170b3a14c419688a100e211e40a7816f128501be4998525080601ac135806f07720f5c20984910af6153c062837f06e20dcc08e82fd09d603644c5821101b600140e2821f11261b9208ec06b015a075c4ad824108ee07240318129022218fc11c861904a60ae433e861a8223033c066882c81b3061417e81a3034202a411482e1127a1392062c37907420d5c0da809e80df03141bf83ef01b2041c088895b09d6090403683b10c8a095c12c806e81b3098446581a901b207a450b8832818b031412080d90223046c08e810681b3090443688cb1142087c0e980db0dc90316115887e80f3001c20184a7094a139c13580b106fa0dec06c8153039a06c4056812304c20f5c248807912b60314122824e80f301ac03c8121042604420d8c2fd0b96)))) (q (q (ReplayFast.packedGroup 6 0xd7446388e3006e0194001889b004214ac296858b0b2e23ac25288df090a26ac430818303de26e44544021804e236c01188bf00120dac41c835d118e000c44d836711a600841d3888f033a07144544021804e236c01188bf00120d74463832b11520df406a4003804a22e40048023117e009c46d835d118e0d9c469836b10720cbc0c080330052050c0a4888f110a034c0f0826d0a3a148c283803102c60df443b802100a621840018035011e02a2014c009004622fc01388db06ba231c1b5883900ca189c4308021804e236c01188bf00120d7446388e3087e0082012c02711b6008c45f800906d620e41ae88c711c601941b388d3087e0534313886103f2226c010c02b042e148429b85b101bd002601288c7006e008c45f802711b610fc00488390082239c01085530086237c0168861005e11fc2c284fb005100be01388db039a07ac0f188b90356226a014c029005d010e25288ea8083009c46d80091072008c45f80210aa60cec26b833111a622e4442814b07b900de01388db08c2238a012c02711b6118c01188bf001220e40f4807b11a6255c23180510afe161444b84fb04e2080c1ca89b28043160401188bf001220e401388db03d20082004c023117e009c46d802500121604010c9b711c5002601188bf004200244548063006e26f44428025004e236c21f855312820cc447380411172053416b8655025e226a020c063004e236c3fa81e1113600e422c80d713a500de00488a9006e231c012802711b6118c01188bf03de226c0b388df03e622e426b88e7008216044ab4041928202dc10a80d8804b009c46d802503be226a012c1cd006e00244548063004e236c011803903ce009445c88d305ae276c065821f04260ed43ba4037801222a4031802711b6008401b803b83be009401c889a806f00244548037038a226a01bc021001222a4031803b137a221424d887f06560e9c01b8861006a098c45c89dd0dd500ee00488a903de226c0f988b90042018c01388db004622fc4718979136e09cc4424037804e236c1db88e28043234c0108009115207cc45c802709b6236a010c8d3004200244d088a88043009c46d8023117e00d401b803910c2221444d838b00f1002601388db03a6009c46d8023117e10fc00488c705ce238a004c021001221da010c023117e009c46d843f00aa013a004c0650012226c01c802711b6119401188bf087e238c2d689b7046601642c0857f111e154c2be81b3050e076c46983b300420212017c07701bd009e25388ea804724c40114025839a079c0444023805e226c22d896d1072008c46d8885004a00bc44d803b11be009c46380f701a227c44304027804e037a01dc02f1136011c504402f804e21dc01188db110a00ec01788df008216044a082a3139a2182020c83911b6077c020402f9072236c0ef802f023a25042c0804181f20d94114403b801222a446d803b008622e40f9858c804f252444d802311b622140178027046a238a013c0271072033c02088df139a027c430404183be047410c825a804f027c430803b001222a41a4808708ae009a011c88500fa21dc02f88c7024a25ac41c80cf004a012c4bf89490082226c43081dd042e024401180b9045e126c0fa88b900ba0fb428f89f68047024401285030a0a13a44a084f90142063c070802280bf22142bc886100fe22a44a4805f11350496454807f801201fa044c089117101f603e807f9292226a03ec885001222a42bc837d10c2231c02fc217005e01fc41c81dd01a201440f681f51172079402ec1330a862212013c0271171010e4cf802789ae239a010c13f1109002601088390012231c01388bf12d6236c220845311c6237c10c8485024a21dc196852b0b161232013c027024a21da013c0330012231c010883900ca073c0c681af00aa009c430803511c6127c2958941023a237c25188db008601f4469402780aa073c0a089f88043008445f80270012231c02f80de809f16b44714021809e073c02e88db0042009c29589410546047443089cd11bd049600480f986fa231a06fc37d10ed017e11881cf00be047446f80df0946236a06fc1cf08ca0dac07c857d01bd017e027814080bb0024463837d10ee073c2bc886111c611ac2994009839e017402f8009024a20e41af88bf0af2218410b80d108e6238a092c05f00ba073c0c988bf0066008429589410249064e4cb805e8013017c02e81cf036a20e400488bf08a615e446f88610326050628e857d0043127c471400980be06d441c834d039e002401088b903fa050404541b5804e017c0e789530a3a049608e84a311bd017e46d805f024a2754151405f91b611bc0e7818d035e0d941ae8361107222fc46981250076010c151805f0a3a21dc2be82f4824b236c430812506ba269c45f40df8882037a092c44108de073c4a980df8afe11fa06ac32d10ed008606a88850042155c28e88d3112e06d41ca83da81ab11bc02e80d50a56156c0db80df0369002646381cf001207f414288d3076a087c3784009911e073c115400580120014092415785660482096c2f10a8e15244898511082a04b40ab418b85da062a00ec30d003902ce17680b2819707cc06541978892065a10dc2e104f1062e153828e808b0e3c0224189855e1c62090c24f081d000605382f90242122c000818903160c5417540a7814e) (q (ReplayFast.packedGroup 6 0x2dc3c784070c660c2401c40b78e42000205ac31712f500e630d80390c6501fe17880b500fe17542878131038d02d648582f100fe04dc2ea40ad8ae202d428882bb015902d62b8857b0a22153c05682390cfa1a0c17186b2815f0b7436340a987e60b8c358400184460002053c3d3079e19d2049c1a90da50216095824480ef0bf403b407f87fa04b203cc3bb029d00c6188803080d3016c0384061861205d2021c2f1003500fe184801a80730bbc00dc3d3007d003636781a90ead0006021800d080e000406d84110ade244c331822109221caa000c06b0086003400d8491080e10442b7891304420924000870a8037010c00681870035003600686c1008600343288307000200e435d40438922010c029c00f080e10442b789130ce6257c3ab40438d9e0036248800d015d00e617783d30576069a00dc05b0bea09242f9401185fe03cc0b5400d800e00e402d800d059e024c00880b1003614e4418885301a204a403083fb0b56030c053401180720b3c006805b0022075c0e68043110e014c1ca88b5046a105c2ce859b0a62157424f889f1276289c25388ad0b2607ec1a7401181260b3c00680fb00221e240218831019e04a403083fb015100e64d78007059e129c08f805b0bba075c100820500720212020c20900810126134807e80830704020804905d5010613381c30081016e0de8000808b0fec33d4043801a0b3c4334001800218fc05c887b016a02dc000c069008602e402288c104d608541ca84e1074a132426683a911ca2324000889108d2068c02d835500f22272021c0b911aa010c08d40b9800e01a2022c34508ae0112021c06905fa0084021404d87c62842021c0b5009a0ff402180ca816b002c034404d809a01a417e8021000e02e412882590d1502ae1e4812081170ff40214069897e01a44748975009a022c057806980d202d408d80aa816b0134034808b892212fc05a808b016f041c20980bf0e61022e04583cf017502d6248820912b60c7c26484cd07560004011819b090202d2034c48f099a132400084910a36177411b8068811708444918729064a152428880b680d30f74167808b00d102de3b9869b02721d2a05ac227134e1172044c209030901360448237009a0c0408d80ab01e2001c12580bd09c209fc16f82a5098a132400081a3050612dc09a40ab8136184c203840f0af6153c31f8309034218c2054c1ff0612029e1878624811301340948491015612fc00682cf12ea22da034c2cf115e003600680a6809b0c04026806b015208dc01080890922041c0348411080e0952054c06b009a0c040bd80890152057c0108407092201a420840a9815e0c84044804d0a36124427285dd059e132426680010117129c3ce816d01160742044c24b000e138413f82e10992008c00081a31219013618080a9009a0a9405b802100d6032424880bd0196101c061840f016a15ec2a780888197094436040c9854a0c0424880bd0192104c05fc56f122602fc36740c98e4e0aa439140bd800e092c07884e105be02f205bc04d01921244055800d801a02da064c491014e02ae00383dd11a9013605483010156013401084910177104c034c57b0a9e094403440b989c209fc264802300021204254406981121b02026c0ab097e02a405080b9116e0c0401088e90602005c46888e1028a05340a584a5094e0d1c446883702d6237446c88bd009a033c051844306d621d406485ad00d2229a05cc0ab014212fc45b8491059d02ae18080070496138413f82e10992008c00081a3044902a619082370152002c055800d09ca134405bc2bb05661992055c00b015208dc19084e509a20b3c26684c90002146c26885dd098a104c2b984ef09be096423d879d02a902a611b83210016028427284d10152029e00680a681530c8427284d1059e12fc1ee88f2814f19ac15b873c8143264c3a4409f8bfe081c318409b87f21922048c3c70825023e1768796810f045404340898e561c9415381ac8043082418f895b0922132426683ab004600840004087821a007a03fc0f505d501f61ce872f0cfd01ee25c80e5087901d603a82b5027901e64b4819680ef057415f819904be069413081bf0626082c076801e80e3088c3b7864b04b21bcc128873904ae1c7c3ca875d060a0ab403186a101361dea032c25d05520752031c30102b6017e104831f05d61364272805d853212cc3c14027863a005c0134059821205f201bc481006e28aa02ac32100e2005e180801680a30c7c1254047808e192c111876f04ae094438f851b0e71013e25f88d0808f011c3c0404b855612aa023c2230c96012c36c876f0612101c12b871f0412090c0588177122615bc023404b8c961dbc1288738808f0e74035840c8087054c06680aa804f051c0be8109004d0106011802c807f0aec090403b845e138c270831b11ca08d41198879032a22aa01bc0830216020400f403581de007a019c4b901cd00c617b897a805f0a2c326402d84120b641328225125a00fc00f402b862e08b2006c2ad055e0aa4333400180020032014c0010231009e00080ba804b000413b4023800209d200fc01f000300040534003898e000a005c007015d0006000800a8043066c223400983761e12001c003004e236c01188bf00120dac41c835d118e01941b3803b11a5000e01388db004622fc004836b1072) (ReplayFast.packedGroup 6 0x1cc03083fb05de101c15980190ba901861fd8309080e0bbc12986ed00c21d3c1e480c3024202c412482a5055a00e40e5874280c303ec08b8061055a1d0a039c029009a001c36382ef056601cc36a84bf097222dc16186cb0da203a41cf809080e70acc36a84bf097222dc24882cc80d7001c02686d305de01ac3a6877900db0c2420380748087101403d402980e201ac0218029078201ca014c309000e0f0403680c303fe02c412980fb020a1bb4014874280e70bbc18480728087013436c8007009a059402b8405081e15cc2bd84ef0a9e092436386d50d82023c3c68043063e1b2c26282c3045901ee1e0815680f300cc3b540778f1e01c203ac2b3015501ce203815680db092401c405f800e1c12026c237135e043c07d804d00e2017c0bf840500d61cdc3ad825d061601b2026c9af046e01c407d832109ca13140ec856b0ae601e2019c7770a2215c41e4804d006501b61e082a9098e102c13e829080cf15b42a3405f82fe002a028c2510135011e1e081688087094c356403b85920bfc12f810b0076044c2e2801e8077058405d400784d6014401c8007007500fe1e4871c80731c9401c82c7007e002c02186c10e621ce401c804707ee0ff448f8692808f0c240ff810501821caa021c73100b6019a01fc3c90e6d00e600086628017002c01c803d84461d22002c74d000a19a201cc03900161c9201cc00b04a218c2018c12700610036070813b002200342854031878a01f2016c2c104be0f52014c2c3039500961c083bd0065006e0ad83010111004601683f2801b0f8427940018072002c0008047001a00143ac80110786006c1e1809280370f8401f80568023040407f86c8801b0044006802500720bfc091800500521cd400d820f010a190c12c82570dc100a60128011001a01ac0008071000a010c124871a80230044002876680230094006815b12660bec01c825f057a00c404a8029007a004201cc00107b200141e984bf11a21de425c874c804b00143698025000a00043bd806b04760c243b34025801a009418d82bd01890096002800104461dec01c8057001e02cc3a6400d800a1a74006800b004900360378001000a1dec00685710a2201b2012c06f00020014012877b007300342b789130da606443b3402580de0014000877b001a15c4039805f0d3a1594288803900ea009425b80dd12521de2039c06f000200143bd805f057a0bdc00286d300fe156439a405f80de0004002877b001a15c4288805f00db0fcc3a6405f800a1a7201fc30d098e07c201cc71b0132190a016c0e10a25006e18c830102ba0824016400d880a0832002c039001a0c8c01f832109ca13141fd800100e20f0c202840f0ae613bc286800b09860aec26f801b08f60c1c03381790f0e03ec14e806d027a1084167800500e6044201cc00d007e0fec01c851b000201c41e18405081e15c42b2800b00861cdc03d8724807f00e400683fb0002032420283c3081e15bc4898191007e1aec12b8612807f0fec18083c3080a103c2b789130322056c01f805f0d81010e1e18405081e15ec2a7856f09fe0c1c021801b05a609440c4863680870c1c1268251013e01dc30c403f87861014207856f122606442bd854f0ae2159427f8307049a081c00d82d30d5a1b1c01f81890d9500fe18080b68073010c006823907f6000401c803f0d421014051817f0d2500fe01c832109ca08e41fd8071080a05bc2b8857b0a22153c17183f30c0200fc37e80c702f2090414e80b8807f08e41fd80a2807308e41fd8039007e10141e1840f0ade244c0c88688807f1a1c203803e80730c8c1fd8039017a05bc2b880ad0a220c6c12580a88087003400083fb00e210141e1840f0ade15ec489854f0322010c005824b0d120c6c17886010d95010e1fd84050786103c2b78913032215ec2a780af0a36010c34980bf0d29010e1fd84050786103c2b8851107e6010c1838724815f02bc34440bf860e081a021c3fb080a010a05ec6d900721a82006c00d0002088c03883d3082615c42b283fb00161d2405e876a804b0be401282bd139d01d617c8025057a251a006c0bf04460fec06483c3080a10342b9850d0ade244c367800d08be03fc20c831b0e6202c450e824b0e9201d437740c9800201c205bc0b70da900361fd800c817f0fec00080bf044601c431984050786103c2b785690202131c1df863a817f02fc31f402585fa0c6c12f815d0b1e068c012848e81830c6c12540bf93fa02fa014c029135d02fe00080bf03921dbc1e180a107b2013a05fc0010c960fec20283c3081e15c42888631033e180a05ec4b90a7d02ee10780b4816f097c15f819904f614f41f840a3860e006a042c25f057e17140148292805b00b44a885ef004500b610483190602056c496822501460104175823d018200b203dc38100f501fe187823a80a70bbc176870080970c24025403985e20ff4203830900fe103c090808503fd000601c867b000205fc01c86d3080e00e40d8856f1226257c000878f0eb100e6000817f00a600e432840538002101c01c87210f1e016c1fd84110ce615ec2a7865d05de03a4336403980b600e402980b70d76095c36740538c2600e602d83fb080e00e4208856f0af6244c2a780b7080e257c000831f0f1e014c184820704ae02e612586fe8073101c1fd84110ade244c4af805b0002))) (q (q (ReplayFast.packedGroup 5 0x1dfa01bc0010dad00d6000876c80670004362402f80021b32016c0010ce100ae0008746804f0004340402180021bd200fc0010d2d007600086da803300043514009805a129c01580090032000c0388491059a020c04081f300420c7c11f82e5041e007a004c001000601c40158019097e005401782cd004e00dc010831f12b6000c038801d001200cc1be83af144a00d40a840378032000c03880270002005425f802112b60e94019c83711b20d94462402f8f1e0082016c001014900ae000800300e212fc00a84910e1a22da013c0010ec61c4c12b86408043008400084f68043000431e8621049218aa00ec0eb021a054200cc1bd00320c04001802100e10066003800f80160944002c0010e75000e007817f0002000c1458003000a003c00c803b00590016000800305fe003c1048027000a0a2c00cc26b00320072001c00100061d42014c0010ea1000e0e4800280270c7c0dc82c30056004c11f84cf041e00dc10d40038002003c00180270ee2167c3264003800e000c000850880070004001875f03ee1b6a001c003001d008e000828a803b0004323401b80021da200cc01900020a2c308801d0c6900660008741003a1b1200bc001005d003e000873b0002003c128864c801f088c005c0010ee1001e000864c800b056c05a40038602056c04b8209062e254426c81c30082008c1124001800e0014000800f0006002a007c00f000b0004002400f8002006c00780170d8d003e007801900b6018a00dc0010079003e0008039003201a40078251000218c2007c001044618bc00780470d85005e318808b0d29000e28d8018800300040248003002e198c104831f044619cc176856709b2090c0d780b1009a19444ad85bf098a062c336829d0205005e0248003044619cc1768069008a014a001c0170a36005c02a806f00b601c400182ed00a61a4c0198736802f000c176805b00e2005c00d8057043a013200dc05b00e20bb40218309060a184c36582590f2a1ab200bc01707f2014439b401785da010c02983090d81000e11180030e620c7c02d805902b6006c180895b00521362001c223001e016c03883c10c7e09ac0b486cf06420164087801700061d5a02cc22300f21a62024c223003219cc32e82570bfd005e0ae83010d1a005c02c8048803f021c50a801e80a70c1c021404d880e0c241598172807f029c1e64001824e0002014c2e500b9006611180190e1e00640838019001e001c014863f01420274209876b0ae20ddc19e876480531d9c00cc0290032001c026805f07f60c24203803f000e130c0ab404d80a61c0438b83f900d900a600c804d0d7500660358029000e) (ReplayFast.packedGroup 3 0x4c008801b0056009403b40138042004c00f402184b2008200ec01700120062000c001004e007400fc01f002e00a200fc03b04d6002400c80650071007600e8001004e139c046401d800e088c010825900150006111801f0076002c00e801700520004176810100ce1802000c00100e1007e111803b01fa0c340058017055600a412e82ed040e012c2a383e509fe056414885bd0009004601180108003088c11b8015002e124400084bf059e0f7401f88f2802300ac00f803d00ca006a006c00d07be0042018c3d9006200040274015804e0aec005400180020052020c0010b3100f60008754807700043af40398002)) (q (ReplayFast.packedGroup 2 0xc8c00280710006005c003400989220002003c031004d0016003800502fe005c00280190012002c019800d0f1e00da006c0250da9002e00a81710a8e244c3c780710322009a004c015005a00bc01580090f1e00d2004c3c501fe16f400640058016001400c8027060e038c01c4007800e003c00b8009003a) (ReplayFast.packedGroup 0 0x418d80030082138a001c0010012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15271 : (runProg 6 (evenMask 217) (s15271,get4 s15271 0) p15271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h64 h80 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s15271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6378,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1037 u88 88),(R u45 Z2338 45),(R Z4754 u72 72)⟩,⟨⟨Z175,(R (R Z7197 u16 16) u80 80),Z175,Z175⟩,Z1357,(R u120 Z2667 120),(R (R (R Z5049 u62 62) u112 112) u126 126)⟩,⟨⟨Z522,(R Z7781 u64 64),Z522,Z522⟩,(R u93 Z1534 93),Z3382,(R Z5434 u102 102)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2084 45),Z3794,(R (R (R Z5855 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨Z35,Z6582,Z35,Z35⟩,Z1140,(R u113 Z2508 113),(R (R Z4808 u72 72) u112 112)⟩,⟨⟨Z268,(R (R Z7416 u16 16) u80 80),Z268,Z268⟩,Z1408,(R u120 Z2877 120),(R (R Z5181 u62 62) u126 126)⟩,⟨Z559,(R u127 (R u93 Z1595 93) 127),Z3491,(R (R (R Z5501 u62 62) u112 112) u126 126)⟩,⟨Z926,Z2217,Z3854,Z6046⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6847 u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1197 u88 88) u119 119),(R u49 Z2526 49),(R (R (R Z4863 u72 72) u100 100) u112 112)⟩,⟨⟨Z343,(R (R (R Z7452 u16 16) u64 64) u80 80),Z343,Z343⟩,Z1442,(R (R Z2996 u106 106) u124 124),(R (R Z5233 u62 62) u126 126)⟩,⟨Z599,Z1736,Z3578,(R Z5593 u112 112)⟩,⟨Z979,(R u60 Z2248 60),(R (R Z4248 u62 62) u126 126),Z6118⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6944 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u93 Z1286 93),(R u49 Z2576 49),Z4968⟩,⟨⟨Z471,(R (R (R Z7483 u16 16) u80 80) u119 119),Z471,Z471⟩,(R u93 Z1490 93),(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127),(R Z5318 u102 102)⟩,⟨(R u109 (R u93 Z664 93) 109),Z1826,Z3656,(R (R Z5710 u100 100) u106 106)⟩,⟨Z1004,(R u45 Z2298 45),(R (R Z4462 u62 62) u126 126),Z6270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6410,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1070 93),(R u45 Z2395 45),(R Z4770 u72 72)⟩,⟨⟨(R Z191 u100 100),(R (R Z7298 u16 16) u80 80),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1368,(R (R Z2731 u119 119) u125 125),(R (R Z5071 u62 62) u126 126)⟩,⟨Z539,(R u29 Z1556 29),Z3422,(R Z5445 u102 102)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2150,Z3810,Z5974⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6658 u119 119),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1145 u88 88),(R u113 Z2512 113),(R (R Z4817 u72 72) u102 102)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z7421 u16 16) u80 80),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,(R u60 Z1417 60),(R u120 (R (R Z2888 u88 88) u119 119) 120),Z5197⟩,⟨Z567,(R (R Z1656 u80 80) u88 88),Z3498,(R Z5522 u100 100)⟩,⟨Z932,Z2225,Z3866,Z6066⟩⟩,⟨⟨⟨Z88,Z6863,Z88,Z88⟩,(R u24 Z1203 24),(R u49 Z2532 49),(R (R (R (R Z4887 u62 62) u72 72) u106 106) u126 126)⟩,⟨⟨(R Z347 u72 72),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z347 u72 72),(R Z347 u72 72)⟩,Z1453,(R u127 Z3037 127),(R Z5249 u102 102)⟩,⟨Z606,(R (R Z1761 u100 100) u102 102),Z3615,(R (R Z5606 u62 62) u126 126)⟩,⟨Z986,(R u60 Z2254 60),Z4318,(R Z6154 u119 119)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7072 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1304,(R u49 Z2587 49),(R (R Z4989 u62 62) u126 126)⟩,⟨⟨Z480,(R (R (R Z7487 u16 16) u64 64) u80 80),Z480,Z480⟩,(R u93 Z1496 93),Z3317,(R (R Z5338 u62 62) u126 126)⟩,⟨Z715,Z1833,Z3716,(R (R Z5733 u106 106) u112 112)⟩,⟨(R u24 Z1008 24),(R u109 Z2314 109),(R (R Z4596 u102 102) u106 106),(R (R Z6310 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6494,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1083 93),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z4779 u72 72) u112 112)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1383,(R u120 Z2764 120),(R (R Z5100 u62 62) u126 126)⟩,⟨Z545,(R u93 Z1580 93),Z3452,(R (R Z5464 u100 100) u102 102)⟩,⟨Z905,Z2157,Z3817,Z5994⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6782 u16 16) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u24 Z1154 24),(R u113 Z2516 113),(R (R (R Z4836 u62 62) u72 72) u126 126)⟩,⟨⟨Z300,(R (R Z7438 u16 16) u80 80),Z300,Z300⟩,Z1425,(R u113 Z2933 113),Z5209⟩,⟨Z575,(R u49 (R u1 Z1675 1) 49),Z3506,(R (R Z5540 u62 62) u126 126)⟩,⟨Z957,(R Z2237 u111 111),(R Z3992 u72 72),(R Z6086 u119 119)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6933 u16 16) u80 80),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u24 Z1209 24),(R u113 Z2553 113),(R (R Z4935 u62 62) u126 126)⟩,⟨⟨(R u24 Z365 24),(R (R Z7471 u16 16) u80 80),(R u24 Z365 24),(R u24 Z365 24)⟩,(R Z1464 u124 124),(R u127 Z3044 127),(R (R (R Z5275 u62 62) u100 100) u126 126)⟩,⟨(R Z613 u80 80),(R Z1788 u39 39),Z3620,(R (R (R Z5645 u62 62) u112 112) u126 126)⟩,⟨(R u24 Z995 24),Z2260,(R Z4333 u102 102),Z6190⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7077 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1327,(R u113 Z2603 113),(R Z5007 u112 112)⟩,⟨⟨Z497,(R Z7617 u64 64),Z497,Z497⟩,(R u29 Z1503 29),Z3339,(R Z5376 u100 100)⟩,⟨(R Z745 u16 16),(R u109 (R u103 Z1911 103) 109),Z3759,(R (R (R Z5745 u62 62) u112 112) u126 126)⟩,⟨Z1019,(R u109 Z2324 109),(R (R (R Z4704 u62 62) u112 112) u126 126),(R (R Z6330 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6546,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u24 Z1108 24),(R u49 Z2497 49),(R (R (R Z4797 u62 62) u72 72) u126 126)⟩,⟨⟨Z261,(R (R Z7406 u16 16) u80 80),Z261,Z261⟩,Z1401,(R (R Z2809 u56 56) u63 63),(R (R Z5146 u62 62) u126 126)⟩,⟨Z550,(R u93 Z1591 93),Z3463,(R Z5475 u102 102)⟩,⟨Z920,Z2198,Z3823,Z6030⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6791 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1167,(R u113 Z2521 113),(R (R Z4850 u72 72) u102 102)⟩,⟨⟨(R Z323 u39 39),(R (R Z7442 u16 16) u80 80),(R Z323 u39 39),(R Z323 u39 39)⟩,(R u60 Z1431 60),(R u60 Z2962 60),(R Z5215 u106 106)⟩,⟨Z585,(R u113 (R u65 Z1705 65) 113),Z3550,(R (R Z5575 u62 62) u126 126)⟩,⟨Z967,Z2242,Z4062,Z6102⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6939 u16 16) u80 80),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u24 Z1218 24),(R u113 Z2557 113),Z4955⟩,⟨⟨(R u65 Z447 65),(R (R Z7476 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1485 93),(R u60 Z3068 60),(R (R Z5301 u62 62) u126 126)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z1815 u100 100),Z3642,(R (R (R Z5678 u62 62) u102 102) u126 126)⟩,⟨Z999,(R (R (R Z2291 u106 106) u112 112) u124 124),Z4380,(R Z6218 u119 119)⟩⟩,⟨⟨⟨Z164,(R (R (R Z7081 u16 16) u64 64) u80 80),Z164,Z164⟩,Z1349,(R u113 Z2617 113),(R (R Z5016 u100 100) u112 112)⟩,⟨⟨(R Z509 u106 106),(R Z7740 u64 64),(R Z509 u106 106),(R Z509 u106 106)⟩,(R u93 Z1528 93),Z3353,(R Z5422 u102 102)⟩,⟨(R Z771 u80 80),(R u104 (R u103 Z2004 103) 104),Z3763,(R (R (R (R Z5800 u62 62) u102 102) u106 106) u126 126)⟩,⟨Z1029,(R u45 Z2330 45),(R Z4740 u72 72),Z6350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6382,(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1038 u88 88),(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),(R (R (R Z4766 u62 62) u72 72) u126 126)⟩,⟨⟨Z181,(R (R Z7199 u16 16) u80 80),Z181,Z181⟩,Z1358,(R (R Z2678 u100 100) u124 124),Z5061⟩,⟨⟨Z524,(R Z7822 u64 64),Z524,Z524⟩,Z1553,Z3384,(R Z5436 u106 106)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z2122 109),Z3795,Z5954⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6586 u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1142 u88 88),(R u113 Z2509 113),(R (R (R Z4811 u62 62) u72 72) u126 126)⟩,⟨⟨Z281,(R (R Z7417 u16 16) u80 80),Z281,Z281⟩,Z1409,(R u120 (R u104 Z2878 104) 120),(R (R (R Z5185 u62 62) u112 112) u126 126)⟩,⟨Z560,Z1606,Z3493,Z5510⟩,⟨Z927,Z2218,Z3860,Z6050⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6849,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1198 u88 88) u119 119),(R u49 Z2528 49),(R (R (R (R Z4874 u62 62) u72 72) u102 102) u126 126)⟩,⟨⟨(R u103 Z344 103),(R (R Z7454 u16 16) u80 80),(R u103 Z344 103),(R u103 Z344 103)⟩,Z1447,(R (R (R Z2998 u106 106) u124 124) u126 126),Z5236⟩,⟨Z600,Z1737,Z3589,(R (R Z5596 u62 62) u126 126)⟩,⟨Z980,Z2249,(R (R Z4306 u62 62) u126 126),Z6130⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6956,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u93 Z1287 93),(R u49 Z2578 49),(R (R Z4977 u62 62) u126 126)⟩,⟨⟨Z472,(R (R (R Z7484 u16 16) u80 80) u119 119),Z472,Z472⟩,(R u93 Z1491 93),(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127),(R Z5320 u106 106)⟩,⟨Z671,Z1827,Z3672,(R (R Z5712 u100 100) u112 112)⟩,⟨Z1005,(R u45 Z2302 45),(R (R Z4546 u62 62) u126 126),(R Z6278 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6426,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1076 93),(R (R Z2456 u40 40) u64 64),(R Z4772 u72 72)⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z7300 u16 16) u80 80),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,Z1380,Z2734,Z5074⟩,⟨Z541,(R u29 Z1564 29),Z3432,(R (R Z5452 u62 62) u126 126)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2151,Z3811,Z5978⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6674 u119 119),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1146,(R u113 Z2513 113),(R (R Z4821 u72 72) u112 112)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,Z1419,Z2893,(R Z5198 u100 100)⟩,⟨Z568,(R (R Z1657 u80 80) u88 88),Z3500,(R (R Z5530 u62 62) u126 126)⟩,⟨Z933,Z2229,Z3868,Z6074⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6868 u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u24 Z1204 24),(R u113 Z2550 113),(R (R (R Z4892 u62 62) u72 72) u126 126)⟩,⟨⟨Z354,(R (R Z7468 u16 16) u80 80),Z354,Z354⟩,Z1456,(R u127 Z3038 127),(R (R Z5256 u62 62) u126 126)⟩,⟨Z607,(R (R Z1762 u100 100) u106 106),Z3616,(R (R (R Z5615 u62 62) u100 100) u126 126)⟩,⟨Z988,(R u60 Z2256 60),Z4319,Z6170⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7073 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1307,(R u49 Z2588 49),Z4991⟩,⟨⟨Z486,(R (R (R Z7488 u16 16) u64 64) u80 80),Z486,Z486⟩,(R (R u93 Z1499 93) u125 125),Z3318,(R Z5342 u100 100)⟩,⟨(R Z718 u80 80),Z1834,Z3719,(R (R (R Z5736 u62 62) u106 106) u126 126)⟩,⟨Z1009,(R u109 Z2315 109),(R (R Z4656 u106 106) u112 112),(R (R Z6314 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6518 u119 119),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1091,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z4782 u62 62) u72 72) u126 126)⟩,⟨⟨(R u65 Z221 65),(R (R Z7398 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1394,(R u120 Z2773 120),(R (R Z5113 u62 62) u126 126)⟩,⟨Z546,(R u93 Z1581 93),Z3454,(R (R Z5468 u100 100) u112 112)⟩,⟨Z906,Z2159,Z3818,Z6006⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6786 u16 16) u80 80),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u24 Z1155 24),(R u113 Z2517 113),(R Z4838 u72 72)⟩,⟨⟨Z305,(R (R Z7439 u16 16) u80 80),Z305,Z305⟩,(R u60 Z1426 60),(R u113 Z2934 113),Z5210⟩,⟨Z579,(R u113 (R u65 Z1695 65) 113),Z3545,(R (R Z5552 u102 102) u106 106)⟩,⟨Z958,(R Z2238 u111 111),(R Z4008 u72 72),Z6090⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6935 u16 16) u80 80),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u24 Z1212 24),(R u113 Z2554 113),Z4938⟩,⟨⟨(R u1 Z408 1),(R (R Z7472 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u29 Z1469 29),(R Z3049 u124 124),(R (R (R Z5283 u62 62) u102 102) u126 126)⟩,⟨(R Z616 u80 80),Z1789,Z3633,(R Z5653 u100 100)⟩,⟨(R u24 Z996 24),(R u60 Z2261 60),(R Z4334 u102 102),Z6194⟩⟩,⟨⟨⟨Z141,(R (R (R Z7078 u16 16) u80 80) u119 119),Z141,Z141⟩,Z1330,(R u113 Z2605 113),(R (R Z5010 u62 62) u126 126)⟩,⟨⟨Z502,Z7715,Z502,Z502⟩,(R u29 Z1506 29),Z3341,(R (R Z5406 u62 62) u126 126)⟩,⟨(R Z746 u16 16),(R u109 (R u103 Z1912 103) 109),Z3760,(R (R (R (R Z5759 u62 62) u100 100) u102 102) u126 126)⟩,⟨Z1023,(R u109 Z2326 109),(R Z4736 u72 72),(R (R (R Z6334 u16 16) u80 80) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6550,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u24 Z1111 24),(R u49 Z2505 49),(R Z4801 u72 72)⟩,⟨⟨Z262,(R (R Z7409 u16 16) u80 80),Z262,Z262⟩,Z1404,(R (R Z2810 u39 39) u56 56),(R (R (R Z5155 u62 62) u100 100) u126 126)⟩,⟨Z551,(R u127 (R u93 Z1592 93) 127),Z3467,(R (R (R Z5479 u62 62) u102 102) u126 126)⟩,⟨Z922,Z2199,Z3824,Z6034⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6839,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1186,(R u49 Z2523 49),(R (R Z4852 u72 72) u106 106)⟩,⟨⟨Z340,(R (R Z7446 u16 16) u80 80),Z340,Z340⟩,(R u60 Z1432 60),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z5220 u62 62) u126 126)⟩,⟨(R Z588 u16 16),Z1712,Z3566,(R (R (R Z5579 u62 62) u112 112) u126 126)⟩,⟨Z968,Z2243,Z4130,Z6106⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6940 u16 16) u80 80),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u24 Z1224 24) u56 56),(R u113 Z2558 113),(R Z4957 u102 102)⟩,⟨⟨Z455,(R (R Z7477 u16 16) u80 80),Z455,Z455⟩,(R u93 Z1486 93),(R u60 Z3072 60),(R (R (R Z5305 u62 62) u112 112) u126 126)⟩,⟨(R u109 (R u93 Z654 93) 109),Z1820,Z3644,(R (R (R Z5691 u62 62) u106 106) u126 126)⟩,⟨(R u24 Z1000 24),(R (R (R Z2292 u100 100) u106 106) u124 124),(R Z4384 u100 100),Z6226⟩⟩,⟨⟨⟨Z165,(R (R Z7191 u16 16) u80 80),Z165,Z165⟩,Z1354,Z2628,(R (R (R Z5027 u62 62) u102 102) u126 126)⟩,⟨⟨Z512,Z7748,Z512,Z512⟩,(R u93 Z1529 93),Z3357,(R Z5426 u112 112)⟩,⟨(R (R Z772 u80 80) u111 111),(R u104 (R u103 Z2007 103) 104),Z3764,(R (R (R Z5805 u62 62) u102 102) u126 126)⟩,⟨Z1031,(R u45 Z2331 45),(R (R Z4741 u72 72) u100 100),Z6358⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6386 u119 119),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1040 u88 88),(R u45 Z2383 45),(R Z4768 u72 72)⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z7200 u16 16) u80 80),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,Z1359,(R u49 Z2682 49),Z5062⟩,⟨⟨Z531,(R Z7826 u64 64),Z531,Z531⟩,(R u29 Z1554 29),Z3385,(R (R Z5441 u62 62) u126 126)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z2128 109),Z3799,Z5962⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6630,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1143 u88 88),(R u113 Z2510 113),(R Z4815 u72 72)⟩,⟨⟨Z290,(R (R (R Z7419 u16 16) u80 80) u119 119),Z290,Z290⟩,Z1413,(R u120 (R u104 Z2880 104) 120),Z5193⟩,⟨Z562,(R (R Z1629 u16 16) u64 64),Z3495,(R (R Z5519 u62 62) u126 126)⟩,⟨Z929,Z2223,Z3861,Z6058⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6850,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1199 u88 88) u119 119),(R u49 Z2529 49),(R (R Z4883 u72 72) u106 106)⟩,⟨⟨(R u103 Z345 103),(R (R Z7458 u16 16) u80 80),(R u103 Z345 103),(R u103 Z345 103)⟩,Z1450,Z2999,(R Z5242 u112 112)⟩,⟨Z601,(R (R (R Z1759 u100 100) u102 102) u106 106),Z3613,(R Z5598 u100 100)⟩,⟨Z983,(R u60 Z2252 60),Z4314,Z6142⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7068 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1292 93),(R u49 Z2579 49),Z4979⟩,⟨⟨Z475,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u119 119),Z475,Z475⟩,(R u93 Z1493 93),(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127),Z5329⟩,⟨(R Z694 u16 16),Z1828,Z3708,(R (R (R Z5715 u62 62) u100 100) u126 126)⟩,⟨(R u24 Z1006 24),(R u45 Z2304 45),(R (R Z4548 u62 62) u126 126),(R (R Z6294 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6430,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1077 93),(R (R Z2457 u16 16) u40 40),(R Z4773 u72 72)⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R (R Z7304 u16 16) u80 80),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,Z1381,(R (R Z2756 u56 56) u62 62),(R Z5093 u102 102)⟩,⟨Z542,(R u29 Z1565 29),Z3434,(R Z5459 u112 112)⟩,⟨Z883,Z2152,Z3813,Z5986⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6716 u16 16) u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1147 u88 88),(R u113 Z2514 113),(R (R (R Z4824 u62 62) u72 72) u126 126)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z7435 u16 16) u80 80),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,(R u60 Z1420 60),(R u113 Z2921 113),(R (R Z5206 u62 62) u126 126)⟩,⟨Z569,(R (R Z1658 u80 80) u88 88),Z3501,(R Z5532 u100 100)⟩,⟨Z934,Z2231,Z3875,Z6078⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6886 u16 16) u80 80),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u24 Z1206 24),(R u113 Z2551 113),(R (R (R (R Z4896 u62 62) u72 72) u112 112) u126 126)⟩,⟨⟨(R u24 Z356 24),(R (R Z7469 u16 16) u80 80),(R u24 Z356 24),(R u24 Z356 24)⟩,(R Z1461 u124 124),(R u127 Z3042 127),(R Z5263 u112 112)⟩,⟨Z611,Z1765,Z3618,(R (R (R Z5623 u62 62) u102 102) u126 126)⟩,⟨Z989,(R u60 Z2258 60),Z4328,Z6178⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7075 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1321,(R u49 Z2589 49),(R (R Z5000 u62 62) u126 126)⟩,⟨⟨Z491,(R Z7551 u64 64),Z491,Z491⟩,(R u29 Z1501 29),Z3328,(R (R Z5350 u62 62) u126 126)⟩,⟨(R Z720 u80 80),Z1838,Z3756,(R Z5738 u112 112)⟩,⟨Z1017,(R u109 Z2317 109),(R (R (R Z4666 u62 62) u106 106) u126 126),(R (R Z6322 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6534,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1095,(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z4784 u72 72)⟩,⟨⟨(R u65 Z232 65),(R (R Z7404 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1395,(R (R Z2785 u102 102) u126 126),(R (R Z5125 u62 62) u126 126)⟩,⟨Z547,(R u127 (R u93 Z1583 93) 127),Z3458,(R (R (R Z5471 u62 62) u100 100) u126 126)⟩,⟨Z907,Z2189,Z3820,Z6010⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6787 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u24 Z1158 24),(R u113 Z2518 113),(R (R Z4844 u72 72) u112 112)⟩,⟨⟨Z308,(R (R (R Z7440 u16 16) u80 80) u119 119),Z308,Z308⟩,Z1427,(R Z2942 u125 125),Z5211⟩,⟨Z580,(R u113 (R u65 Z1701 65) 113),Z3546,(R (R (R Z5557 u62 62) u102 102) u126 126)⟩,⟨Z959,(R Z2240 u111 111),(R (R (R Z4042 u62 62) u72 72) u126 126),Z6094⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z6936 u16 16) u80 80),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u24 Z1213 24),(R u113 Z2555 113),(R Z4942 u100 100)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1483 29),(R u60 Z3066 60),(R (R (R Z5296 u62 62) u106 106) u126 126)⟩,⟨(R Z617 u80 80),(R Z1791 u39 39),Z3639,(R Z5658 u112 112)⟩,⟨Z997,(R u60 Z2262 60),(R Z4336 u102 102),Z6206⟩⟩,⟨⟨⟨Z158,(R (R Z7079 u16 16) u80 80),Z158,Z158⟩,Z1347,(R u113 Z2615 113),(R (R Z5014 u100 100) u106 106)⟩,⟨⟨Z506,Z7734,Z506,Z506⟩,(R u29 Z1508 29),Z3351,(R (R (R Z5410 u62 62) u112 112) u126 126)⟩,⟨(R Z747 u16 16),Z1943,Z3761,(R (R Z5768 u100 100) u106 106)⟩,⟨Z1024,(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z4737 u72 72),(R (R Z6342 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6554 u119 119),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1114,(R u113 Z2506 113),(R (R Z4804 u72 72) u102 102)⟩,⟨⟨Z263,(R (R (R Z7410 u16 16) u64 64) u80 80),Z263,Z263⟩,Z1406,(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z5163 u62 62) u102 102) u126 126)⟩,⟨Z555,(R u93 Z1593 93),Z3488,(R (R (R Z5492 u62 62) u106 106) u126 126)⟩,⟨Z923,Z2209,Z3825,Z6038⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6841,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1195 u88 88),(R u49 Z2524 49),(R (R Z4854 u72 72) u112 112)⟩,⟨⟨(R u103 Z341 103),(R (R Z7450 u16 16) u80 80),(R u103 Z341 103),(R u103 Z341 103)⟩,Z1440,(R (R Z2994 u124 124) u126 126),Z5223⟩,⟨(R Z590 u16 16),Z1723,Z3572,Z5587⟩,⟨Z969,(R u60 Z2245 60),Z4132,(R (R Z6110 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6941 u16 16) u80 80),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1255 29),Z2574,(R (R Z4964 u62 62) u126 126)⟩,⟨⟨Z459,(R (R Z7480 u16 16) u80 80),Z459,Z459⟩,(R u93 Z1487 93),(R (R u60 Z3075 60) u64 64),Z5313⟩,⟨(R u109 (R u93 Z660 93) 109),Z1821,Z3649,(R (R Z5696 u62 62) u126 126)⟩,⟨(R u24 Z1001 24),(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),(R Z4388 u102 102),Z6238⟩⟩,⟨⟨⟨Z166,(R (R Z7192 u16 16) u80 80),Z166,Z166⟩,Z1355,(R u60 Z2648 60),(R (R Z5037 u106 106) u112 112)⟩,⟨⟨Z518,(R Z7753 u64 64),Z518,Z518⟩,(R u93 Z1531 93),Z3359,(R (R Z5429 u62 62) u126 126)⟩,⟨(R (R Z773 u80 80) u111 111),(R u104 (R u103 Z2010 103) 104),Z3765,(R (R Z5838 u106 106) u112 112)⟩,⟨Z1035,(R u45 Z2333 45),(R (R Z4744 u72 72) u106 106),Z6362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6394,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1041 u88 88),(R u45 Z2386 45),(R Z4769 u72 72)⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z7296 u16 16) u80 80),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,Z1360,(R u113 Z2714 113),Z5067⟩,⟨⟨Z536,(R (R Z7829 u64 64) u119 119),Z536,Z536⟩,(R u29 Z1555 29),Z3417,Z5443⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z2133 u106 106),Z3800,(R (R Z5970 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6654,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1144 u88 88),(R u113 Z2511 113),(R (R Z4816 u72 72) u100 100)⟩,⟨⟨(R Z294 u72 72),(R (R Z7420 u16 16) u80 80),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1414,(R u120 (R u104 Z2883 104) 120),Z5194⟩,⟨Z565,(R (R Z1653 u80 80) u88 88),Z3496,Z5521⟩,⟨Z931,Z2224,Z3863,Z6062⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6855 u64 64),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u24 Z1202 24),(R u49 Z2530 49),(R (R (R Z4884 u72 72) u106 106) u112 112)⟩,⟨⟨(R u103 Z346 103),(R (R Z7459 u16 16) u80 80),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1451,(R u60 Z3009 60),(R (R Z5245 u62 62) u126 126)⟩,⟨Z605,(R (R (R Z1760 u100 100) u102 102) u106 106),Z3614,(R Z5603 u112 112)⟩,⟨Z985,Z2253,Z4316,Z6146⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7071 u16 16) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 Z1293 93),(R u49 Z2586 49),Z4980⟩,⟨⟨Z478,(R (R Z7486 u16 16) u80 80),Z478,Z478⟩,(R u93 Z1494 93),(R u127 (R u120 Z3299 120) 127),(R Z5333 u106 106)⟩,⟨(R Z695 u16 16),Z1832,Z3715,(R (R (R Z5723 u62 62) u102 102) u126 126)⟩,⟨(R u24 Z1007 24),(R u45 Z2306 45),(R (R (R Z4584 u62 62) u100 100) u126 126),(R (R Z6298 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6434 u119 119),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u93 Z1082 93),(R (R Z2458 u16 16) u64 64),(R (R Z4777 u72 72) u106 106)⟩,⟨⟨Z194,(R (R Z7305 u16 16) u80 80),Z194,Z194⟩,Z1382,(R Z2757 u56 56),Z5096⟩,⟨Z544,(R u29 Z1567 29),Z3451,(R (R Z5462 u62 62) u126 126)⟩,⟨Z904,Z2156,Z3816,Z5990⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6780 u16 16) u80 80),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1148,(R u113 Z2515 113),(R Z4827 u72 72)⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z7437 u16 16) u80 80),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,(R u60 Z1423 60),(R u113 Z2928 113),Z5208⟩,⟨Z573,(R u49 (R u1 Z1669 1) 49),Z3505,(R Z5537 u112 112)⟩,⟨Z936,Z2235,Z3881,Z6082⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6932 u16 16) u80 80),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u24 Z1207 24),(R u113 Z2552 113),(R Z4930 u106 106)⟩,⟨⟨(R u24 Z359 24),(R (R (R Z7470 u16 16) u80 80) u119 119),(R u24 Z359 24),(R u24 Z359 24)⟩,(R Z1462 u124 124),(R u127 Z3043 127),(R (R Z5266 u62 62) u126 126)⟩,⟨(R Z612 u80 80),(R Z1787 u39 39),Z3619,(R (R (R Z5636 u62 62) u106 106) u126 126)⟩,⟨(R u24 Z990 24),(R u60 Z2259 60),(R Z4332 u100 100),Z6182⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7076 u16 16) u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1322,(R u49 Z2591 49),(R Z5005 u106 106)⟩,⟨⟨Z496,Z7582,Z496,Z496⟩,(R u29 Z1502 29),Z3333,(R (R Z5371 u62 62) u126 126)⟩,⟨(R Z721 u80 80),(R Z1843 u40 40),Z3758,(R (R Z5741 u62 62) u126 126)⟩,⟨Z1018,(R u109 Z2322 109),(R (R (R Z4702 u62 62) u112 112) u126 126),(R (R Z6326 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6542,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u24 Z1107 24),(R u49 Z2495 49),(R Z4785 u72 72)⟩,⟨⟨Z244,(R (R Z7405 u16 16) u80 80),Z244,Z244⟩,Z1396,(R (R (R Z2808 u39 39) u56 56) u63 63),(R Z5143 u112 112)⟩,⟨Z548,(R u93 Z1590 93),Z3460,(R (R Z5474 u102 102) u106 106)⟩,⟨Z908,Z2197,Z3821,(R Z6014 u119 119)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6790 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1160,(R u113 Z2519 113),(R (R (R Z4847 u62 62) u72 72) u126 126)⟩,⟨⟨Z321,(R (R Z7441 u16 16) u80 80),Z321,Z321⟩,(R u60 Z1429 60),Z2946,(R Z5212 u100 100)⟩,⟨Z581,(R u113 (R u65 Z1704 65) 113),Z3547,(R (R (R Z5570 u62 62) u106 106) u126 126)⟩,⟨Z960,(R Z2241 u111 111),Z4060,(R Z6098 u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6937 u16 16) u80 80),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u24 Z1215 24),(R u113 Z2556 113),Z4954⟩,⟨⟨(R u65 Z446 65),(R (R (R Z7475 u16 16) u80 80) u119 119),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1484 93),(R u60 Z3067 60),(R Z5298 u112 112)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u103 Z1809 103),Z3641,(R (R Z5661 u62 62) u126 126)⟩,⟨Z998,(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),(R (R Z4362 u62 62) u126 126),Z6210⟩⟩,⟨⟨⟨Z162,(R (R Z7080 u16 16) u80 80),Z162,Z162⟩,Z1348,(R u113 Z2616 113),(R Z5015 u100 100)⟩,⟨⟨(R Z507 u106 106),Z7735,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u93 Z1527 93),Z3352,Z5420⟩,⟨(R Z748 u16 16),(R Z1946 u40 40),Z3762,(R (R (R Z5769 u100 100) u106 106) u112 112)⟩,⟨Z1025,Z2329,(R Z4739 u72 72),(R (R (R Z6346 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6562,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1127,(R u113 Z2507 113),(R Z4807 u72 72)⟩,⟨⟨Z267,(R (R Z7412 u16 16) u80 80),Z267,Z267⟩,Z1407,(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z5176 u62 62) u106 106) u126 126)⟩,⟨Z556,(R u127 (R u93 Z1594 93) 127),Z3489,(R (R Z5497 u62 62) u126 126)⟩,⟨Z924,Z2212,Z3830,(R (R Z6042 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6842,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1196 u88 88) u119 119),(R u49 Z2525 49),(R (R (R Z4857 u62 62) u72 72) u126 126)⟩,⟨⟨(R u103 Z342 103),(R (R Z7451 u16 16) u80 80),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1441,(R (R (R Z2995 u106 106) u124 124) u126 126),Z5224⟩,⟨Z593,Z1735,Z3575,(R Z5588 u100 100)⟩,⟨Z970,Z2246,Z4136,Z6114⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z6942 u16 16) u80 80) u119 119),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u93 Z1281 93),Z2575,Z4967⟩,⟨⟨Z465,(R (R Z7481 u16 16) u80 80),Z465,Z465⟩,(R u93 Z1489 93),(R (R u60 Z3077 60) u64 64),(R Z5317 u100 100)⟩,⟨(R u109 (R u93 Z663 93) 109),Z1822,Z3651,(R (R (R Z5700 u62 62) u112 112) u126 126)⟩,⟨(R u24 Z1002 24),(R u45 Z2297 45),(R (R Z4414 u62 62) u126 126),Z6254⟩⟩,⟨⟨⟨Z167,(R (R Z7195 u16 16) u80 80),Z167,Z167⟩,Z1356,(R Z2651 u56 56),(R Z5042 u112 112)⟩,⟨⟨Z519,Z7776,Z519,Z519⟩,(R u93 Z1532 93),Z3373,Z5431⟩,⟨(R (R Z774 u80 80) u111 111),(R (R (R u103 Z2029 103) u111 111) u119 119),Z3793,(R (R (R (R Z5845 u62 62) u106 106) u112 112) u126 126)⟩,⟨(R Z1036 u88 88),(R u45 Z2336 45),(R (R (R Z4749 u62 62) u72 72) u126 126),Z6366⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15271 ok15271)
