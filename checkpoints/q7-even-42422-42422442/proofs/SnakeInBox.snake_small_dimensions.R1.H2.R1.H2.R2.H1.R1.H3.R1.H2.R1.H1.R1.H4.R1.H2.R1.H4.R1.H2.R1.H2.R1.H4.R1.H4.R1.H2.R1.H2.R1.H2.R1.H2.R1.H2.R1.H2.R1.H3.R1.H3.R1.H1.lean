import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s38559 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139544861982818492) (lf 134154378182736) (lf 57349)) (node (lf 319523) (lf 1134993975838007326) (lf 319523) (lf 319523)) (node (lf 1466523) (lf 6641611579735509680158) (lf 1466523) (lf 1466523)) (node (lf 1108003719927611542) (lf 1108004265991782488) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 13355835527) (lf 3326245) (lf 7674728331454972461094) (lf 13355835527)) (node (lf 3825541129) (lf 1135014321366990912) (lf 3825541129) (lf 3825541129)) (node (lf 13758963909) (lf 7084360467899201519662) (lf 13758963909) (lf 13758963909)) (node (lf 1585320401457348688) (lf 7674674271766769500168) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11745222795) (lf 3514795) (lf 1153055658179723332) (lf 11745222795)) (node (lf 1071961176664227982) (lf 98967589650476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119310502109321) (lf 1062934733606715404) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 127552879132686) (lf 16040911015) (lf 16040911015))) (node (node (lf 118209782210711) (lf 15033172035) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418967) (lf 7084333434206809341976) (lf 135801968418967) (lf 135801968418967)) (node (lf 130855843971214) (lf 1071946881670430756) (lf 130855843971214) (lf 130855843971214)) (node (lf 860241) (lf 6125057705276382412822) (lf 860241) (lf 860241)))) (node (node (node (lf 1204359) (lf 3260675) (lf 134156391448686) (lf 1204359)) (node (lf 99517145063557) (lf 819749701120606252) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953559197) (lf 7896107270340352737310) (lf 12953559197) (lf 12953559197)) (node (lf 119311441666201) (lf 6051171642093026263048) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 92919001325701) (lf 3506487) (lf 8781623047872106397734) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 1135030259721961539) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430052551) (lf 9298122879135705120814) (lf 14430052551) (lf 14430052551)) (node (lf 1892581) (lf 9076689871766028861448) (lf 1892581) (lf 1892581))) (node (node (lf 29139004497941) (lf 3424633) (lf 1153052359779008582) (lf 29139004497941)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 15772262603) (lf 1071941932995690510) (lf 15772262603) (lf 15772262603)) (node (lf 128108541313192) (lf 1153012773601722382) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 48929945329673) (lf 864774695835664408) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558553) (lf 7084261378811794538524) (lf 35737953558553) (lf 35737953558553)) (node (lf 16309215443) (lf 936849887965347896) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 107763145932836) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630618117) (lf 3195149) (lf 7305739405685070168100) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 878307492130979886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575599) (lf 7084360464600666636328) (lf 12953575599) (lf 12953575599)) (node (lf 1810643) (lf 6124994647185017716744) (lf 1810643) (lf 1810643))) (node (node (lf 11476787339) (lf 3342661) (lf 9076734934150581715000) (lf 11476787339)) (node (lf 3020251173) (lf 94568469331996) (lf 3020251173) (lf 3020251173)) (node (lf 44535120453641) (lf 9298122893429356281928) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 8781713103371979554824) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268876933) (lf 13087473688) (lf 8781713147352444665944) (lf 10268876933)) (node (lf 101716973740197) (lf 123158187999296) (lf 101716973740197) (lf 101716973740197)) (node (lf 100344827939109294114897932) (lf 882790749182656534) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315497005) (lf 8707908115977032499214) (lf 7315497005) (lf 7315497005))) (node (node (lf 972861642219094152) (lf 878297595318222876) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107974313) (lf 6715398554930970476572) (lf 101717107974313) (lf 101717107974313)) (node (lf 16443285653) (lf 1107993270875504708) (lf 16443285653) (lf 16443285653)) (node (lf 135805189939383) (lf 17181229094) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1006706695) (lf 3522841) (lf 8560262117887677497380) (lf 1006706695)) (node (lf 2751782949) (lf 864791188510081078) (lf 2751782949) (lf 2751782949)) (node (lf 140750441922748) (lf 9298077839840896450600) (lf 140750441922748) (lf 140750441922748)) (node (lf 16980386013) (lf 6125057697579801018376) (lf 16980386013) (lf 16980386013))) (node (node (lf 112711552966797) (lf 3408215) (lf 9002902928456405270596) (lf 112711552966797)) (node (lf 1062952877763625100) (lf 109961766567966) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 99135754527527676485877768) (lf 1071941932593037320) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 7969732107153134878732) (lf 16443547813) (lf 16443547813))) (node (node (lf 84022336846697872777953286) (lf 12214255651) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424767508519) (lf 7379409281792660979736) (lf 65424767508519) (lf 65424767508519)) (node (lf 8707854109071898132620) (lf 15570526312) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960495) (lf 7674737328758622568468) (lf 7449960495) (lf 7449960495))) (node (node (lf 846763051944411276) (lf 774706000279396382) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499763) (lf 9298122869240100470812) (lf 499763) (lf 499763)) (node (lf 103367511405016791359471638) (lf 1107994368239648838) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693417238545760312) (lf 130855037943876) (lf 1693417238545760312) (lf 1693417238545760312))))) (node (node (node (node (lf 90119) (lf 17181884606) (lf 129756868477016) (lf 90119)) (node (lf 1368227) (lf 810740302842593320) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 7527055295275178770462) (lf 4362575925) (lf 4362575925)) (node (lf 53332287348761) (lf 1071984265065775208) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 7305658333200028598407) (lf 3260711) (lf 9076680881059448520742) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 1008916274136809539) (lf 101716168335525) (lf 101716168335525)) (node (lf 15369609413) (lf 7527091332868290822190) (lf 15369609413) (lf 15369609413)) (node (lf 141302345474265) (lf 7969876220142187741192) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 11745353871) (lf 3342691) (lf 8781587036667273412678) (lf 11745353871)) (node (lf 4362461225) (lf 112161729380396) (lf 4362461225) (lf 4362461225)) (node (lf 128107132035209) (lf 140747891376140) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 17181032462) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551489900690) (lf 16913031292) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 7084369463003828371480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5436448841) (lf 828753601303609382) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 9076536757075279380502) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1335435) (lf 3416479) (lf 17181868148) (lf 1335435)) (node (lf 125906229436549) (lf 900814488306475052) (lf 125906229436549) (lf 125906229436549)) (node (lf 16980091061) (lf 9298122870339612098590) (lf 16980091061) (lf 16980091061)) (node (lf 123709622395033) (lf 8781289765007005958152) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 756688309476966532) (lf 3350935) (lf 8781713119864653971494) (lf 756688309476966532)) (node (lf 3154485291) (lf 94568200896536) (lf 3154485291) (lf 3154485291)) (node (lf 118210990497927) (lf 7527136372163099492404) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876131) (lf 8707800026287440527368) (lf 1876131) (lf 1876131))) (node (node (lf 10182836931262867980292) (lf 3187075) (lf 8781623070961850581072) (lf 10182836931262867980292)) (node (lf 16308920467) (lf 117659824472116) (lf 16308920467) (lf 16308920467)) (node (lf 15772246155) (lf 10403086356) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 1153029266276384782) (lf 16040960235) (lf 16040960235))) (node (node (lf 84628054252196339615170568) (lf 963853888912908312) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825655833) (lf 6715371533333206204444) (lf 3825655833) (lf 3825655833)) (node (lf 16443449555) (lf 140749837656120) (lf 16443449555) (lf 16443449555)) (node (lf 16980549813) (lf 127554355527716) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 9463472261) (lf 3211535) (lf 1153022670682914852) (lf 9463472261)) (node (lf 96218610196615) (lf 963865983540813870) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292319) (lf 7084369471799921393704) (lf 12819292319) (lf 12819292319)) (node (lf 1728667) (lf 90169080578056) (lf 1728667) (lf 1728667))) (node (node (lf 24740957888523) (lf 3293511) (lf 9002983986652628320312) (lf 24740957888523)) (node (lf 7315234829) (lf 105563585773596) (lf 7315234829) (lf 7315234829)) (node (lf 48933703852101) (lf 698136016694919176) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693605) (lf 9076870015751124008968) (lf 7315693605) (lf 7315693605))) (node (node (lf 12147990677) (lf 10603749406) (lf 1153052360986968152) (lf 12147990677)) (node (lf 101716973625493) (lf 123158724870216) (lf 101716973625493) (lf 101716973625493)) (node (lf 130305886871749) (lf 1044920335768289302) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 82473304375316) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 972878684850651272) (lf 864776894858919964) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107875993) (lf 9297942725255005323292) (lf 101717107875993) (lf 101717107875993)) (node (lf 1098997070428668052) (lf 140750642700356) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986913337) (lf 118759604551736) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1543626759) (lf 3490077) (lf 9076770951952484466724) (lf 1543626759)) (node (lf 3825541159) (lf 1008906378532118582) (lf 3825541159) (lf 3825541159)) (node (lf 581699) (lf 7895990184446622285868) (lf 581699) (lf 581699)) (node (lf 1810589) (lf 8781388844198808289288) (lf 1810589) (lf 1810589))) (node (node (lf 918828892453707914) (lf 3211609) (lf 8707800059272789360708) (lf 918828892453707914)) (node (lf 7449468943) (lf 138549069316126) (lf 7449468943) (lf 7449468943)) (node (lf 128106595147973) (lf 698136016963354636) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 8707800028486463782924) (lf 7047274535) (lf 7047274535))) (node (node (lf 118207768879251) (lf 12885450816) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104703966975552176150) (lf 6346436649659320827928) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16040730827) (lf 16375832692) (lf 16040730827) (lf 16040730827)) (node (lf 16040943791) (lf 1153055654958497812) (lf 16040943791) (lf 16040943791))) (node (node (lf 8117414155484147122316) (lf 783713201077731358) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516123) (lf 7379454321087469649950) (lf 516123) (lf 516123)) (node (lf 119311441748119) (lf 972891876976427088) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347548) (lf 114362497499206) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 548883) (lf 17249050817) (lf 17181638744) (lf 548883)) (node (lf 88253503491431971867082756) (lf 900812289282998307) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094074925) (lf 7527082316872943042590) (lf 4094074925) (lf 4094074925)) (node (lf 6510288969) (lf 1071986464089030764) (lf 6510288969) (lf 6510288969))) (node (node (lf 9740205143286557491204) (lf 3211569) (lf 8707755006783841157158) (lf 9740205143286557491204)) (node (lf 128105521160359) (lf 1008918473160097859) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412634141899923931268) (lf 7527136368864564609070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709823844560) (lf 9002893888271801679880) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 12013707411) (lf 3285391) (lf 8707836089169320017990) (lf 12013707411)) (node (lf 368681) (lf 98967723868206) (lf 368681) (lf 368681)) (node (lf 8560226109437932765320) (lf 747682759824424974) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 860201) (lf 8560027918612425900046) (lf 860201) (lf 860201))) (node (node (lf 1253401) (lf 756688304778575896) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 7896071238244798824472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101206733) (lf 972868789379727398) (lf 15101206733) (lf 15101206733)) (node (lf 1108019665060905138) (lf 9076626829067826954262) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7305658340891777351716) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 963877534184423468) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564735) (lf 7379472340983537303592) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 81372987424776) (lf 761931) (lf 761931))) (node (node (lf 900812294652502150) (lf 3506497) (lf 7305793459875714990136) (lf 900812294652502150)) (node (lf 11745468587) (lf 105563317338136) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 9298077846437966217268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892515) (lf 1153035862943596552) (lf 1892515) (lf 1892515))) (node (node (lf 10268876947) (lf 3416479) (lf 8707908152260916215888) (lf 10268876947)) (node (lf 31339638464533) (lf 109963377180726) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388872717) (lf 882790749048438804) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 1153030365788028942) (lf 16040943787) (lf 16040943787))) (node (node (lf 101715094462601) (lf 1134990677303123992) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339638497305) (lf 6420241642551826022428) (lf 31339638497305) (lf 31339638497305)) (node (lf 16443400341) (lf 972885282054144068) (lf 16443400341) (lf 16443400341)) (node (lf 7986798679) (lf 135250937036836) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 10000375941) (lf 3195157) (lf 1153029267752779812) (lf 10000375941)) (node (lf 127004935774343) (lf 819754092724666420) (lf 127004935774343) (lf 127004935774343)) (node (lf 1564831) (lf 7527136365566029725736) (lf 1564831) (lf 1564831)) (node (lf 6510321741) (lf 108860778528776) (lf 6510321741) (lf 6510321741))) (node (node (lf 9887652997285959254020) (lf 3457353) (lf 1153051259327840312) (lf 9887652997285959254020)) (node (lf 103915460010125) (lf 123155772080156) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166948361) (lf 747682759421771784) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 108861046964236) (lf 15906709733) (lf 15906709733))) (node (node (lf 17044108140563) (lf 11543085091) (lf 1153051262549065832) (lf 17044108140563)) (node (lf 6936804533563976614036) (lf 138552156323916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912724033677) (lf 12349300792) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127393965) (lf 118757188632596) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1286299) (lf 918820090991370268) (lf 1286299) (lf 1286299)) (node (lf 106115288604825) (lf 9297978754052024352796) (lf 106115288604825) (lf 106115288604825)) (node (lf 65426915254343) (lf 972886379418288198) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852597337) (lf 134152767569976) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4764917767) (lf 3440927) (lf 1153051257985663012) (lf 4764917767)) (node (lf 57728185999399) (lf 900827140743299136) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630403) (lf 7084369473998944649260) (lf 1630403) (lf 1630403)) (node (lf 6510338135) (lf 7305658325498614562824) (lf 6510338135) (lf 6510338135))) (node (node (lf 25840603750411) (lf 3490139) (lf 1153035866970128452) (lf 25840603750411)) (node (lf 131403384971407) (lf 100066832859176) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455614601) (lf 738675560435449868) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 7231799294908138962958) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615582834823) (lf 13423370312) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669491) (lf 7379454317788934766616) (lf 135802102669491) (lf 135802102669491)) (node (lf 16040730767) (lf 2097275) (lf 16040730767) (lf 16040730767)) (node (lf 7449976937) (lf 108861718052886) (lf 7449976937) (lf 7449976937))) (node (node (lf 10551960982613777399830) (lf 878301993499017246) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564861) (lf 6420241643651337650206) (lf 1564861) (lf 1564861)) (node (lf 135804116164807) (lf 1098992668690514000) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852565098911132447113276) (lf 130855172161606) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 17181769832) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 783720897659125804) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389107757) (lf 7527136360068471586846) (lf 8389107757) (lf 8389107757)) (node (lf 15101272279) (lf 7674476113383164837896) (lf 15101272279) (lf 15101272279))) (node (node (lf 9740205152083657170948) (lf 3424565) (lf 8707800042780114944038) (lf 9740205152083657170948)) (node (lf 128104447385737) (lf 1135019269370642508) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027664485213765386246) (lf 7896107279136445759534) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 843877) (lf 8560181037701221892104) (lf 843877) (lf 843877))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 8707908146763358076998) (lf 7748434236364146507923)) (node (lf 1466419) (lf 112161863598126) (lf 1466419) (lf 1466419)) (node (lf 1663051) (lf 936833944174329870) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 7231871352502177021966) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 31337759301641) (lf 878297595049787416) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813353) (lf 9298077831044803428376) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728595) (lf 1098969578946330662) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 8707800033984021921814) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2483101701) (lf 3227913) (lf 9002758795676143108132) (lf 2483101701)) (node (lf 30239724199943) (lf 1135014320024813612) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228309039) (lf 6715398561528040243240) (lf 4228309039) (lf 4228309039)) (node (lf 680011) (lf 7674512142180183867400) (lf 680011) (lf 680011))) (node (node (lf 2885787659) (lf 3195205) (lf 7674737348549831868472) (lf 2885787659)) (node (lf 15772016811) (lf 123155503644696) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 9298077847537477845046) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 9076770936559321677832) (lf 1990851) (lf 1990851))) (node (node (lf 86321931657349) (lf 3539325) (lf 8707908156658962727000) (lf 86321931657349)) (node (lf 93089501971846011145191444) (lf 138550679928886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100344237589254090412032012) (lf 1071941933398343700) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742797) (lf 8707836058382994440206) (lf 7315742797) (lf 7315742797))) (node (node (lf 119307280490633) (lf 756694358065217564) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543145) (lf 7379472334386467536924) (lf 4362543145) (lf 4362543145)) (node (lf 14564237461) (lf 1062957274601717828) (lf 14564237461) (lf 14564237461)) (node (lf 135805995245751) (lf 118758396592166) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13221666949) (lf 3277079) (lf 8781541981979301953572) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 1008905279020490804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728441) (lf 7896107275837910876200) (lf 141300197728441) (lf 141300197728441)) (node (lf 6241755165) (lf 129751499767816) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552835723) (lf 3457357) (lf 7969885260326791331908) (lf 112711552835723)) (node (lf 1062952877763674276) (lf 95668115193886) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729796874249) (lf 936833943771676680) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 129751768203276) (lf 16443613413) (lf 16443613413))) (node (node (lf 30238650327059) (lf 11678277678) (lf 1153055660998295662) (lf 30238650327059)) (node (lf 9002857884217955877012) (lf 5829873772398985314328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121509793800333) (lf 13288562758) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930401964) (lf 135249863294996) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10478020865789331144716) (lf 1134996726765027356) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 833265998702641304) (lf 7527172387765978988572) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 65426780905495) (lf 1071965573368102982) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338862825560) (lf 114362363281476) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 7969822193439333613606) (lf 11208302727)) (node (lf 7046766629) (lf 963875879145463872) (lf 7046766629) (lf 7046766629)) (node (lf 11953832472922519257092) (lf 7527172396562072010796) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332690018385) (lf 9002758780282980319240) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1215997189164187654) (lf 3408225) (lf 1153040265016705092) (lf 1215997189164187654)) (node (lf 855780147877691534) (lf 117659019165736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311039013061) (lf 891797947766325260) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 101164599672846) (lf 15638257863) (lf 15638257863))) (node (node (lf 118208171532435) (lf 14362001443) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669479) (lf 7084324427007554584600) (lf 135802102669479) (lf 135802102669479)) (node (lf 16040648847) (lf 891802896575283236) (lf 16040648847) (lf 16040648847)) (node (lf 909393) (lf 129752439291926) (lf 909393) (lf 909393))) (node (node (lf 104464276209814) (lf 918821190502998046) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564851) (lf 7379472335485979164702) (lf 1564851) (lf 1564851)) (node (lf 1108004270019068102) (lf 1044953869060997208) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153060609204256988) (lf 118761215164496) (lf 1153060609204256988) (lf 1153060609204256988)))))) (node (node (node (node (node (lf 90117) (lf 17249001711) (lf 135253889826896) (lf 90117)) (node (lf 352291) (lf 1135014319085289502) (lf 352291) (lf 352291)) (node (lf 1400987) (lf 6715398556030482104350) (lf 1400987) (lf 1400987)) (node (lf 1777753) (lf 1108004263844298840) (lf 1777753) (lf 1777753))) (node (node (lf 11208417415) (lf 3162407) (lf 7969876236634862157862) (lf 11208417415)) (node (lf 7046897705) (lf 918844288233209928) (lf 7046897705) (lf 7046897705)) (node (lf 112713432342661) (lf 7527082325669036064814) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457315920) (lf 1153022668803866632) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 96217938911367) (lf 3539297) (lf 7969930297422576746566) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 100067101294636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595131529) (lf 1071941932861472780) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 129751902421006) (lf 16577781959) (lf 16577781959))) (node (node (lf 118209782145159) (lf 15033983072) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015642742935) (lf 9297942723055982067736) (lf 105015642742935) (lf 105015642742935)) (node (lf 130855441318030) (lf 1098968479434702884) (lf 130855441318030) (lf 130855441318030)) (node (lf 1657385143260479568) (lf 6789140491931134230550) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 1335431) (lf 3293443) (lf 135255903092846) (lf 1335431)) (node (lf 125906229469349) (lf 819749694678155308) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980123837) (lf 9298059819944828796958) (lf 16980123837) (lf 16980123837)) (node (lf 15101272265) (lf 7305550239107557474312) (lf 15101272265) (lf 15101272265))) (node (node (lf 110511187370117) (lf 3522871) (lf 9002983976757023670310) (lf 110511187370117)) (node (lf 1044936279962468488) (lf 85772107743256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15503794375) (lf 7084369478396991160372) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 1153030365385375752) (lf 1925349) (lf 1925349))) (node (node (lf 29139004465157) (lf 3449251) (lf 1153056757825585222) (lf 29139004465157)) (node (lf 16308936883) (lf 105565196386356) (lf 16308936883) (lf 16308936883)) (node (lf 13758980235) (lf 1098963530759962638) (lf 13758980235) (lf 13758980235)) (node (lf 128108407095464) (lf 7969822180245194080270) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 48932092846101) (lf 900803493190197272) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543159) (lf 7526983236581629083676) (lf 4362543159) (lf 4362543159)) (node (lf 14430134419) (lf 1044936279022436408) (lf 14430134419) (lf 14430134419)) (node (lf 16443662517) (lf 108862657576996) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 7969822192339821985828) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 900827139535339566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575583) (lf 7379508369780556333096) (lf 12953575583) (lf 12953575583)) (node (lf 1810635) (lf 7305586267904576503816) (lf 1810635) (lf 1810635))) (node (node (lf 13624270987) (lf 3162439) (lf 8560262128882793775160) (lf 13624270987)) (node (lf 24741897609229) (lf 95667980976156) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745223) (lf 9298122895628379537484) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 9003074032256896827400) (lf 7047258149) (lf 7047258149))) (node (node (lf 12147957909) (lf 10940022812) (lf 9003074076237361938520) (lf 12147957909)) (node (lf 101716973740181) (lf 138551351017536) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912724082885) (lf 891797948437413910) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 1153051256509267982) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 972878684850667668) (lf 810737553593761820) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107974297) (lf 7084333436405832597532) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098999269854691524) (lf 1107993268728021060) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1112522164304265398) (lf 107764488110136) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543577607) (lf 3375389) (lf 8707836070477622345764) (lf 1543577607)) (node (lf 31338833174565) (lf 900827140072210486) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441922744) (lf 6641611587432091074604) (lf 140750441922744) (lf 140750441922744)) (node (lf 15101304989) (lf 7305649318299359805448) (lf 15101304989) (lf 15101304989))) (node (node (lf 774704907278172292) (lf 3424599) (lf 1153030369411907652) (lf 774704907278172292)) (node (lf 1433647) (lf 112160789856286) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485861384) (lf 1098963530357309448) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 9002749775282748817420) (lf 15369543845) (lf 15369543845))) (node (node (lf 84023517546404981246148614) (lf 12214362166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 7526983234382605828120) (lf 65424633159703) (lf 65424633159703)) (node (lf 8707854107422429315212) (lf 15570264168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648378493627318318) (lf 8707754996888236507156) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 990878240020267148) (lf 774708756708950046) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499739) (lf 6346436652957855711262) (lf 499739) (lf 499739)) (node (lf 103367511432038939215052822) (lf 140750777180230) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1024123) (lf 134153572876356) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 155655) (lf 17181819070) (lf 130856380121176) (lf 155655)) (node (lf 1400995) (lf 810740296400142376) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 7895990176750040891422) (lf 4362575917) (lf 4362575917)) (node (lf 5973401673) (lf 1099005862830047336) (lf 5973401673) (lf 5973401673))) (node (node (lf 1122313) (lf 3309863) (lf 1153029267886997542) (lf 1122313)) (node (lf 92919941079177) (lf 1135017065582231619) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758931077) (lf 7896026214343152943150) (lf 13758931077) (lf 13758931077)) (node (lf 141302345474257) (lf 8560172030501967134728) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 783713206178758790) (lf 3359083) (lf 9002947965552190685254) (lf 783713206178758790)) (node (lf 385065) (lf 117659287601196) (lf 385065) (lf 385065)) (node (lf 128107668906121) (lf 698140415144149006) (lf 128107668906121) (lf 128107668906121)) (node (lf 860263) (lf 6789140487533087719438) (lf 860263) (lf 860263))) (node (node (lf 7896026202252887867526) (lf 702645109250031640) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 7527091320773662916632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510223437) (lf 882796796832153638) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 7305658333195195957270) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1597579) (lf 3449251) (lf 17181884534) (lf 1597579)) (node (lf 6641602578041397330052) (lf 918828892922937388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12684992669) (lf 6420241649148895789096) (lf 12684992669) (lf 12684992669)) (node (lf 1008925627905540248) (lf 9002650693891923230728) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 900803497552822404) (lf 3375425) (lf 1153051258119880742) (lf 900803497552822404)) (node (lf 3154468875) (lf 95667712540696) (lf 3154468875) (lf 3154468875)) (node (lf 15503909063) (lf 8265006135112823734324) (lf 15503909063) (lf 15503909063)) (node (lf 1925351) (lf 8781587002582412951560) (lf 1925351) (lf 1925351))) (node (node (lf 10182836931263069331460) (lf 3219847) (lf 9002983999846767853648) (lf 10182836931263069331460)) (node (lf 8929043885775664726162) (lf 123157382692916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1679437) (lf 738675560972320788) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 7674737325460087685134) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573028832560988168) (lf 963877532842246168) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542185) (lf 7379454319987958022172) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564352149) (lf 891820488761327684) (lf 14564352149) (lf 14564352149)) (node (lf 16443547829) (lf 129753378816036) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000343173) (lf 3244303) (lf 7305793448880598712356) (lf 10000343173)) (node (lf 127005338443943) (lf 963877534318641198) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564855) (lf 7379517376979811090472) (lf 1564855) (lf 1564855)) (node (lf 1663131) (lf 91268592222216) (lf 1663131) (lf 1663131))) (node (node (lf 42333143932939) (lf 3342663) (lf 9076770962947600744504) (lf 42333143932939)) (node (lf 59926403915789) (lf 109961632350236) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 698140414741495816) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 1153052355618258952) (lf 7852564549) (lf 7852564549))) (node (node (lf 12147925125) (lf 13087522846) (lf 9076897081329353392216) (lf 12147925125)) (node (lf 134702591025317) (lf 138551887888456) (lf 134702591025317) (lf 134702591025317)) (node (lf 112713566560397) (lf 1071941933532561430) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 90169885884436) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269787) (lf 878307490923020316) (lf 1269787) (lf 1269787)) (node (lf 106115288703145) (lf 7527082315773431414812) (lf 106115288703145) (lf 106115288703145)) (node (lf 1098999269451923604) (lf 936857584546742342) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986815065) (lf 127555697705016) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 2617368583) (lf 3522845) (lf 1153040262869221412) (lf 2617368583)) (node (lf 2751782921) (lf 1135007169977540662) (lf 2751782921) (lf 2751782921)) (node (lf 614467) (lf 9297942734051098345516) (lf 614467) (lf 614467)) (node (lf 16980353229) (lf 9002749773083725561864) (lf 16980353229) (lf 16980353229))) (node (node (lf 7527046286980775231620) (lf 3359067) (lf 8781587035567761784900) (lf 7527046286980775231620)) (node (lf 61026049777679) (lf 94569274638376) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 698139315498287116) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927751) (lf 8707836057283482812428) (lf 7449927751) (lf 7449927751))) (node (node (lf 87421443301511) (lf 13087801408) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407757334) (lf 6641584554839210524696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027415695) (lf 16375570548) (lf 14027415695) (lf 14027415695)) (node (lf 1958119) (lf 90170020102166) (lf 1958119) (lf 1958119))) (node (node (lf 1302559) (lf 878297595452440606) (lf 1302559) (lf 1302559)) (node (lf 1007679) (lf 7527028273677414498334) (lf 1007679) (lf 1007679)) (node (lf 135804250415303) (lf 1044949473161969744) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675347516) (lf 118760544075846) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248821441) (lf 129757942218856) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608610) (lf 918841537642201128) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4094074909) (lf 7379517371482252951582) (lf 4094074909) (lf 4094074909)) (node (lf 6510288921) (lf 1099009161364930670) (lf 6510288921) (lf 6510288921))) (node (node (lf 9740205152082650513412) (lf 3244337) (lf 8781541983078813581350) (lf 9740205152082650513412)) (node (lf 128104447402121) (lf 1008918479804039244) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 7896071250339426730030) (lf 1630279) (lf 1630279)) (node (lf 140752589652184) (lf 1153029265873731592) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 14161191059) (lf 3441009) (lf 8781623065464292442182) (lf 14161191059)) (node (lf 532525) (lf 100067235512366) (lf 532525) (lf 532525)) (node (lf 8560262138234951729288) (lf 828747553117241358) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047028777) (lf 9002749776382260445198) (lf 7047028777) (lf 7047028777))) (node (node (lf 13745439023113) (lf 774708756306296856) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 9298023787849274884120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101206729) (lf 1044926383417786406) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 1153022669743390742) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1089541) (lf 3383707) (lf 7969741127546529169444) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1135001672419213347) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592311) (lf 7527046293573482151976) (lf 4362592311) (lf 4362592311)) (node (lf 1007709) (lf 6051198663690790535176) (lf 1007709) (lf 1007709))) (node (node (lf 900812294652502148) (lf 3522881) (lf 7674728341350577111096) (lf 900812294652502148)) (node (lf 11611234443) (lf 109961363914776) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 7896071254737473241142) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 8560262102494514708488) (lf 1990891) (lf 1990891))) (node (node (lf 99516339626131) (lf 3441021) (lf 1153049061915164752) (lf 99516339626131)) (node (lf 64325255864357) (lf 112162400469046) (lf 64325255864357) (lf 64325255864357)) (node (lf 59928820162573) (lf 891797948303196180) (lf 59928820162573) (lf 59928820162573)) (node (lf 1071986469458493610) (lf 7969930266636251168782) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 119307280507017) (lf 1135014318682636312) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825639465) (lf 6641602571436743295004) (lf 3825639465) (lf 3825639465)) (node (lf 16443482329) (lf 972885279906660420) (lf 16443482329) (lf 16443482329)) (node (lf 7986667575) (lf 17181212708) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074117765) (lf 3277077) (lf 7969885242734605287460) (lf 11074117765)) (node (lf 100617059360903) (lf 864790088998453300) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 7896071247040891846696) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 114358336749576) (lf 8389402717) (lf 8389402717))) (node (node (lf 9887797121270128132100) (lf 3539273) (lf 1153052358839484472) (lf 9887797121270128132100)) (node (lf 130304812884133) (lf 138548935098396) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259970569) (lf 828747552714588168) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 114358605185036) (lf 16443580645) (lf 16443580645))) (node (node (lf 30238650343447) (lf 11544059948) (lf 9076897090125446414440) (lf 30238650343447)) (node (lf 9002857885867424759972) (lf 123159664394326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 130306960662733) (lf 13154607172) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413930598604) (lf 127553281785876) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1302683) (lf 918841536836894748) (lf 1302683) (lf 1302683)) (node (lf 7084382990303170461848) (lf 7527136358968959959068) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 48934106488855) (lf 1044943975603830854) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852597305) (lf 135252279214136) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 1153052357497307172) (lf 4765048839)) (node (lf 57727112241161) (lf 918839882200670272) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663171) (lf 7527136367765052981292) (lf 1663171) (lf 1663171)) (node (lf 6510338079) (lf 7674593206973476683784) (lf 6510338079) (lf 6510338079))) (node (node (lf 25840603750407) (lf 3539291) (lf 8560262135479863541828) (lf 25840603750407)) (node (lf 105015105872015) (lf 105564391079976) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107668906183) (lf 747682759690207244) (lf 128107668906183) (lf 128107668906183)) (node (lf 6912794663) (lf 7305586271203111387150) (lf 6912794663) (lf 6912794663))) (node (node (lf 118207768879239) (lf 13690830883) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015777091751) (lf 7527028270378879615000) (lf 105015777091751) (lf 105015777091751)) (node (lf 16040681671) (lf 747687708499165220) (lf 16040681671) (lf 16040681671)) (node (lf 909421) (lf 114359276273686) (lf 909421) (lf 909421))) (node (node (lf 10551960982613777399822) (lf 864777994370547742) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548467) (lf 6641602572536254922782) (lf 1548467) (lf 1548467)) (node (lf 118211661586583) (lf 1107999867945271376) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719085) (lf 134153707094086) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 134156257230956) (lf 1335429)) (node (lf 99517413531813) (lf 878297596391964716) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107741) (lf 7896071241543333707806) (lf 8389107741) (lf 8389107741)) (node (lf 14564384969) (lf 8707493781512778776584) (lf 14564384969) (lf 14564384969))) (node (node (lf 92919001325703) (lf 3359031) (lf 8781587019075087368230) (lf 92919001325703)) (node (lf 128105521160329) (lf 1008923970718318659) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736542807803314182) (lf 9298059828740921819182) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 843843) (lf 8707754990291166740488) (lf 843843) (lf 843843))) (node (node (lf 1220629) (lf 3252619) (lf 9076843028238220197958) (lf 1220629)) (node (lf 3691421747) (lf 117659421818926) (lf 3691421747) (lf 3691421747)) (node (lf 7181279307) (lf 972862741193359374) (lf 7181279307) (lf 7181279307)) (node (lf 128108541542568) (lf 7305658328797149446158) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 48929945346057) (lf 810737553325326360) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813337) (lf 9298122867041077215256) (lf 31339772813337) (lf 31339772813337)) (node (lf 1761491) (lf 1107976778201088038) (lf 1761491) (lf 1761491)) (node (lf 7852564533) (lf 1153052356557783062) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4630585349) (lf 3293449) (lf 9076545771971115532324) (lf 4630585349)) (node (lf 56628540203047) (lf 810743594935025710) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309023) (lf 7895990182247599030312) (lf 4228309023) (lf 4228309023)) (node (lf 1007691) (lf 8707529810309797806088) (lf 1007691) (lf 1007691))) (node (node (lf 9597722763) (lf 3227973) (lf 7969885253729721565240) (lf 9597722763)) (node (lf 15771984011) (lf 138548666662936) (lf 15771984011) (lf 15771984011)) (node (lf 40136939708425) (lf 7896125303430559924288) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 1153040260990173192) (lf 1990819) (lf 1990819))) (node (node (lf 99516339658901) (lf 3383707) (lf 9003056061838852423768) (lf 99516339658901)) (node (lf 93091568025198314593337380) (lf 109964048269376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100344827885064449117683724) (lf 10403102742) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693645) (lf 8781623034677966864398) (lf 7315693645) (lf 7315693645))) (node (node (lf 119309428007061) (lf 774708756574732316) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543129) (lf 7527046286976412385308) (lf 4362543129) (lf 4362543129)) (node (lf 16443449493) (lf 1071964473856475204) (lf 16443449493) (lf 16443449493)) (node (lf 16577781975) (lf 127554489745446) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221798021) (lf 3375385) (lf 9002902910864219226148) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 1135006073083625524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115624304824) (lf 8265042157312772997160) (lf 106115624304824) (lf 106115624304824)) (node (lf 8389369885) (lf 130851011411976) (lf 8389369885) (lf 8389369885))) (node (node (lf 95118293049477) (lf 3490125) (lf 8560181070686570725444) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 98966650126366) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57730333745161) (lf 972862740790706184) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 130851279847436) (lf 15906676933) (lf 15906676933))) (node (node (lf 47830836371475) (lf 11677491246) (lf 1153056760509939822) (lf 47830836371475)) (node (lf 9002857885867424645268) (lf 7526974227183351070744) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 130305886822541) (lf 13959913552) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 17181081620) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10478164980977407000588) (lf 1134992876326379548) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864792845495894168) (lf 9298059818845317169180) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 103367511432038939215151174) (lf 1071965571220619334) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693418338862825528) (lf 118760409858116) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 8560118003799113007142) (lf 13355786375)) (node (lf 31338833158153) (lf 1008911876090257472) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681079912863791333380) (lf 7896125292435443646508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332555800657) (lf 1153012773199069192) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1215997190170861574) (lf 3440993) (lf 8707908145663846449220) (lf 1215997190170861574)) (node (lf 1071961176664260774) (lf 123156577386536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 128107132035269) (lf 936833944040112140) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 107761669537806) (lf 15638257831) (lf 15638257831))) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 7527046284777389129752) (lf 135802102669463) (lf 135802102669463)) (node (lf 130855844004038) (lf 972867689868099620) (lf 130855844004038) (lf 130855844004038)) (node (lf 7315726417) (lf 130851950936086) (lf 7315726417) (lf 7315726417))) (node (node (lf 104464276209806) (lf 963857187447791646) (lf 104464276209806) (lf 104464276209806)) (node (lf 1564843) (lf 7527046288075924013086) (lf 1564843) (lf 1564843)) (node (lf 972895731106496662) (lf 1071975468972752984) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153060609204256956) (lf 127557308317776) (lf 1153060609204256956) (lf 1153060609204256956)))))) (node (node (node (node (node (lf 155653) (lf 17181884654) (lf 17181573200) (lf 155653)) (node (lf 417827) (lf 774711505823563816) (lf 417827) (lf 417827)) (node (lf 855787295240175770) (lf 7084333437505344225310) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 53332287348809) (lf 140751984877656) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 13355901063) (lf 3211559) (lf 8707745999584586399782) (lf 13355901063)) (node (lf 7046766601) (lf 963880277192015939) (lf 7046766601) (lf 7046766601)) (node (lf 15369576645) (lf 9297969756748374245422) (lf 15369576645) (lf 15369576645)) (node (lf 1585320401323098192) (lf 7305793433487435923464) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 10671480967) (lf 3162467) (lf 8560226107782356140102) (lf 10671480967)) (node (lf 4362461229) (lf 105564659515436) (lf 4362461229) (lf 4362461229)) (node (lf 128107668971721) (lf 1098963530625744908) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 130851414065166) (lf 16577781927) (lf 16577781927))) (node (node (lf 6715326495144419672198) (lf 16912449571) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 6715425574329711493144) (lf 135802505322663) (lf 135802505322663)) (node (lf 1712209) (lf 1107975678689460260) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 7305649325995941199894) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597575) (lf 3326211) (lf 17181818990) (lf 1597575)) (node (lf 99517413499013) (lf 878301994438541356) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 7896125284738862252062) (lf 12685058221) (lf 12685058221)) (node (lf 15101272217) (lf 7969633025762309292040) (lf 15101272217) (lf 15101272217))) (node (node (lf 110512261111941) (lf 3359035) (lf 9076770953051996094502) (lf 110512261111941)) (node (lf 1044936279962452104) (lf 86871619387416) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13490512007) (lf 7379517383576880857140) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 7969930263337716285448) (lf 1990885) (lf 1990885))) (node (node (lf 10182836931263069331474) (lf 3473785) (lf 8560262142076933308496) (lf 10182836931263069331474)) (node (lf 12282388627) (lf 109963242962996) (lf 12282388627) (lf 12282388627)) (node (lf 1925323) (lf 1107970730014720014) (lf 1925323) (lf 1925323)) (node (lf 1925227) (lf 1153022669206519822) (lf 1925227) (lf 1925227))) (node (node (lf 48932092846089) (lf 918817891968114712) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772715033) (lf 7895918118056491204636) (lf 31339772715033) (lf 31339772715033)) (node (lf 16309182611) (lf 1071957876786708536) (lf 16309182611) (lf 16309182611)) (node (lf 16980549861) (lf 114360215797796) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 4630683653) (lf 3293453) (lf 8560118002699601379364) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 918829992434565166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581247) (lf 7527082322370501181480) (lf 1581247) (lf 1581247)) (node (lf 1810587) (lf 7969669054559328321544) (lf 1810587) (lf 1810587))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 8707836081472738623544) (lf 7453250302387237781643)) (node (lf 3020201997) (lf 98966515908636) (lf 3020201997) (lf 3020201997)) (node (lf 48933166964745) (lf 85221278965768) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 1153051256106614792) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516339626117) (lf 10469531676) (lf 1153051261475323992) (lf 99516339626117)) (node (lf 103916265447589) (lf 112163608428616) (lf 103916265447589) (lf 103916265447589)) (node (lf 130306155323595) (lf 936833944711200790) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639757) (lf 1153052356020912142) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7969822186296669536392) (lf 878300893853155356) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719529) (lf 7527055294175667142684) (lf 106115288719529) (lf 106115288719529)) (node (lf 990910679371776148) (lf 140750642249755) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986913385) (lf 108863999754296) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 8781623046772594769956) (lf 2617319431)) (node (lf 22542605918217) (lf 918834384642531382) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441906360) (lf 6715398563727063498796) (lf 140750441906360) (lf 140750441906360)) (node (lf 1810637) (lf 7969732104954111623176) (lf 1810637) (lf 1810637))) (node (node (lf 918820095354028164) (lf 3490135) (lf 7969930296323065118788) (lf 918820095354028164)) (node (lf 3154436111) (lf 117658348077086) (lf 3154436111) (lf 3154436111)) (node (lf 114912455614661) (lf 1107970729612066824) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 1153029266142167052) (lf 1892455) (lf 1892455))) (node (node (lf 87421443301523) (lf 12885426211) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855654) (lf 7895918115857467949080) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8707854109071898083468) (lf 15838961772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958123) (lf 8707800032884510294036) (lf 1958123) (lf 1958123))) (node (node (lf 990895282651873428) (lf 774706001822973982) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1007677) (lf 6420223629252828135454) (lf 1007677) (lf 1007677)) (node (lf 119311441748167) (lf 140750776918086) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007723) (lf 135253084520516) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 548871) (lf 16510730430) (lf 134154915053656) (lf 548871)) (node (lf 1466531) (lf 819747494782369827) (lf 1466531) (lf 1466531)) (node (lf 4362575901) (lf 9297942726354516951070) (lf 4362575901) (lf 4362575901)) (node (lf 48934106505241) (lf 1108013062084804712) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 40134926082057) (lf 3326247) (lf 7674737338654227218470) (lf 40134926082057)) (node (lf 128104447402149) (lf 1135017070347386952) (lf 128104447402149) (lf 128104447402149)) (node (lf 125907840311429) (lf 8264961095818015064110) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345441489) (lf 8707745983091911983112) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1543675923) (lf 3391851) (lf 9076734941847163109446) (lf 1543675923)) (node (lf 532527) (lf 123156845821996) (lf 532527) (lf 532527)) (node (lf 8560262142083443769540) (lf 10403037198) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 860261) (lf 7305649321597894688782) (lf 860261) (lf 860261))) (node (node (lf 7896026205551489900678) (lf 878287699444989976) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 9297978751853001097240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510223433) (lf 891803996086911014) (lf 6510223433) (lf 6510223433)) (node (lf 16577880243) (lf 7305739397988488773654) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1335443) (lf 3482023) (lf 6789149506826970382372) (lf 1335443)) (node (lf 8412526040113757855906) (lf 918841537910636588) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16980091053) (lf 6641602578033813061672) (lf 16980091053) (lf 16980091053)) (node (lf 778333) (lf 9076437670186895654920) (lf 778333) (lf 778333))) (node (node (lf 900812293645844612) (lf 3408193) (lf 1153052357631524902) (lf 900812293645844612)) (node (lf 7181033515) (lf 98966247473176) (lf 7181033515) (lf 7181033515)) (node (lf 14430036103) (lf 7527172400960118521908) (lf 14430036103) (lf 14430036103)) (node (lf 1990887) (lf 9002947931467330224136) (lf 1990887) (lf 1990887))) (node (node (lf 86321931657363) (lf 3375485) (lf 9076770976141740277840) (lf 86321931657363)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (node (lf 44535388921869) (lf 747682760227078164) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726059) (lf 7969885230639977381902) (lf 15906726059) (lf 15906726059))) (node (node (lf 84122774184073) (lf 1008889885857701912) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 7527028272577902870556) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443400389) (lf 891820486613844036) (lf 16443400389) (lf 16443400389)) (node (lf 1135041812513980596) (lf 130852890460196) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11074084997) (lf 3293455) (lf 7969876235535350530084) (lf 11074084997)) (node (lf 100616656707719) (lf 1135002771931029550) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819226783) (lf 7896026211044618059816) (lf 12819226783) (lf 12819226783)) (node (lf 120960373571738) (lf 101164197019656) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 24740957888517) (lf 3408201) (lf 9003056044246666379320) (lf 24740957888517)) (node (lf 95119232770189) (lf 112160655638556) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120437257) (lf 10402988040) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 90169349013516) (lf 7852564517) (lf 7852564517))) (node (node (lf 6641530511650192507012) (lf 11275624488) (lf 8781713156148537688168) (lf 6641530511650192507012)) (node (lf 134702591025301) (lf 117661435084876) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510062301381) (lf 11007123492) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127590573) (lf 101165002326036) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 237595) (lf 900805692213452828) (lf 237595) (lf 237595)) (node (lf 106115288703129) (lf 7084369465202851627036) (lf 106115288703129) (lf 106115288703129)) (node (lf 1098999269854576788) (lf 936857582399258694) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986815033) (lf 129754720993336) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4764852231) (lf 3359007) (lf 8707908128071660404772) (lf 4764852231)) (node (lf 7046766631) (lf 1135014320695902262) (lf 7046766631) (lf 7046766631)) (node (lf 680003) (lf 7527082324569524437036) (lf 680003) (lf 680003)) (node (lf 14832738461) (lf 1153011673687425032) (lf 14832738461) (lf 14832738461))) (node (node (lf 918828892453707908) (lf 3391835) (lf 9002947964452679057476) (lf 918828892453707908)) (node (lf 96218744414351) (lf 95668786282536) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013063) (lf 698140415009931276) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449927719) (lf 1153051256375050252) (lf 7449927719) (lf 7449927719))) (node (node (lf 100615985504407) (lf 13423108168) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957927) (lf 6715371531134182948888) (lf 101717107957927) (lf 101717107957927)) (node (lf 16040730823) (lf 16510050422) (lf 16040730823) (lf 16040730823)) (node (lf 16040911023) (lf 101165136543766) (lf 16040911023) (lf 16040911023))) (node (node (lf 10551816850382935736334) (lf 810734798842003486) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 417835) (lf 7895963155152276619294) (lf 417835) (lf 417835)) (node (lf 119311441649815) (lf 1062963871671484496) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050675216444) (lf 127556637229126) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1106053) (lf 141304224555201) (lf 134155988795496) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 1134999476013858856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107765) (lf 7527091324072197799966) (lf 8389107765) (lf 8389107765)) (node (lf 5973286937) (lf 1108016360619688046) (lf 5973286937) (lf 5973286937))) (node (node (lf 79791760605869319544422404) (lf 3375413) (lf 1153030367398641702) (lf 79791760605869319544422404)) (node (lf 101716168319113) (lf 1135019267223158860) (lf 101716168319113) (lf 101716168319113)) (node (lf 56630687899719) (lf 9298023799943902789678) (lf 56630687899719) (lf 56630687899719)) (node (lf 140752589652176) (lf 7674737322161552801800) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 12013723795) (lf 3457393) (lf 9076770970644182138950) (lf 12013723795)) (node (lf 532521) (lf 105564793733166) (lf 532521) (lf 532521)) (node (lf 8560262142083443769480) (lf 882790748645785614) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 9076536752677232869390) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 31337759301653) (lf 774702703288090648) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 7896107267041817853976) (lf 1515577) (lf 1515577)) (node (lf 123709085556937) (lf 1062940781927301158) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566579) (lf 7674728322658879438870) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 872488965) (lf 3178761) (lf 8560036937906308562980) (lf 872488965)) (node (lf 1368103) (lf 1135001675037114412) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 7895981175048344272936) (lf 4362592303) (lf 4362592303)) (node (lf 778323) (lf 6124985639985762959368) (lf 778323) (lf 778323))) (node (node (lf 1138699) (lf 3547567) (lf 7969876246530466807864) (lf 1138699)) (node (lf 15772000427) (lf 112160387203096) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453701) (lf 9298023804341949300790) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925315) (lf 8707836055084459556872) (lf 1925315) (lf 1925315))) (node (node (lf 10537312403) (lf 3473789) (lf 8781713142954398154832) (lf 10537312403)) (node (lf 64325255864341) (lf 117659958689846) (lf 64325255864341) (lf 64325255864341)) (node (lf 59928551661581) (lf 936833944576983060) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 8707800029585975410702) (lf 1941613) (lf 1941613))) (node (node (lf 119309428007063) (lf 711654507528044572) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825639449) (lf 6715389547731715719196) (lf 3825639449) (lf 3825639449)) (node (lf 14832836757) (lf 1044942876092203076) (lf 14832836757) (lf 14832836757)) (node (lf 16577880279) (lf 101166210285606) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 13221601413) (lf 3162391) (lf 8560181053094384680996) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 918833285130903604) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441187619047702584) (lf 8265006128515753967656) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321693) (lf 118756383326216) (lf 6510321693) (lf 6510321693))) (node (node (lf 95118293049483) (lf 3293515) (lf 9076897063737167347768) (lf 95118293049483)) (node (lf 130303739076749) (lf 92369580261406) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333810761) (lf 882790748243132424) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241477) (lf 118756651761676) (lf 15638241477) (lf 15638241477))) (node (node (lf 47830836387863) (lf 11543273516) (lf 1153052362329145452) (lf 47830836387863)) (node (lf 9002857885867424759956) (lf 138552827412566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 130306155323533) (lf 13154345028) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930598572) (lf 129752305074196) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1269907) (lf 963856087936163868) (lf 1269907) (lf 1269907)) (node (lf 864792845495992488) (lf 7896071240443822080028) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 65426915254295) (lf 1044943973456347206) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852466233) (lf 17181376568) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 1153055656032239652) (lf 9597689991)) (node (lf 3825541157) (lf 918841539252813888) (lf 3825541157) (lf 3825541157)) (node (lf 1728707) (lf 7896071249239915102252) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 7969741112153366380552) (lf 6376054815) (lf 6376054815))) (node (node (lf 9961448981879698046982) (lf 3318163) (lf 8707836088069808390212) (lf 9961448981879698046982)) (node (lf 131404458746023) (lf 109962437656616) (lf 131404458746023) (lf 131404458746023)) (node (lf 119310502125705) (lf 828747552983023628) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040927463) (lf 1153003977508569102) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782161559) (lf 13690830915) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 6420241640352802766872) (lf 105015777091735) (lf 105015777091735)) (node (lf 13624729743) (lf 828752501791981604) (lf 13624729743) (lf 13624729743)) (node (lf 7449944145) (lf 118757322850326) (lf 7449944145) (lf 7449944145))) (node (node (lf 855771350710796430) (lf 878307491057238046) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548459) (lf 6715389548831227346974) (lf 1548459) (lf 1548459)) (node (lf 135804116164759) (lf 140751448268880) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224653533) (lf 135253218738246) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 135255768875116) (lf 1597573)) (node (lf 95119098552453) (lf 810742501865848876) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953559221) (lf 9298023791147809767454) (lf 12953559221) (lf 12953559221)) (node (lf 14564384921) (lf 5460875831733246869512) (lf 14564384921) (lf 14564384921))) (node (node (lf 110511187370119) (lf 3408183) (lf 8560262118987189125158) (lf 110511187370119)) (node (lf 828755251310133384) (lf 1135024762163740739) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 98531217821732469624815622) (lf 7896125293534955274286) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843811) (lf 8781541966586139164680) (lf 843811) (lf 843811))) (node (node (lf 15944596496403) (lf 3375481) (lf 9003074066341757288518) (lf 15944596496403)) (node (lf 7717969971) (lf 123156980039726) (lf 7717969971) (lf 7717969971)) (node (lf 12175328511995280900106) (lf 1044920335231418382) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1049465172316979368) (lf 7674593210272011567118) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 48932092846103) (lf 810731500307120152) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655861) (lf 6346391615862070296604) (lf 3825655861) (lf 3825655861)) (node (lf 1990867) (lf 882806692436803640) (lf 1990867) (lf 1990867)) (node (lf 13724936101522781798452) (lf 91270471270436) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1409392645) (lf 3326217) (lf 1153012775078117412) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 819750794189783086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228243487) (lf 9297942731852075089960) (lf 4228243487) (lf 4228243487)) (node (lf 614427) (lf 8781316786604770230280) (lf 614427) (lf 614427))) (node (node (lf 11476770955) (lf 3260741) (lf 9076689898154307928120) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 86871887822876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852103) (lf 9298077853035035983936) (lf 48933703852103) (lf 48933703852103)) (node (lf 8929278100447367282850) (lf 8707908112678497615880) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10537345173) (lf 10200834072) (lf 9076843038133824847960) (lf 10537345173)) (node (lf 93091568025198314593337364) (lf 112163071557696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100344827939109294114947084) (lf 738675561106538518) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 9002983963562884136974) (lf 8389501005) (lf 8389501005))) (node (node (lf 119309428007049) (lf 878296495806578716) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825541145) (lf 7895981168451274506268) (lf 3825541145) (lf 3825541145)) (node (lf 16443482309) (lf 1098986071620747332) (lf 16443482309) (lf 16443482309)) (node (lf 16577781943) (lf 130853024677926) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7231862348606289805445) (lf 3424537) (lf 9076689887159191650340) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 1135006070465912884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151800) (lf 9298059825442386935848) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843421) (lf 135249057988616) (lf 1843421) (lf 1843421))) (node (node (lf 112710479093893) (lf 3539277) (lf 8707755023276515573828) (lf 112710479093893)) (node (lf 1062952877763674252) (lf 100066161770526) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 99135754527527676485877828) (lf 1044920334828765192) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 135249326424076) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830836371463) (lf 13087653934) (lf 47830836371463) (lf 47830836371463)) (node (lf 1499191) (lf 6346391613663047041048) (lf 1499191) (lf 1499191)) (node (lf 8707854109071898132676) (lf 14496784472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413527748780) (lf 7305649324896429572116) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10478164998020038606868) (lf 1135014318951071772) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864792845361676440) (lf 7896125283639350624284) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 103366625961301253300994070) (lf 1098987168984891462) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1693418338862694456) (lf 127556503011396) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 10134610055) (lf 3260709) (lf 1153022670817132582) (lf 10134610055)) (node (lf 57728185999397) (lf 1135012667535654947) (lf 57728185999397) (lf 57728185999397)) (node (lf 11953940559313576148996) (lf 9298077842039919706156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 12986944728738600517712) (lf 7231952413996934955016) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 96217938911371) (lf 3473761) (lf 1153051260133146692) (lf 96217938911371)) (node (lf 1071952929991475342) (lf 138549740404776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912455598217) (lf 972862741059141644) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 114358739402766) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615985488007) (lf 14362894422) (lf 100615985488007) (lf 100615985488007)) (node (lf 100617327796375) (lf 7895981166252251250712) (lf 100617327796375) (lf 100617327796375)) (node (lf 114362766901390) (lf 1044925283906158628) (lf 114362766901390) (lf 114362766901390)) (node (lf 893033) (lf 135249997512726) (lf 893033) (lf 893033))) (node (node (lf 855771350710796430) (lf 963877533244899358) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564827) (lf 7895981169550786134046) (lf 1564827) (lf 1564827)) (node (lf 1108004270019068054) (lf 1071975466825269336) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153060609204125884) (lf 129756331606096) (lf 1153060609204125884) (lf 1153060609204125884)))))) (node (node (node (node (node (lf 548869) (lf 140753999085758) (lf 127557845188696) (lf 548869)) (node (lf 1351843) (lf 878296496611885096) (lf 1351843) (lf 1351843)) (node (lf 1548349) (lf 7379481342685233922078) (lf 1548349) (lf 1548349)) (node (lf 6510288983) (lf 1062977065811017832) (lf 6510288983) (lf 6510288983))) (node (node (lf 13356032135) (lf 3227943) (lf 8781532975879558823974) (lf 13356032135)) (node (lf 57728185999369) (lf 963880284506996808) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490495621) (lf 7084369475098456277038) (lf 13490495621) (lf 13490495621)) (node (lf 123709890961617) (lf 7674728314962298044424) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11745222791) (lf 3309923) (lf 8707800060372300988486) (lf 11745222791)) (node (lf 385069) (lf 109962706092076) (lf 385069) (lf 385069)) (node (lf 119311039013001) (lf 1107970729880502284) (lf 119311039013001) (lf 119311039013001)) (node (lf 15503777959) (lf 135249460641806) (lf 15503777959) (lf 15503777959))) (node (node (lf 7895918115861830975622) (lf 16912449603) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 7084360455804573614104) (lf 135801968320663) (lf 135801968320663)) (node (lf 53331750395977) (lf 140748495478820) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662547) (lf 8560027923010472411158) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1204363) (lf 3350935) (lf 135256305746036) (lf 1204363)) (node (lf 125906229502117) (lf 878307491996762156) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058205) (lf 9298077834343338311710) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 8707502788712033533960) (lf 14564270233) (lf 14564270233))) (node (node (lf 110512261243017) (lf 3391803) (lf 8707908129171172032550) (lf 110512261243017)) (node (lf 1400875) (lf 92369177608216) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 7527091336166825705524) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 8560226073697495678984) (lf 1876163) (lf 1876163))) (node (node (lf 10182836929063844724740) (lf 3539321) (lf 8707836094666878156880) (lf 10182836929063844724740)) (node (lf 16308953267) (lf 112162266251316) (lf 16308953267) (lf 16308953267)) (node (lf 1663115) (lf 698140415546802196) (lf 1663115) (lf 1663115)) (node (lf 109412288176133265261412394) (lf 7674728318260832927758) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10330573028832560988180) (lf 918841536568459288) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655849) (lf 9297870667660967264284) (lf 3825655849) (lf 3825655849)) (node (lf 14564352197) (lf 1098979474550980664) (lf 14564352197) (lf 14564352197)) (node (lf 139104664461493) (lf 118758262374436) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630814725) (lf 3162383) (lf 9076626836764408348708) (lf 4630814725)) (node (lf 100617059377319) (lf 918841538044854318) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292335) (lf 8264952085320225423400) (lf 12819292335) (lf 12819292335)) (node (lf 1728715) (lf 8781325793804024987656) (lf 1728715) (lf 1728715))) (node (node (lf 1155085) (lf 3227975) (lf 8781623057767711047736) (lf 1155085)) (node (lf 7315234853) (lf 100066027552796) (lf 7315234853) (lf 7315234853)) (node (lf 57729259986953) (lf 698134917183275016) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 9003083039456151584776) (lf 7315693637) (lf 7315693637))) (node (node (lf 10537312389) (lf 13087506460) (lf 9076870059731589120088) (lf 10537312389)) (node (lf 103916265447573) (lf 117661166649416) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912724082829) (lf 972862741730230294) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127639725) (lf 1153056754067488782) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 972878684850667656) (lf 878301993364799516) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719513) (lf 7895990175650529263644) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098999269854691476) (lf 140750642962500) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986913369) (lf 114361557975096) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4764803079) (lf 3440925) (lf 9002983975657512042532) (lf 4764803079)) (node (lf 57727112241189) (lf 963870381587324982) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 7084333445201925619756) (lf 565315) (lf 565315)) (node (lf 2072797) (lf 8707601867903835865096) (lf 2072797) (lf 2072797))) (node (node (lf 918828891447050372) (lf 3539287) (lf 8560226106682844512324) (lf 918828891447050372)) (node (lf 7449468967) (lf 123155906297886) (lf 7449468967) (lf 7449468967)) (node (lf 119310502125765) (lf 140747891343368) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 7674737324360576057356) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615582834835) (lf 12886237248) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 9297870665461944008728) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027415751) (lf 15973179502) (lf 14027415751) (lf 14027415751)) (node (lf 16040943791) (lf 8707908119275567382548) (lf 16040943791) (lf 16040943791))) (node (node (lf 990895282651873420) (lf 878296495940796446) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516147) (lf 7084306415907579953182) (lf 516147) (lf 516147)) (node (lf 135804250415315) (lf 972891879123910736) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 17181474884) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 155659) (lf 17249050849) (lf 135254426697816) (lf 155659)) (node (lf 1351717) (lf 819747495654899752) (lf 1351717) (lf 1351717)) (node (lf 8389140541) (lf 7084360459103108497438) (lf 8389140541) (lf 8389140541)) (node (lf 5973401625) (lf 140753058881640) (lf 5973401625) (lf 5973401625))) (node (node (lf 9740061028098481635332) (lf 3162411) (lf 7969885243834116915238) (lf 9740061028098481635332)) (node (lf 101716168335497) (lf 963882476215304259) (lf 101716168335497) (lf 101716168335497)) (node (lf 15369543813) (lf 9297978763947629002798) (lf 15369543813) (lf 15369543813)) (node (lf 1153045214430691536) (lf 8781532959386884407304) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 10134659219) (lf 3244399) (lf 8560262136579375169606) (lf 10134659219)) (node (lf 4362444841) (lf 138550008840236) (lf 4362444841) (lf 4362444841)) (node (lf 7969930299079227113608) (lf 738675560569667598) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 860233) (lf 7969732108252646506510) (lf 860233) (lf 860233))) (node (node (lf 7896026205551422750854) (lf 711652308504789016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 7527136356769936703512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14027432137) (lf 936839992360697894) (lf 14027432137) (lf 14027432137)) (node (lf 16309182643) (lf 7969822184643240591382) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1597587) (lf 3514795) (lf 7231871364596804927524) (lf 1597587)) (node (lf 8412490009117514285188) (lf 963864884029186092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091037) (lf 6715389554328785485864) (lf 16980091037) (lf 16980091037)) (node (lf 761939) (lf 1152999579059339272) (lf 761939) (lf 761939))) (node (node (lf 7379454317793297612932) (lf 3440961) (lf 1153055656166457382) (lf 7379454317793297612932)) (node (lf 90068884478223274941366282) (lf 100065759117336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503777927) (lf 7896125296833490157620) (lf 15503777927) (lf 15503777927)) (node (lf 1892547) (lf 9076734907762302648328) (lf 1892547) (lf 1892547))) (node (node (lf 99516071190675) (lf 3391869) (lf 1153040265822011472) (lf 99516071190675)) (node (lf 64324987412501) (lf 105565330604086) (lf 64324987412501) (lf 64324987412501)) (node (lf 59928820162629) (lf 828747553519894548) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 8707754993589701623822) (lf 16040943819) (lf 16040943819))) (node (node (lf 101715094462613) (lf 1134996726496591896) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543157) (lf 9297915703657241051164) (lf 4362543157) (lf 4362543157)) (node (lf 14161584277) (lf 936856485035114564) (lf 14161584277) (lf 14161584277)) (node (lf 2023543) (lf 134151425392676) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3178773) (lf 8560172045895129923620) (lf 13221568645)) (node (lf 127005875314855) (lf 1135014320159031342) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564847) (lf 9297978760649094119464) (lf 1564847) (lf 1564847)) (node (lf 1810525) (lf 107761266884616) (lf 1810525) (lf 1810525))) (node (node (lf 42334217805837) (lf 3424585) (lf 9076843020541638803512) (lf 42334217805837)) (node (lf 130303739125925) (lf 117658213859356) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745221) (lf 738675560167014408) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 107761535320076) (lf 6778560549) (lf 6778560549))) (node (node (lf 1237015) (lf 13087604776) (lf 9003074085033454960744) (lf 1237015)) (node (lf 134702322458773) (lf 123158993305676) (lf 134702322458773) (lf 134702322458773)) (node (lf 130306155323589) (lf 11141341222) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 114359142055956) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 253979) (lf 900827138327379996) (lf 253979) (lf 253979)) (node (lf 101716973658265) (lf 7527091322972686172188) (lf 101716973658265) (lf 101716973658265)) (node (lf 1761367) (lf 972886381565771846) (lf 1761367) (lf 1761367)) (node (lf 7986683961) (lf 130854232637496) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 2617434119) (lf 3408159) (lf 8781695104366632828964) (lf 2617434119)) (node (lf 31338833174537) (lf 900825483422752832) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 9297969755648862617644) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 7231871349203642138632) (lf 16980353181) (lf 16980353181))) (node (node (lf 1171471) (lf 3473755) (lf 9076734940747651481668) (lf 1171471)) (node (lf 131403384971431) (lf 98967321215016) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035271) (lf 10403020812) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798663) (lf 1153052355886694412) (lf 7986798663) (lf 7986798663))) (node (node (lf 118208171548823) (lf 13422362691) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107957911) (lf 7084306412609045069848) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027382927) (lf 2097307) (lf 14027382927) (lf 14027382927)) (node (lf 1958063) (lf 107762206408726) (lf 1958063) (lf 1958063))) (node (node (lf 10551960965571011592206) (lf 819741998096760862) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94905178124558540946620442) (lf 9297915704756752678942) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804250415255) (lf 1071971070926241872) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050138345532) (lf 129755660517446) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1138821) (lf 141304157438144) (lf 135255500439656) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 783720904101576748) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094009373) (lf 7379562407478526738462) (lf 4094009373) (lf 4094009373)) (node (lf 12691792317210438467608) (lf 140753461534830) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 9740205152083657170950) (lf 3391797) (lf 7969930279830390702118) (lf 9740205152083657170950)) (node (lf 128105521160357) (lf 1135019264605519939) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027736550504451858498) (lf 7527172397661583638574) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 140752589619408) (lf 7969885227341442498568) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 14161207443) (lf 3482023) (lf 1153040265150922822) (lf 14161207443)) (node (lf 1369129474180087848) (lf 109962840309806) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 8560262142083443753096) (lf 891797947900542990) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 1153011674090078222) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 48929945346069) (lf 783709902542848024) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558581) (lf 7896125281440327368728) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159329734856) (lf 1071947981182058534) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852679221) (lf 7674737329858134196246) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1409359877) (lf 3211529) (lf 8707610890496253411364) (lf 1409359877)) (node (lf 30239724216359) (lf 1135001672419401772) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592287) (lf 9297933724652820332584) (lf 4362592287) (lf 4362592287)) (node (lf 778315) (lf 7305577260705321746440) (lf 778315) (lf 778315))) (node (node (lf 1006739467) (lf 3178821) (lf 1153029269094957112) (lf 1006739467)) (node (lf 11745452171) (lf 117657945423896) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964805) (lf 7896107283534492270646) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925283) (lf 8781623031379431981064) (lf 1925283) (lf 1925283))) (node (node (lf 12147925139) (lf 3506557) (lf 9003074071839315427408) (lf 12147925139)) (node (lf 64324987297813) (lf 123157516910646) (lf 64324987297813) (lf 64324987297813)) (node (lf 100344827939109294114947140) (lf 1044920335634071572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501035) (lf 8781587005880947834894) (lf 8389501035) (lf 8389501035))) (node (node (lf 101715094446217) (lf 878288799225069596) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953443865) (lf 7084324429206577840156) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443449541) (lf 1044942873944719428) (lf 16443449541) (lf 16443449541)) (node (lf 16577880247) (lf 114360350015526) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074183301) (lf 3211543) (lf 8707755005684329529380) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 963869282075697204) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 141300197744825) (lf 7527172394363048755240) (lf 141300197744825) (lf 141300197744825)) (node (lf 8389369933) (lf 127552476479496) (lf 8389369933) (lf 8389369933))) (node (node (lf 112710479093899) (lf 3391821) (lf 7674737355146901635140) (lf 112710479093899)) (node (lf 846771849111306380) (lf 94568603549726) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933703852041) (lf 891797947497889800) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241445) (lf 127552744914956) (lf 15638241445) (lf 15638241445))) (node (node (lf 47832447000599) (lf 13087637548) (lf 1153055660864077932) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 138553498501216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 130306960629957) (lf 13288824902) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 134150351650836) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269899) (lf 963877533110681628) (lf 1269899) (lf 1269899)) (node (lf 864792845495992472) (lf 9298023790048298139676) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 65426781003799) (lf 1062958374113345606) (lf 65426781003799) (lf 65426781003799)) (node (lf 7047159865) (lf 108864805060676) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 7674674288259443916838) (lf 10134560903)) (node (lf 2751766537) (lf 963875879145439267) (lf 2751766537) (lf 2751766537)) (node (lf 1613893) (lf 9298023798844391161900) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 8707610875103090622472) (lf 1843297) (lf 1843297))) (node (node (lf 1215988393071165446) (lf 3375457) (lf 8781623064364780814404) (lf 1215988393071165446)) (node (lf 131403384938639) (lf 112161460944936) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147913) (lf 882790748511567884) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 90169483231246) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985488019) (lf 13691805772) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 6715389545532692463640) (lf 101717107859607) (lf 101717107859607)) (node (lf 16040681615) (lf 882795697320525860) (lf 16040681615) (lf 16040681615)) (node (lf 909417) (lf 127553416003606) (lf 909417) (lf 909417))) (node (node (lf 87421510402190) (lf 900806791725080606) (lf 87421510402190) (lf 87421510402190)) (node (lf 1548443) (lf 7084324430306089467934) (lf 1548443) (lf 1548443)) (node (lf 135804116066455) (lf 1044953871208480856) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653501) (lf 17181491270) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 17181802604) (lf 1138823)) (node (lf 125905692598437) (lf 810742495423397932) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559213) (lf 7527172388865490616350) (lf 12953559213) (lf 12953559213)) (node (lf 123709622509721) (lf 5534662808028219293704) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110512261111943) (lf 3424567) (lf 8707836071577133973542) (lf 110512261111943)) (node (lf 1044936279962468516) (lf 1135024766928781398) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12027736550504384708614) (lf 9298077843139431333934) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 106994141370981130044981282) (lf 9002902895471056437256) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 29139004465171) (lf 3408249) (lf 1153051260267364422) (lf 29139004465171)) (node (lf 12282405043) (lf 138550143057966) (lf 12282405043) (lf 12282405043)) (node (lf 1679563) (lf 1062934733740933134) (lf 1679563) (lf 1679563)) (node (lf 1049465172316979368) (lf 7969741115451901263886) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 31337759285257) (lf 819738699561877528) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558569) (lf 6420178592157042720796) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728659) (lf 891813891691561016) (lf 1728659) (lf 1728659)) (node (lf 16980549875) (lf 101166076067876) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 2483134469) (lf 3178765) (lf 7231952429390097743908) (lf 2483134469)) (node (lf 88859811120685952419553314) (lf 878301994572759086) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575607) (lf 6715425583125804515368) (lf 12953575607) (lf 12953575607)) (node (lf 104576584825608356753915930) (lf 82472499068936) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13624254603) (lf 3293509) (lf 1153030368606601272) (lf 13624254603)) (node (lf 1417261) (lf 92369446043676) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 9298122889031309770816) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876069) (lf 9076842994153359736840) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190661) (lf 10201096216) (lf 1153049062452035672) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 117660629778496) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 100344827939107644646129676) (lf 747682760361295894) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389500973) (lf 9076770939857856561166) (lf 8389500973) (lf 8389500973))) (node (node (lf 828746454143238280) (lf 783715955829489692) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719541) (lf 9297933718055750565916) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832672917) (lf 1098986069473263684) (lf 14832672917) (lf 14832672917)) (node (lf 16577650871) (lf 135251071254566) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1105927) (lf 3490073) (lf 1153030367264423972) (lf 1105927)) (node (lf 1384489) (lf 864791188308672547) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 7896125290236420390952) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101305037) (lf 17180983304) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552835717) (lf 3359063) (lf 8781541999571487998020) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 105563719991326) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99135164195684672269221896) (lf 1062934733338279944) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 7674584201973245181964) (lf 16443547845) (lf 16443547845))) (node (node (lf 47832447049751) (lf 12080144436) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 7084261376612771282968) (lf 31339772698647) (lf 31339772698647)) (node (lf 8117504253868195217548) (lf 14496522328) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 7674728321559367811092) (lf 1957999) (lf 1957999))) (node (node (lf 10478164998020038606860) (lf 878294296917508126) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516157) (lf 9298077833243826683932) (lf 516157) (lf 516157)) (node (lf 103367511432038939215151126) (lf 1107994370387132486) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338057388088) (lf 129755526299716) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 7305793449980110340134) (lf 11208351879)) (node (lf 57727112224777) (lf 1135012667535679552) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940561512599404548) (lf 9298122878036193493036) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1585320401457348696) (lf 7305739390291907379208) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10671480971) (lf 3490145) (lf 1153052359644790852) (lf 10671480971)) (node (lf 1071961176664260750) (lf 95669054717996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 128107668906181) (lf 1044920335097200652) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 118756785979406) (lf 16040911047) (lf 16040911047))) (node (node (lf 118208171532423) (lf 15033172003) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968418983) (lf 9297933715856727310360) (lf 135801968418983) (lf 135801968418983)) (node (lf 130855844003982) (lf 1062939682415673380) (lf 130855844003982) (lf 130855844003982)) (node (lf 893009) (lf 17181098006) (lf 893009) (lf 893009))) (node (node (lf 303139) (lf 1008893184392585246) (lf 303139) (lf 303139)) (node (lf 1466539) (lf 9297933719155262193694) (lf 1466539) (lf 1466539)) (node (lf 1108004270018969750) (lf 1098997064589541464) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060608667254972) (lf 130855843250256) (lf 1153060608667254972) (lf 1153060608667254972)))))))
set_option maxRecDepth 524288 in
private def p38559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x840c452e7a5ce4ba47d4827b1f954ba613f82871f3d4b9e72b8e4d04fa3922814d0291f660cdc7ad439987620e641d58b88877b0ef41dc8b86a5cb147c2be475d821e05323acc65d0c461a42351c75d0d461d62971c5810af6030c08552e18cd2078a96fc5af0c994b763c287aca5b71e1436f87ac83f70fdc1f881faa5b303fc01852d78ebe15ea12ec449089a097296ac44707114b4e35d8030a5a3043c0c341e783a2079a10ac1ff007e0b2c10a41e78cd2079a967c14906a94b3605d810aa59702ec07352c9a36610143c6832aa347074c8d1864ca58f04d495e52c584124b0e382825ca58311048fb52bf8cba1a4244fc923113d4af63349164a5770b6417082b301c947c622691f0a57307440f352b78176039295ac1d703a20392959c20b056600c2945c06725154ac68b883d102994abe1b08242a55b110422d48c3906a206e40d88c309354aae2ce8790a553008c35e52a78de6126e234849aa29701642e350d5a1aa1f4c3e890caa1ab43543eb914aa54b11a4039849ca54701940398e9ea5430c7c202529f8f921f1c861529d87ee100c16b529b84121c0435e529984864a5e4418834a52b140c38c5293851e1c0403c8258a523024c43cc879251f24ac41b48939236224a946c5a70c994a2e234849b2513024c943c8c3125220d2942c2b105f14a0e3b7810b0af94a0635e878b0c9949fe33b8816a4fb13fc38c527b8dea1c6a93cc5b324b124be0ff91d9043120a6497882911f219fa93bc40d08a9248649987dd105720ac4905275881e1faa3f4c6530fd111ee233847a892f11a424b527390ee49c649488c2a4df49bc7dd82611f5149be13c826d1f3949b6322864b0abd49ae0ff82148fd71f8c3f5526980ee02aa933c281154d16a62d4864ca4cb01d403d857c8fd31f8c3f452638fc610543f552618dea1c6292fcd6d1aba1f2c6b0525d88ce1b04265847aa4b7210c43d52598a3e157a92bc7870c99495619886c30086085a929c2b10182042a928c7a90ff907f60b781fc81db114440540e981d2005c07651838892460a927c6650902157a926c7bf1011492e0e7843b02a607c2924c7a50f3e1af2923c4190e861fba318c8ff120222c20fcc1d303f11506222881310121bf421186610ffe1ca4232453b8a7618c42a052459026490e222880aa483177c91fc8e310e148f633587fe903f14943b2880b07f61cca232c7fd0ffe1e1436c86bc88c7081c02686e106960a5411840b388ca0fc423140b181660054058481d8026207c40e4547817e151c073485d9246217291dc44f101948e610483770522096a91bc6c3042948562389214a46b15b478252338b3617f2918c5eb096116f62d685bd0c9948be06082ed021548b61bd87c2a45719942b05229863e0e2a913c46f040e016c01852258b361932911c6650c9921464958850a443159c2f9864ca43f3484326521d8dc6016c24848bf91ea22fa90dc92b10f148663c287c2a42f0e5c5b552158bda13b4258521382221012440c5eb0f85209e4138880818b075c06252118cbe147c2c8855ea41f087401851ff8ade15b417f483190ea1a04418890290db47fc436520d8dba1d5a905c25d0e021c1440652098e0a096a903c20904b9481608a8184a407043c0c248698cc621a2900c42b03c947fe49d88f6a3fb051c09a8030a3f704c40a08030a3f31acc3d651f785620bfa0f2c66903c947d633285c4a3e7477434051f183a604240fd51ef8ede202a8f6c2090e0e09728f5c42108c147a62cd85caa3cf22ec421c91b108547962118460a3b707448ed48bd824e22f4429c91110a5478e49588b8a3c31c1c12d48df9276237a8efc86511f147768bc88f891cb240447248e39056238a8e7c1d1239d476e21081e6a3b322fc47a887ea3af19ac2b151d5883e46c2474c8b9125623a28b5c66d22d5473e33791cea3a70ac48d251d1861a2c5a8e7c42f03cd47363cc84150fd9472e15882faa3931bdc38c51c785621d3c10f82d8a38b1b4c3d686ad0e311c8e39187d10fa63f22391cfcb0faa401a390c7210d421c8a8e1cfd1201a1f5c80a51c1905e24da48ac0c70e6a46c2416c82d1229466620b9198a37f45e48d551bd883e116a8d5c413235546ee1e8845aa3730f348b751b787fe0c0a8dac0dd03cd46ce105820d080946c615882dca35f10b43a88800a30f1f8c8c351ad8f8e1f1480348339066226c1b351ab8fc6196c3cc87eca35310cc8c451a7a31e1152447c8ad10cb24c443242af9036223c15751a58436109416b51a3822e07e28d0c8ad112f24c444b519f88e611d4326496d92e225b4018519d891600c28cdc11b0f26171a8ccc65b0e7e1fba8cbc31f232b0ac42128404a327073432d81dca3230c4c583518fa2f222b28c6c427027645928c5c83311be177a8c4c31b06cd461e32d87eca30b050c0e4518383a605b40fc518190ee220e4948882916720c445949059036241434f517f821e00c28bec1d303f545ee2cd85c6a2f324c44975177915645d649d886c90e724044395173818e0b728b8c3cb22df107422d516d884a0b628b5c1d101c221a621581e6905f20bc4345169885e19bc0f2c1d1027a07928b3c6b30d56074c0fc816f02da1f0a8b2c1d103c9458e0e68655081a07728b0c1cf0ce610dc0f84685814e0722341c6850c5a1a0a8afc733080619328aec5250af5) (ReplayFast.packedGroup 6 0x470e078881ca36b01cc99151a9832e4d3a8ccc26f253124ee30a935a9263082490547238e46470a495c46f275124a6030938292470194992491788de4c1a486c4692609242e3e2929e921307fc91b49078fc6491a2a0c5412489240636a927c83bb07340ee41ed839e07b20f9c1cf03e523fe33691b48fe31f8c3f8421383fe084a10cc1ff043108460ff8210842f07fc10b41df839a077a0ecc1cd03b1076e0e681da88f3119c23c447f88ce11fa47ac397235107c60e781f083df073c0f742458402091211ec20104791276234849c84830804120423f840208fa479c7e3233123c63f191cc8fdb1f8c3f6449f88d2127a3f7c7e30fdd22d626793a0914722d44514875916a21d2435c8b510d5218645a8860914f240445348db920223fa454c90111b5217e480885e904b22a4412483d915220f228ec8f50a39208e47a8822919323d4464484d91ea2132422c8f51089236648b88d891a3245c46848cf9246233a44cc923113123be49888ee904324c441043ef92620fba46bc93111ad1c9e49d872691ab24ec46a489b9276226a420c92b1081206649488188e4f242c39348ef921a1c9a34fc9090d3d23b6483869e8c7f23cc31f48eb91de18fa46ac8eb0c7d229e478863e904323b431f451d91aa14721f7c8a707dd004e41080129033206400948239046004a412c82500254b860e892e0a67f01b499f53ab8cc61a42993c619257d4bc60de92f0a54f01cc993439188e20e4212ec20904b908563648214a4ab01cc95341fd83a607f213ec27d24a946f622091bca42b021490a522f80fe48ba434c1d110d104660ea8118857b082c15e42598412096212bc20904ad07860e881e083c707440f141e983a207a2119c207046508c61038230845b081c116422f840e08ba12ac20904a912c623884b086570834195422b840e08aa0fbc1d303ed07d60e981f4a30f106c8c3449188de1242904c08324114dd63819374a473020c91c524d889649328f6c08723d94876237921ca35f19ac8d753a98aa212429d3c3ff07f60e2a9d2c59b0bf149e60b2803085c31b6493c42db85b60fd417053a3899e4e129d0c04527094a4e3948752a32f190c2be45598db6156217ac447232d096e147807904124a4c38082ef05ea096a9cfc079051e4cca446c8a91119096e12d939d86da10129cdc51f0ac14e66394915ca72f1bf439486bca41308241c39208a72b191c300539384120de43828256a723147c2bd533384124cca9c3c32d024d4b7e23493868b7f16fc96f538f84020bac120447d88ce11f2995c4670d824caa121c20104854b0e0418209070e4b0a9c6c6e70935478610491e0a71700dc0d08094a713040401853878ba61272987c201261d4e1623386c108f947861bb91e0a7071ba49925381817e1932999c70526654dfe395864ca6fb1b6439487f30ea54dee3b7923aa6f322e404a536f836e4dba9bbd297011d4bde04292f68b5716ac326537588e202142fb84b090b301bc42c53738cca171a48dc51f0c99211e4948846921f246c4874347836a0d1a9b8c1b926df012c057536d816a03e2452c93b114a0fba2b2c6650ac94cd637c9334a64b08041359324a6d71b4404b5369907a22a4465849988d212629b3c1b9009602aa9b2c7c306ba4c6e039931b264d4d8e10491e08b9b06b405745c98b9219042e65361866a2ab29a5c07326954c6e98d888ca6bf107c16b535d8da649ea90cc6f724314d6e379807308d20ea43079327262212729acc49b26af03e442588c6a6ab1b4c9a9c6f70e354c2e379807326154d4637d8293266f140c99b534f808a043423e8163116e21564948854a69b191c2fc455988de01542ac43478bde0dec0c44343868e0d0c202534ba6324c4404c531da63a02529a4c51f0afd02661008098a68f1e3420252f78df211c427992f6a68b1abc3588030a6234c44464534388e21b4402a84e90ab3156c248454b8ab2152c32653358daa4cd29a0c5f10c9948c623886f709e648c299fc6eb09351e26033849a870b1e24202437f86fe0e14202533d8d324a2a99dc37508094ce6104825aa66f1b5438f52af8402019404cc6f1255d025e39487568003025c0008098a66b13a438c533386f2096a998c6f325154cbe233932aa51f0ae420248b9a51e22e2996c03b26194cae01d847ca6530804378836304854c9e10086f3048548e637d9238a53308040cc835f2532025a992c2e504814c8e23482010de6090c24e932186ba4c7e2e787c2a63b20f498dc8a911964a9a98cc4690dde174424e531788a207e298ac59b0c014c4e8f188c4a6174c2c446531191ea222a2f4c5e90c994c3e1738240a61b119c365847ca61722a4465849aa613187491953078f0a1b7c35e491186c6244276fc039006a3b7a982c6ef0bb21272981c095107723d441d5301836601dc05743918e0601ec258438f871e0fe41c852ff80924b2a97ec6d30e3d49560ff92549223080448852798fe649e43a952fb888a46e297cc8871097246c42552f78bda12c297ac019002a0612979c015030d2446374806f04852166100810d032a0d7c12181631112244442c52f18536142c058435b8442052c1abc35b07e60d5a977c4a10bf1478604391e0a5db04f433485c6a3df113c8f752eb89f61b5438c52e9889620220c6c18d1e9a06847e4418d833e06947a84189831a)) (q (ReplayFast.packedGroup 6 0x12cc7ae93c504da3ea207dcc2101f53e0e36380b700820b2406991e708f53d765b0904d27813c2e221917c984307ac94f824483733e745b081b9037a06dc61084f70a064c8a65bc6f520d530860dc81bd27423e9a0dccb611e1612cc0dc850b09ee3e0c7ae41b980d612cc82293b5208a01ac7d284b324ba412c610847709ea06e49e69055196e4f4292ecaf90c0e4972816d02d1f6548667d892191f5d413627b8fa2a097413427a904aa09b414c275904c984341846109042a7433ea47d287cb26cb3ec47d988030eea3eb292ec603257e2bea816d02d0b0141ae368871aa0bb112c20250418cc21fe281dc86522c540b64018fb09e2b0dbc0c54f13869a170a787c8d510c53c2e5b084b304be4f0428584f70e2a0a6c785902d20661f3c81d8f8720793c2e7ae8f0b1e1e3c343ea87cf1e263c543c293649ebb01ac7ae93b520a53d769e290410f9e41747ae50658cba1712825c5012095417682f8f87900616027c2c7811f493e063098607156d3d7603593b520b93c469389254996f221444591e31192495482593a11eb930863e6906920d6200c3ba906498271ca448b4b6196c23e049dd93c097d304dc08c4b95808249725b0cef71f3a2fa47c08f111f0e3dac92a88cb111a1bcc0368b6103ee304c1ae8c2096c32e545b0815f18430b941224be997d24f747d14c13982630840a98cb69827055c0aa8c1297d33bdc7888f8727a63e147c093c724de2fa29e3d3d31f0e097c9e34b6183ee2d825f4d3d527de2dc462c815517d14f565b88c5902ae312a9e9c07b27ae3ea43bb8faca7a30b9412053bb852602c27c3cf870e424eea9dcc04f26c31b542484f879f4a3c449dc93bb1f023e1c7b5829b27d616dc2dc83571f3e3d2c9b08faea79b1ba43799054a6c306549b053bd863e0d4a9ddcfa527724eea9d8c2e527614ee603d91cd27ae12c43508fa527a2013c9e94f898dee1c7a7c3cfa5277201ec8e693cc9f033bdc7c393bd27aa3e240248f11278206f49d48fa31f023e7c7ce8269279d3e060de8f811f454f8e2109164a75f01149864f8384d23e7a7c0c06d1f064ebc7c04f87a77a4f549f14f859f0201ac7c28f8704da4ed29f7c44903e94f3e1af931aa77b01ec1c891cd279e06f49de8f9ea7db02fc07253e99662057c5a353d9864204629e7c07b239a4f3a42bc85110ad4f567d293d927d24fac7d253a9852601e40565045a7524114136902ca08f19b40f14f899d9a3e949ea90471e2206f49f68f891f4214c48cb925916894d6e34c847a9f1301ec1c891cd24160e3c7c48f9f26b63e729f6d3e927d73e8c25a8fa0a7d301ec8e693d0a08f411c77b53e7a62612729dbc5c5209f191c2af50479f4a411c9ea904f27d1411e7d2904727aa413c9f15047a7aa3c4403d83912416411a9adc35f16613e267c38f830f9a3e22823d35b036e411a9adcf6b1f4e01a47d48f4b1f423b347ce88b5021a00f423380b704024eda827d35b00f64734827904d099641829ead3d927aa06e40de85b727cd4fa69ee93e2a7cf0d5c5928f9f1e960cd47d753e589221b7c2e353d5a7aa4f649f1cf11168e3e8c7d385d31ed54f8636d939aa7bf3ea43eb8f9ea7ab013c03d93d4a79f0e449e753dd80f647329ecd3dd00f6026c9ec85810dea4cda9eed3d9239a1b549308580a7b33e949ec807b27754f667d293d92775148e29180c4a7b735e432653d9809e4f5625893d70d424f4e9a48490a64b478c23c53058a6211ea788cf1100ee4c148e69324a76f206445b5305a60a3c4603b8f110032491a982d305264b3c44027804b03664c8e8cb93bf0b894c16788801900ee491c9ba81b10366411e9db9046a09f1354264904ea07f478c23e4f11a64601dc9e980771e2247349918fa504be0a4c14d902d1e16410403593b5096a40fc36a92e5092148de3038613172940d68ba81f09e234c8c03b8fa5246e06cc98093d527b23c44147878120893c4612f8fa5206a1e0478852f980d60b943748240a06b4c943c090350de64be4982931aa7b33e9483793d78dfe12c29eac07727aa4eec7d253d59f4a12c435086ff0afe147c24893d19f52132c7d05237a64601dc9e893d31f4a48dc12f8f9f051e4f1a9e9c0af03623e7a9e8d375279f3ea47d387cb1f614f367d484d51f4d4be603582e504824be407d506f8f021de48375047a086411c3e59044a4bb14c492e532380ee4c8c0579301035a4edc8e68581232e4efc37a871d0daa1712991c07704be4c8c9e08293239a4f1a9e5c03d279314c423c53c79dee3e8c7ce93c580da4ed29d6d3ad24a94f069e08fa4a7871b6c24853c18f023ea29decfa90f9a3ec29dbcfa70fae3ea2991c077276e06cc991810f248d4c8e03b93bd276e06cc99153bf8c8e15f2991d1cd0b021bd4923811726454ef67d28077072a0a7c90593bb9f5212fc7d153b7872a01dc7d293b7239a4ee67d384bd1f454ede14f920b246d4ed692a86f305ca4eb29d9d17911e54ec607c92f9048148de91b9053097e41829d7d2550de60b9413493ad9196223412053a9850609a481a53838e0209629add35b20a612d4826535b899212f4825534f808a11f2992c78120a94c8e38c862b12021b4c32e85caa60f197434a530583d64a7e1ae8188a53311448be527d90a6004a923c187031611248be523789aa12f482a520b8e0e12c28e6c6f90961) (q (ReplayFast.packedGroup 6 0xe8c652556d827a1712ab5c663231955a609d9564aacf19844078694aacb10bc8b242c1925a24cc45288990581553e22288132a9d54f6330953caac71c1412b5561818e0782aafc65311e15576222845aaab7168c08c5559888246eaaabc04b015955562c88690aaa7108c3ff555188420792aa7c41d079a117aaa6c07f04a9552e9ba920b071555260ba838caa8f1114408845eaa8b149c062554382760782aa0c6dd045d53a608d94e8aa7f11048dc553d902a1ffaa9dc6570fdd0d361a687ac82231e340885539883a117aa9bc921230d54d64098694a98b1974a62553388424af22a3c5470b5554c63d787deaa5f091c17d552d87ea0fc41f9824705f6200c1c5552b86360e7419d55298cce1ff2a93c7430cae1fc2a92c42f0ffd548e32b8906aa43147c2ae42c187da0b0419d551f84a64b52a8ec82311d93bde21f8ef6aa370f1422d55018cc210b4407844b0ffe202440587472a01546637d8718aa2f0c7c1aa5515914e24daa89c7b311e922a64548536aa1f198ca875511901e1a4aa87c86922ca014406a812d0061543618d94f9882a53e2a85c89f10e1542636f8490aa0f1c0412b55058cc64592a81c07f05fd540637e8464a9ff0c949fb54fd9166249aa7dd1790fd953e619e889912661fb2a7bc44529eb107c4088460a9e71fcc16c54f184360d4aa77c41f29a153b62cd85faa9d712ac35e54e98f260d52a73c23706c953960a18354a9c701fc01854e18d4a52c2a6fc93711b619f2a6ec6070d05536e09081dca9b345e447854d786b20ffc16c54d5888a204c23054d382924592a68c44108c1533e0ab8366a99b0c6c45254cb8c4a532632e8692a98f0f4405951eb902611148f554c58c321a4a454c8a9126d530e370822ca9831e64a5fc93310561f82a5ec93511b214f2a5dc2d729730ad43a954b78b8e170ca5ac059278552ce36c87ad29631acc3a954af887e0efc8b754ad848e0be2a55c6d70459476e33191daa953198c95c4f8b887e0f1c22f4e439f16390c03980711c81390e7c58e7100de390a7c5c06300ca019c7c554a780ca13143798095250e1272a52c6cf283d528e026822ea94309d4a0f549fa7ba13dc0ba80aea7bb13dc9ee549d80c2023aa4dc19f283a526643c8000a2ff01f48bf54978de60902a4ad291283d524e34c824082230444195549180fe4b7aa47c039252251b25b0cb61106d523637a948b8dae1c72a44c03b034a4de69bc930ca90f1b5c38d5485807650c294fc07f253d520e0ac881ca8ef00dca3b525d80a608ba8e1c83510aa220c41b820128320d7c086869b047a470c92e548186620842a3fc2770d9a0cdc047947d90f2085aa22c05728894e7e367939ea8f71b4c148927aa8f312cc38c547789a211f2a3ac6e300b64fc2a39c08306ee4ce21a7c0570dc20d3c11854718d8240faa37c037251551b6361941ea8d710fc8dc546987de22b422a54678e620af2a32c03b0129518e01a946180c2024aa2fc28923c151762b3945b8bca193243ec87d042d51661759382a8af0694000545589ca24aaa29c6cf08f649ac29582bf2595514636a84fb1255513e02d93f292570154495544d80764a2aa25c6cd283d4fce14693f2a8931b54a1354478aea1932987c6ed261d511614b86d7069208c2a21c6ed124550ee199943aa8831b4c38c543f8a5650f6367847aa8771b3410b53058d9e4c12a1cc6eb286f00d494545218a421ccaa1ac31f071922264298888a8671b5427f871ea86340fc04a542f8a0a1c82a16c6f909e61c7a81fd03f106d50ae37d871ea853020c9f9542789d212421a2c70704b108ae1a2822aa84b206441f80d2a84706cc934542180d6505aa0fc03f058a49aaa0ec04528370cc410b53018a16013414c9300a83301bc1af8242a82f02dc9d854158dc208c2a09c31f088e0e32a08c6a1045d503e21291b0a81b1b5c27b86f90e3d502e0a1917aa81305a408c540780ee06c405754058532013403c93f2a8071b5c1175401808e1b3c23e833127ff23044138216a7fb011c367903ea7f701cc379930ea7f33c4443b42d184f2133c9fa422b85a208aa9fbc59f023121f643e8853024d4fd6367926b23b211f29f9c6fb0dae4fc699c825904620bd4117415182a220629f5cb471566055457053df87f60b729eac04f09fa02b29e9c6e3045d4f3681f88c4a78f013411553c180f613dc05653bb809e140c0564c4d872a0e3c1af8c4ca74304ec213866d22c94e7e023847ca7071ba41398240a6cb205c22b880ca6471bcc03982e727594c4e0228478a5bf0bdc3809206a53f0bdc9c145ab8b6a16aa92ec10d032a058290cc07125bd3bde1e3845a81f703ec77b51e7887e117282ac67f104223e2816c06d267e0ba49ab4fa9863e0d427aec32725552d868f1847a848b191c2bf40fb81f62d847ae902d051e4e7c7d882450a161bec7d387c71f5e3e86369871a848b01b4259939f1f621bbc24d88c523c63ea412287c51f4e3ebc2808fa10d8216ec23e80451e9540b67ae8fa509262d847cf90550a163e9c3e7902ca0ab3e7c7d487cd26c94136325857ca0974c4c99f4f6b89261602610c6ab0ea509167d493df0f964e7c7d841b98886118207dcef71f3a3d740dc8b61096630842818fa100da4954465888d0de60b94122835d118e212c07d80f9000623148f1930d1ed60d8c90c4c2196c2) (ReplayFast.packedGroup 6 0x36aa616c2770d92507c43d8843059200cc61680d30012525425986d324c130b60198c2d00b214cc13b86c9283e21fc41d85b71a5e34d46f381a100025274262935d9a3215e46e54d2f8dea4baa616c5350da61b2437a8ded0e3209dc25984ef292a019c6d54b619a021bd4164881b00660fdc20182dd0c960754322864903ae30b49ae93b5244e015c36b8221052e158cada8b611bda1c6428285c496c3097c37a8c6d288212ccadb8d2d1a6234bc03286c7076a2d8404755b783a22eec322864902422dec31385c4ab6b191432485caab631cf463753b5859200cc1fb840305ba19146b980652b6a20046c193b50dea022c32586452b6256dc9758562ab6f31f4975879900ba052c63655b584be1b4c9da95b10dea4bac38c8d7709661b1cabfc47b28f722e404953b58dea14d42998d7725d63e929aecc2d0592022c1fb840305ba4d746eb8aeaa6bb4d746804c2d9a02206c1fb840305ba51ec9da8c2d26bb1b5c93d4c2d8dea0964171933905020e5416483f7080255fc41c935d11260d4c18b83af18594ed6a3d8d010dea0b2440d8033051a4ed42b895b18efe3e929dacd0f2b6202dc9da88371082034c29a92eb1aed4ed603082810066024c9da949ca8f751ec14682911ae951ee68086f50592521ca3d4f838a6a3e0aa3dcd7526663614ad8942f28f635ec3e38d82ab630fdc20182dd0c9619142b08fa50a662c22ad7c04d1a99224690d8890ab4b0ddc97a55a18ade37baacfc1d503a606440cf81931aea34f41bb8184aaff00cc32586450c9255fc049800100ce018c0d293db1a7a4bdc6bd557f9afe00cc32586450c9212cc9da949d011e343c033806327b634f42b7920b02ea15847d2853316f54ed60cf81a5033234ac6bd8d3d00b24bdc6bb84bb1af1384602c8d2a9c0f19ccabf4d958a6a11fa680c7731acd291e37d8258938322fc23f481b87ee100c16e81d503ae206cad08207244e56ac018959f13820b249da49c18c8a192c2b1840303a20ff46808e111c0e0bec6ca82e7148e033c4e04e07851a1ddc703559f9aca0fdc20182dd0c8a192c0eb81d52b42489c2b182070062083c40d83fd2b4a0becacf55a190360fdc20182dd03aa0ff40eb95a105f608240188d7f12ad56866bf959fab42337c32581d503ae4c0c1048031280711c42c153b58ee6340a6bfcd7f2b3e34026bfc2c5059235fa981d30305d20b946cb53038c9619143248d1105ce487a66fc1d703a6042a40dc3f708060b7432581d507fa19140eb930319be206c17c94032b5e081c91395ab0062158c23895b119e633a467b8cf900d64ed425c84bb19fe0a6466355b1859256d4ad055af87fa0fdc20182dd2606206c17c8cdf0c96075432281d72b620b24ad795a1006211bc2b195b5ab4614d4ad9cd8b05ca3452ad8ccf319d233c417282c72b4156be1fb840305ba337c1648952a8074c0ca0182c906165682ad5c1d503ae56aaa01c25f2805206e66f83f708060b74981864b0c8a15c42b0881b04be56bca01ccf304c209b4678940319fd56be0ea81d70592568c6f68533244e363c1308fa4903715e42b881d503ae56bc16495a31bda14cc23792271b1e372c0188fa50de601cc3548215092221dc259881aab5f15c43bf8cfaab5b4a5c04955ab845e081c3538030ab5310dc22a55a383aa075c5158a2d006137b66f685330a5e33da6f6ccfb0a6a36ba6ebcdd704c209dc6684dd79ae609ac6674db99b7209e41368d729b7335f41308d9299bf0fdc20182dd03aa075c66f80311a02081c6bf8d1f858a254a66fc3f708060b749818d951a02192c322846f08e2158c6dc8dd700821bcc0398cdf1afe0b143678261145a49ac29888771bda220c9e885711a3d337e6ca84711bae1bcc2378db900821a9c117825f2b46381c14c8cdf09764a2aad1c25f1b2a11c46eb80730de611bc6dc84b92b46232424d55a380e61bcc0eb81d311164be41208d1f05c6042a981c1d503ae0824018846f08e21a9c9818d011b72375c02095a31afe08bc12f828b051a337c70384d32b4f1b9c94555a3858a255a981c6450c9611bc2b195a5058e28b4ad395a30c8a192c2378563058e28b4ad38cf70a5e33ec023847119f21b24353870107ee1cf451c880128f649eca208cf504be0a4c259850524d6331c67e887f00ce069498155a7858e1b24353847108de1c041fb8645007e14d46d5877d1b6a1cf451c880124f6510412f8293096633540339494ab4b1a9c23795a5059228b429a8d77045e0a343be8db4ab4b33c4117828d2b471df467f55a183aa075c50d8a170061567e1638cf0ab3b05540f752518cce10a492854758e0e021ca3a422d869608b2acdc0cf03bd566636d86d90b85565e32991a70fdd565644f88ae8e5f1cbc32640c38cd2030c32655938caa536aac8d1cf00a25592ac7c17902fe00c2ac6c59b0c361712ac5c2b705fd562623784730ab9561e3d087a70d795616224818103f1560e0b781f8ab0303740f4557f83e655f6436867eaaf71874ab65395a72a160aabcc51f0ac555de8738ea70976441273fc4b5099a39faabac42f0ff9549e2f3864ca97b195ca5e9526aa4b19bca9255658cde559281bce6720da09cc81b55698cde55a2ab9c4ad0b050c063b782fd86020fec17e5571827a4b82aa1c4272a85241e32894df120d55be123838eaa931efcaa44ca5875e)))) (q (q (ReplayFast.packedGroup 6 0x4b7ca3694a4a5bf1b3c020887f117e51e423d4e01801238049ac92dea933526426284bb1b6152666d584d11b9d51c601c803519e14d6636880970dea163c38c534b84ee529296fc1511ac147fe2bc8d1c9c0305446b092df02a200241fb840305ae1b748ff9359269615b437a80090dba56d437a8cfd1b9e380401a86ef251651b612f871aa6b300241fb840305ae4d2c32486030dea075c0ea92270dba1ca41fe86450e32163c3a995c310114d2e37a800907ee100c16b86dd03ae075410383fd0e360a5c146821d006215c417c895d10060c3422e896aa5bf054400483f708060b5c36e91ff19ba15b437a86dd25be3344995c28d0e354b7e66b86f50dba1c6c96f8cdb04be0a5c669934b19ca200c67352df8dea56d28ffc1d703aa489c259856d069a498466e434d89660d3425d92611ba50d3625992611b690546004840303aa0fdc0eb834d1b4e05448ce922705ae0de28cec56d1dbe134c2638d069dbf335c25c8cd482a300246d38729069a12cc20181d507ee100432481d71b5211bc36d922705ae05446638ccf19b20b1401f827928da12fc26a887b19ae336c42186ff0af24f5c66485eb023a254c29586bd0eb61e7c3c8415187ee100c0eb81d5069a36a491382d71b4e12cc0e984db050a13642638de719f63b7c7d28dcb03fe0b14a36857927ae21dc43f8d190bda20ec4aa8ad7016e01846a28151293936a66d484d309b236ba6d4ccd9099633526d3c7771acd36660678afe9b2b1ddc6dd4d4b906e023a1a6cccd050a36a46d38d95006a36641a695a720590d366cc8ccd069a36a46d38d9503ae075410384710062015c142840307fa15bc8ff919d106a220c42a92df09da1ddc69080611252365c383920b242a173c6908d391a9624a408681931b2e058c1ae9206a5bf1ddc6fd4d1b80c2018c68d92151a15467601a800128c6024c0c88d1b00c65724685502d8eee37626cccccd1b52369c6ca803503ae075491382851b32341c36085710ada345c81f94629b3333346d48da71b3236560eb81d5244e33dc3bb8d03007636526d3cda9199a1ddc6d38cf11a0600e46cac56d1b2a33e270accf706f31b6c1bc4da78eee36a46668285006a369c2b68d669c271e0467d4da98f02356a6d3d5a7050a1c2432586450c924f6ca47877700ca01840318dd91b1a345c6a1929f25be0ddc1524d99806a36526c3c64b0af5349e05b902c9a4b01b49ac4d2384f251b21a6c009080607541fb81d726560d3466a86db244e0b5c3bb8ce10e521f446718ce70fe61d52683c56d1b551d7602c875c86f3153c04b434d850a180c004840303aa0fdc0eb87d70fa21f2c1a6922705ae341c6938d051b4e360ca47877700ca01847098d991a460de496f4d07850a341c6c2948f0eee019c0308e151bbe15e46924d2783ae075491382850b8246746d48d091b0e349ca4c946ca33b1fcc8ce4d2783aa074c0c8819b0342349c1bd8184a33b1b6c23781d503ae1d5435186b723390d3632286491b3a36f46e3834d1b814cae301800908ee1f5c3e887cb28e20a1499554718c8a19246698ce319ce33941a6c6d90f0a1fcc1a685c4a6571f2c01d9471265622dc93887770e161e04ae795d500ce57443078094abab3764ae9cddf1006378aa38c03b28e15746033849cab9f573c67d8def28c615e468c55cf8ada15bc68194631a415736394929a9e2717140ea81d10c8a1924789814cab971b6cae255c983aa074c2f68186a5a707540eb86b925a5571e36d84f92b8b153c24855c38fe6170aadfc06704f656faae0c26f2b7f069404a534583aa075c9a255bd8b1e1c72addc64b0dea1be42bd55b9812656de9928836ab6b1b442828718ab631b4438c53b58daa13fca15535d90f2023a8a5d499042937b62988b089b2b0a14ad3400980123592680c0630326023a40dc04f0096171208ec0b701a500261fb840305ba206c6808009199a04740278d530c8a192c0278563059214d45844d7f9aae12e46b0411d8c960fdc3228401198e013c026804b0ac635fc3be8cff0dea56d408e8ded16c2142c97e80a105362dec67a8351076a31b25b0c6450c92171208ec6f50a125102004ccef1a02206c0048b611b2a04743be85711a3904760338469059200cc05b877d229636d402d80591afa34dc0ff8277042a21dc43d887f1032210c41d80d1023a023a8a5c4bb1f0536562b6877d1ba530b626c85791ba52d8632586450ac2002416483f708060b7458485330efa37aa004c2c91a02206c01983f708060b7432581d10c8a10045b0820f03fe1b2413b941f10ee21fc41d8c2d1b2a1584004846900ce525404784bb098236bc6f8805906b234d419b8bb318da032c08e88188013192c322856104ee1b24a0f887f107621ec421887703fe0b2401983f708060b74004808f006607445848ac112aa14cc6f680cb00b2206408e8d348013002403080d30a664d726cacb6104ee1b24a0f887f1076340440d80330ada3654a4a946300ce15c468b4d9587ee30b413b86c9283e21dc44186f50592100c16e8d95097613148a592eb1b61452e37a914b120236f28a5c06704ee1bd48a5942f052224046c586f327a215c468a514b8c8a0fdc400820f0c9610041a9914b066656c463689010ac5452e4808d9c9b2b09dc364941f10fe22fc019914b120236546d5514b8c8a19246e784d12296) (q (ReplayFast.packedGroup 6 0xd418880928f13192c0ea864503ae074c67f8cdd1bd6374c01a84c100ce4f2c5ec82c51afa081c913855f0a2236d4541803100ae34dc99288370126024413582810322064c6c987891b452f6667f8cdd1bd6374c9e58067098200d432581d503a219140eb934b1afa081c913855f0a2236d45ec8c79150600c402b82251a6e32b40908dfaa697019c260803526954f2e03384c1006a07540eb85311b6a489c6be934b84ee4bae99e9494a3ff018c0c98dfbab6e0242669c15119a6358266dc4cd29564d2a669d1ff0396002420183f70da2334c3948cb7051a0b5c3ab933524d9334e8ff8cd305224cccade4cd380121b448ff870728f2072c6698df50ef2385a669ccd3279613cc32581cb0c8a4bac2af81d703aa11c48ff8209006200cc004864919b633d467b8cfd0502515c41b91e3261a34143f994b30296171266dccd3279613cc97580090da247fc38381cb19b636bc6d08de70502515c41b921b26964cac7d24cdb99a64f2c27992eb03ae075423891ff041200c466d87791b75336e66d87791bf5336e29880330ef236941409457106e478c98293131b02015c69c4cd3a79613cc32581cb0c8a4bac2af80090da247fc383840307ee334c66d8ce70faa1c6c671828d0fe60b5c35153cb83964f2c8ff95cf051a2bd41408d50ab9f072c20183f705ae2c1c67782c51f4a1de46c055bd87fa20327c4cf890bf94bae00491ff09d21b443838718a3ff072c8ff86f908e2192c0ea86450c92075c97595cf040e489c018855f00ae56f427985c4ab9f00248ff92eb0e52072c368864b08060fdc32282d7266a51b62af8756a5d74bac0e593cb99b21de467052eb801247fc36881d50c8a19240eb92eb04be09ac1408dd71b12489ca22942d0b894bae0e591ff00121b44238864b080607541fb864503ae4f2c67980652b9e4bac2af91f9012620d4441930f28da340aaeac093252e4c3aae7d3cb039633ec26692eb19ed4f2e9e5847123fe1be497584b30396192c20183fd0c8a075c0e9855f2b7a0bec085857eab931de46d7537780ca4ddc98755bd80121b4420181d507ee075c39487570e3a0b5c10e820700614f2e0e591ff00121b44238864b080607541fb864503ae4bac2af93cb28db1ca43ab82d7040e00c410e8cb6a79700d423881d503ae51b4103803100ae56f40328093106e20d48f18883261e37bc6dd93cb1a7156f66c787791b2d51b601a946d1b1e362c6b994a529574764982546d806a01940498837106a486c441930f1b0252946dd52eba3fe1be400484e92b6147fe0e58151080607541fb81d719fe33746f58d9304d647fc6da922705ae35f415082c515d547fe3bc8e0900ca09ac01a8531099a024c41b883523c6220c23d8699124647fa700c1d503a2015c1a481bb02992d861408da28f1356946a441cb82a23584700800908060fdc1fe86d103960b5c3c48cc719c22d849758cd70e360a3417d94791a4e337c6644b6183ae07549139345043a015ca178b608f131e24700864b28da1be42c1546d8f12100c70083f703960b5c00486d125d6496aa34ccf31b2e36346938d10a5d7081c0ea81d708e213bc018821d0e391e261fb840303960b5c00486d10f1212cc390821d25bf4d1438c51f9806a00ec67b47898ade075c0ea83f70806072c16b922700121b447008d531aae00ec0338789119620f4049826b0502353c6a88ce58df64baa3c4cd670ade355c37587888397380400481cb0b1e1b4420183fd19ca546417d4d099aa612ec6ab4ce59c0200240e5858f0da2337c92d86f90e31224e449830d060e2c12449c89315fd27068fc875491270c4c58a41cb801219140e589c10c92339428285c28397075c0ea80090da21d5c35a86b7006200cc35586a31382072c700840307fa1fcc67284b30a0a13bc96f8cdf05f6224c975935928d252ac684946ca95736046bc94a18dd64a2aa36c0930002019c0d28dce9a13342441b921b2696371aa34d35919ea367c6ce8d7500ce1b3ca4a535984ee0a046ba52eb85221c6a96fcce509de380492dc64b0b0533960048ccb8da21d5c355871893831b442a787570d564baa0e5ce0119c2331c00486d1080607541fe81d703961d5435186b50d6e1aac01889c11996334417d86ed19be332405b806b2762097c1348dd7045a334a665ce0100121b4466381cb0d461d5435581d703aa1adc35a80311382163c38e81d703aa002436887550d6e1ad401886b3051a01740a587ac986b496c06949c199aa332c29589c1052256f24e0c9c1051a30d24e0ccd319c61b2c0208ccf2942270443f4ccb99aa338c3658ce108060ff4322864919a20bec66f8cc900d633946688ccf1bae507c8c0930e8397335467086d108060ff40e5889305f61b444498cd105ce339c3f982070c8a19246658ce580ae172a665c1d503ae33164ae8030986b0fdc20094ab2b56015c1aa48938df64caa0e5cce10da2333c9ac92df0a561d5c39281cb28da333c9ac82c5186a224c6734c358c920a449999473285e339466585fd19b6175461a489399a61fcc67195b50faa336a0e5cccf0d9e0b140ff846719c2331420181cb03a20ff40e98cd105f6375c17386ed294a2fc46158bb110ee21ec14e80cb110624144498395062e0abc11f831d086e1034a345359999e1b9437d86f919a2375c66b82e700e652948c08240a5bf) (ReplayFast.packedGroup 6 0x334c32586450412347c2af840307ee0b5c6638ded1b3757246dd4d75806234b6238857a99a70afc67b8cd318f133de02695aa99cf0b146be4cd3998e0b148374cad8c96054442680090da20a4c37d8cd30af531e667d82c51f492f6663c8cf6972b353413a8d50909b100c1fb83fd17b20b5c5ca884d05f632b2669c4f70e3d32b657f89bf9a5a33ba426c84d1ab632b467389be975b192c322864919f20b149ed4b95909a32b46ad8bad19ce2e525d6c9bf172b353c1738d66937f15e43c08dd2909b0fdc2018bd905ae356c0a8800919a6213498189bf142e0b145228d2310fe22fc5d68b952b652eb64a98d1e948b34741728d92942f35cc1728d0e937f192c9b5926d266a15f2426ccd307fa100c17c8cad07ee2f6416b81d1175a285c4df82c5019e03246bc8d731a1e2914035926d01f2213444593351ae636e497c8d7c975b356c66983fd08060be41fb8bd905ae0544004864b0c8a347c2af8bad1aea2bfc1628d77099635f26bac64b19c5347e0ea81d708de013c0184bad99a6100c65683f717b20b5c0a880090c9607540e8864503ae157c5d680311b3636e4671d36b0afd334e2018cad07ee2f6416b8d5b02a2002432581d50c8a075c67c84710afe338c018804f0abe334a671c3fd08060be46798ce905ca2562656ccad09260fdc2018bd905ae356c0a880090c9619146718d8719ce35d42af8d1f097e384625a8db49a3f36e40e88d1f1b37366c6d1cb451596033c5834d9b814a2afc57b80cf15d5347e0ea81d71a3d35d60ea81d7009e347e0188d1f1a9934b61628d4c99cf00241fb840317b20b5c0a886d12b764dac94a926c99c7124c3258cf319e20984671926d0f0233fc2818a130af5338e0ea81d719c633dc36d804f00621adc3ab4ce3896a4c8c6818cd3a6d6331e3c08cfe995b0fdc2018bd905ae0024325864508de1a9c35a946c98f30b146bb4bd99ab6075c0ea92270c9619142af815119de075c0ea8207009a00c49138d530a6225da5d6c4711aad2dce103804d006128c620183fd03ae074c085857905f51e260ea81d7140a281c018434d85ae1d5a0e5c4931b0d061e9ae948082a3072c0c38cd919a6372c0338bd919f605443c4864b0af615f41a68c571b1e4a7c5b9825f25d63e921a6c1cb19a605443c480090966284a0c3c00902a2072c66987890da2192c20181d507ee075c0c3852b14622f642bd857d26d60b5c913834d16e62eb42988dab1b16315e1359330975b33e467986f317592f660ea81d728e2489c8fc4bad80ce4a2c24d826b04ee0a044658cf319e233d441e944524720244675819319d928c60c3852b02a2072c66987890012192c20181d507ee075c663853119aa489c16b8da2830f00240a881cb19a61e24368864b03aa19140eb8187198e335c5188ccf244e157c66a8041096a361c39487530afa339c3f98ce30d9611ec45b927124aa33445b9c28d253d28c666981cb0c9615ec1fb8403041e0b5c00481510396334c3c486d10c961bd49b5924f0e31284e3689260830f00240a881cb19a61e2436881870966130450992611bb1284e32592d6830f072c004815119a61e24368818719f2284c12f826b1b4a33ca509c06703aa075c5098cf1244e47e467b8093106e478c99e847a9427019c00486d108060fdc107803905ae024c41b883523c649c4a1e8cf70ef2340c9b5932524aa33ca0c3c1510396334c3c480090c96100c1fb8645006a061c107827719b60b5c509855f1b564daca1c8dba94272f640c383f70806083c16b8a132b46121c63c4a1388de0fdc201820f05ae07540eb848b12a600c20c3cbd9006a072c0a88cd30f120024325840303aa0fdc322864903ae061c16b93db00ce284c12f82811bae4d646ba820924724ccc4658d3d0c02361441e85d9012228c463d959f006238449364a1380ce00d436894390126360441a936b24e24f2a0c3cbd9006a072c0a88cd30f12192c0ea864503ae489c2af81871b56284c12f828d1b1a0194adc4a1383ae0754913820703a232b46198c57175a284c287803100ae08946998c450242189c5b94cad83ae07549138dab006a09ac1408d8d1b3e48e4a228d4323fe34ca0c3c1cb006a054466987890012019c0c388cb107a024c12f84798c9632dc2bd418780ce072c0eb81d5244e2f6401a815119a61e2400481870502024c41b91e308f20a3469644798c96072c322855f15ed061e03381d703aa489c01a8cad08f2061c6fd8d2da4aa126c9ad8d8a830f511403388c1107a024c048826b269606440ea81d31a5a064c0d08d3f1b220d1c0c38d9b0b9e1bbcae8534b995a37ee3688da58df61c6a23cc067006a37ec1358d8908f222ec421811d1a264a7c3bc8da488f3075c0ea922708f236726fdc1d703aa489cadc8d9c995b0a3414b92551b112f660e5800902a2334c3c482c517b220d49388cad1bf635d632586450c924f6c6ba806726960a4491c93331a7a24346c24cad97b220d49388837058a0afc01a81cb0012054466987890da20a0465694391bf636049b593cba4da4c949a5d2551ae54c9623786f503aa075c104803109061c626fdc2bf0c96075432281d7244e157c6d1d36b0af532b616281d503ae35e491393251b552f6616282bf03960544669878917b2019c03280631b1a35e46a1828d2b5648e402b8d9f1a660a040cf800097b3))) (q (ReplayFast.packedGroup 6 0x21c23c869d148a255c2528af492af4c0c26c856d1277363c1728d188d3b0ff404b80810806021c17c8aec88f3359412f8479264a255c96b8b95012e021c12f8479264a4b5c5ca809712ae01fc992864b0b061ca423c825f080219244ab8701127651cc14282771ba634746a48d7d08d2019c36e8b95012e33fc0128015006a02dc94d8231045e0d241a582bf1a6e1e440c9810d27260b8c07c88491096210440e88c71072047434e8db9012214ac6da84b3243924ee1428b6088f3097c325933d0df21bd423c942f0af511e699e86fb1bf6097c3688b95012e00541188479199a24ec1a594450c9219142e3493b84d624ea99ec25f20d52e560298b949bf711e46eb825f1bf54cc620183fd2726540c9994d83810a17e26bdcd7b0b821f446c1532588f2333296bcd4d04fe3582789cdd3097636d2708ce111bd533de0d680a8972b1b7416a822e88f33c4c6a7807908f2097c04b8cf717293c4e23c82691aa111e612f8f13037a4c9423c93331bf6497a7c4c555256911e678981b1037a097c324847912da1b4427b8f8927b911e64b6932504be11e496b80ac88f3097c2848478a64b097c03a807900f625b4325932499ef0b5467b5325996e160a708ce111ba53c4e78992eb802a4b5e0248096a5231ea41ac484d83aa075c4264f139e264994948529580ea4132948c25f015149963259264a4fb192c93280969e272f6412f86450c9202c42838f12a44f22e49c5487d8d9a0cdc43e51ff806a518c05b906f82b220d26f9c297285937c613582e503320d7ca4e9297047937be8c0926a9bdb100c1fb81d103ae0394074805305b136e625d849a9b6301240564da383aa075c1048087006136863678047252249aa6c4c6d728592dce13280928d3707540eb8b7282b308044238883048208f407a869b02b220626bfc2e5163130b62608c2c9aeb37bc9878d8e9a8f196c20d87ee99bb45dc22a4c7989a6136c6d84345810e0d124dfc60d02aa351a4b6cd6104da353a4abc26b050a364a4a6c64b0afd24ee1408d8890f749f409347899dbe33720a8c19b0ba6529a04bc00902a21e245ec894d012e029420181d507ee075c43d8031040e0b5c4df895290f71e240a8809709e2141c0048bd9129a029c259825f08060fdc0e88941128e33bc6ab8d5d10f60b5c6ba80cf12ad21ee12f828b052a353c49d8d50812f00240a8878917b225340ea81d7012e081c0268299006211c45ec81d503ae331c4b64097801205443c48bd91aa605443c4800917b2253412f809719de35fc295840307fa01046a682c5294a21ec421811d18f135fe2958d759a9a354c656c0470d9e35d4a524c799a1a337c2b8856f05f60a4c6bf434d88b6224a04bc78900120fdc2018151069a013416b8c79012e2f644a683fd19de359c6d082fb052632b26d0c04d1a9a0b1466f8d0d05d22bfa656cda71ac131e600486d907ee100c0a8834d009a0b5c3c486450d46165c40787fc948731e452184b9099e373a63ccdab1b6a130c6d84a43995a374a1a6c1d503ae0d34426c6a70d5200c21a6c00902a21e245ec894d080607541fb81d718f200c435a884d05320d32426c1d703aa31e401886b500121d5c67781d703aa31e40188471001205443c48bd9129a097c325840307ee0ff416b828b052a36845218dab1b161b9c039884d17b2362c2b894171a2936862388d931ba61bcc0398da10ae2505c68e4da188e2192c538c40307fa2132521c47108060ff453882fb19be4c0c52184b9205929c6238840307fa15c417c8a710972363468b86e92841366e03593b094e30fdc1fe8a43061a116c5384c798012100c1fb82070d6e0d325ecc6db009e13f4ae2494d97b231e410382091b72253263ccda107ee100c0a88d9b009a0b5c0198c7917b21e24ad78cef1aa60b14691887f117e4e8c6ae8507186235fc2b68da69b4305446cd804d18f209e46a64d9b98f205440ea81d70062253c141827904da02a435393451a9a353c6a8823107864ce2663cd7f1aa532b625b8df698f335845ecc78902a20024325840307fa1b44284871d0dea1bec37c884d85f6337c2c1478982a200244268cad17b21e246f58293196d1e260a8884d04122f640ea81d7198e1e240268031129e0a0c6d0933308c637cc3e28df08f132f644268cad198e05441048d1f00121ca432586450abe100c1fb864905ae31e47d282790f12012c3ab86d90b95331e0a8884d0412347c5ec8009195a1ca432586450abe100c0ea83f703ae0a3c14582d718f2331c01886a70ead331e7d28da107ee10040258d3506a20cc45804bd98c9619140a8884d0412347c2af840303aa0fdc0e8840103ae33bc663825f05260a3c14582d71b3611c4018804b014a02841a88da31bda132c5ec8d3115822aa40908b009bdb36d46be82c51bd9366e3c08db51afa374c2988041058a1b3c93584b51aeb476423d4ce7897e132c6d54cc78f020024426864b0c8a05441048d1f0abe32b465b929f19de100c0ea83f703ae36d4298904d08e200c402682d71afa0b145844cad995a331c67f8cd38eee340a663c151109a082468f8cad198e0a2c66983f708060b5c32586450abe15ec14582091a3e07540e881d708e200c40528da31b3637b42658ce6998f32b46638cd39bde1ddc6f54cc782a22134104864b03aa075c663804d1ae9331e0a8884d195a) (q (ReplayFast.packedGroup 6 0x337c00a809700aa362c6c684bb006652846cb49298dd2005404b8055011211e46b2823500ca30b4a4c8c7912524c0c678883511064c3c12086f31bb133c6019809298f3005466f8096985b08d43748015012e35940448479185a31e466fc6f51185334e37993ac98f300cc0328093106a220c938930f24aa3762538c0150c9629c2616c015012e01543258a0d14e356d437a8a70941b283425d84cd1b9528366d584c11b5d24a620183fd05f6337a461c01b003a1b441fb86450e521af4506875301be1d52374cd6501121ba446149118d9e526a486c6cf2839230e3248645002a025c02a80510b891ba637c84f32b611a7637c86d104af13bc38c40f58df256c2044c08b1aca022407a84b30ab235842698da9233a36520ffc20700a600c207acd610112022c6b281d103ae07fc23887810d3a00cc01d8039006e368c07a825701d6230c16a8fa48d3b1e040ff80890dd21a7448684710926368c02a8d071b5d1a7604481ff0dd211c434e8da300aa3652461c6db28a91ba6374878103fe230c486c56d1b1e019423c856d0af23464ad6892891871ba434ec78103fe11e446193030d3a0184049883511064e0c69b48c381de1a72374c08903fe11c46d180510f021ba469a87770ada34e2374c47903fe1b043c0903f0e0e024c000806103421ba42bc869d8eee1a72374c0611a36346234ec64b0c8a1924ad0921e86f301946a742579aee34c436e8b9505aa08cc1a482a283ff02240458d651b4e07fc019803b007200dc12b858506f214562ad8d5286f307440eb80eb05aa35dc69585590b72145212bcd6503a2075c07a80eb05aa3e946bb8d2b2b8e35ea0ffc78104ae07fc6b28f891b95095e6b28729002a1a7412b852b06f2478c486878101e91a76029801508f20afc1bc921b121235321bcc379118a4e346ab437983ae074c033806500c2363468b82f70215095e029805100aa11e40e98257106e024c000806700ca018c0c88dab1a6635e46c68d430d82526cad28d9e84af11e46b2921b049a34c46bb86c3042e1d5c19b86d91b7909368f1938483ff11e4ad340f7857e03aa07ac5550ab636ba044c097011201fc07a8d3708f2025c044807f01ea359434e80f703fe093401a8cd2849b025c02f8479012620d4441938305ce11e4374928b1bb107fe04b805f19fe364c70480352ba903de04b801506f203dc7008dd281ef131c46140f5811215c404b808900fe1a7407a80f71ba633fc6c9803518ad03de34e808901ea025c03e805f08f203dc445883b1192024c8fc8035006e33e46768ceb0b721b9c90c8cfc81ef11e434e808901ea03dc373928b006a384a07bc4790d3a022404b807d00fe36346a189112ba503d66168deb098e372a044c69d012e017c01284791aca03d436e80891ba6345c67c80b7006a230ca318837106a2104441884725f236340418d4301ee03e417182e91bb21ca4380929b04ae0934394805f0c9619242be8c1303fe1d4c300858f27d1304e3948023004a2eb61fb8645141b28344018464941b0ff420086490f221fcc40442579aca1b7404b80250e524a6c3808023002a10043248231045e095c15f80d30a561edc3a995870f21230e26c8dcb0966134c4ab8daa8113025c02f84790112131c37394370dce131c23c8ce9118636e2486c6c108f5022604b805f002a11e46b28cff1a3a00d47008093106a220c0448d490106364c128c6f3124502266b28d1d19fe025c00a8e011a4e3824394805f08f200d40498835108e49c405b80f50dba1a74011802501160fdc322814f121a022470687012536200c23281ff8e52192c3a9857d0b1e1edc3da93e901ed03d634e809700be11e46b2840307fa074c94e947106f2024c41b8835243649c45d6846904a20b8c17c825305fe020c12480f51afa33fc68e8d4903fe525416280b7103a1a645f1815b093903d6234809700be11e4a388093106a211c938929d0dce12746098d0f19e234f405b80f502b6057c50688189827025c02f84790dce3594a478781289a385467d4bad9ba62eb44848d7884a331e423c94711aca1a741bc95a7012e022c15082510106017c23c94711aca1a741bc8093106a49c441b921b004635f467f8d1d1a925294a4a8d27121a36d43668e091c1a304c7054379a53a025c00a8379098e380670084c11bd50de66e984d909a6372c6d583792059380626384c5097637dcae38db49a8b343c99f8d8098f311e4576929d18f134863df86008d3b025c045847908060ff4043808105f21a7494e82a115da31e61838aea8d3b025c0408087010a017c045869d054635142b6847918f2380469087771a3938066dc8835110634dc49494431c1134de6c987771b2d31e623c8d650966255c8fc906f1a6e134c63c8d8b1a8238044948d31111620ec6804d37a0de47e467f8d491b2629146da80b709a234da837cd1d09a634526a2c08b012e021c34e82a30102021402f906f1a8a347426c8d189a8b022c23c91f309b236a426d8d4519f6363c6f38035016e0b942dc81591a6a20d468051f399fe35246c98a451bd600d405b84d71a6f05646fb88351c02340469b506f81020214043805f08f241bc67f8d491a3a364c52291fea0df11e402f8087010a02043c08dfb9a32351467d8d8f1b7200d405b82e520dd36e6a318cee96c347cc3f749578a9e487234ec0970102) (ReplayFast.packedGroup 6 0x12cc6b292eb01ea025c7c492b50a56156c0eb81d101c60afc27a851509ee25346da40f581ee03d423c864900f601e404f809d00ea01dc2fd83fd08060be40e98aed154e2b5457c8155127503de23c80f501f6025c1fe8079080601d417c837901ee01ec32480770bf635940e98a45118624ec57a809b27d524ee69f82e51a15230e5218bd9127612fc26a8dce86f301ec32480770bf6074c58b8aed16362b6404d89bf155503de07d80971aca284c03d80f681f74bac07a8d650c923e24609855906f24d1403d807900ea01dc2fd80fb09ea290c37a925a89eb075c0e880e3057e4ad429584790a2a28321bccd6525d6075c0e880e3256a1d3c2ac8c1319be3e2407a837909ea4b4c05680ab0d3611c46d1829f079e1eb46b48d610fa2357234dd2b51aca075c0e880e3057e14ac60980f508f2290c4b98d7d1b6a1456367851489eb4bac6b28f8924c90de697592b51aca075c0e880e30e9e1c621a6c6cf008e0d3207ac0f508e20de4975807b09ea368c42693450d361c64280464b82a634ea280c0ab015a06f414f40f58112333432585011aca4bac07a88c3012e1564538809708f23594609897294e3339c6e584b91b5d230e94a80f5a5d6140407a8d6508060ff45ec8f89012e01e403a82f9118601d468648c380f2331c6a782e5162d192e07a8d608a0303d423c864b09660de4280850725d629c46e988c31b2615f43258cfb0af5230e61681d703a601cc9e28d1d1186042a616c07900ea364c9e28d1c94e330b45384c1383a2075c6094c2d9aca07440eb927d18270b540714a71a4fa12cc23c8972941b36ac6c593c51a2925ce0e881d701ca14ac07182bf129a1b0428a8f84929b1e046d749299b561ba46c546458c96191432493db1ae61ba60398cd28a2b011c506434da61a0cdc9ff40f5811203d42858ccc81eb359436895191aca284c23c840307fa0bec07a837900ea4c0c28a834d08060fdc57f8aed05320b5a1a6c3f707fa0afc390829b069914566b280f5002a3e246c343798112333212bc0470d9e49aa07ac4790112359404b855904ae012453880f484af359436892de81ef192c03a858281eb335c66c8ce119aa334425a93228113359404480f70966284c07a8d871aca1ba407b80f5011224a468441cb810228c207ac0f70966359407a808881ef359404486d101ee072c37c825681ef03dc0e5c1cb1aad03de28a86e9011211e46b284711b464d0c616894d06f2354c2388da303ae0754018820701ee00ec049883511064c3c2bc897281ef03dc6c5494d88e21ba46d1894d00ca0184688494d88e21ba46d181d703aa30b4018820725a614540448d65268611e4609894d1a2a362c6bb8039012620d46e3888310064f443788dc0929b081c0448d65268611c43748da308f200ec0498837106a478c44180f7129a14aca1e847b142e524a4a6c4790dd211c46d180891aca4d0c10380f70076024c41a88830df21b440e881d701d60afc38c8da10942285c120823d0de20d743e18d8481ef07440eb8d73129a03dc6d04c2d8112359437c86d1094a1c62609c9730ef236bc6ba803b2b5925ce0e881d71b0236ec01c8da101260afc41b80eb23c650fa4a6cd731b1600e4a3d943c8a2b072c3748d65011211e43258097182614544b98081129a4a74671497388f21ba40e580971826145402f8023004a359404486d119f200d404988351106413403f8d8d261e376439486f50ea62eb435e494d88f21ba40e580971826145402f80251aca0224368840307fa368c0428081284e0be48fc8093106e25344b98cf319da33a46f88cf492e710041fe838903a630b46c58d3f1a22119c29880b712e62b8ca418b32985b33c46168d4119d6342a4a6cd65052e32dc4a64cf19b3a344c675c5311afd30b61fe8401072a0d7c6f883891a2a14c45994c1380be00946e58da3010a02046fd4515a4da02246099335039602246b28a130a29304e936809700be072c04484791aca13a467c8035012620d44418515182601fc03e8d8d1a86378c40193291bbd14563bc8dd88397022428a81cb006a00dc67591f90b7233f4a38944519ea17043ea8d048a2b072c01c8d4d1aca1ba40e5803b03a2075c16a851501d5072e3748d65185a3e2467881ca99ff0a345ca4cfb83ae074c17b807f021533c63748c2d1aca019c23c8093106e486c8f181d103ae4a2c34c86ef19e203ac295855b08f637044018dc699e3359423c82bf05aa49ac6a64cdf83a2075c072875101c531e601292a8985b359404486d1012e00940118c2d0e521bd435e8c79175b1ca45d64c79812e3594044849319be30b4609807d00fe1b44394806708f2024c41a92710ea6019c2b88c57093249b469f85d309fe3642609c09700461b4437a80250e521af4325857d0b1e304c3a94c2d80ce11e4049883524e2220c6b280890da230b463c86fb25161a643758d03292a4cac6a24cdf9aca0224509806708f2024c41a88830da230b4a8c8c79892651a49819496985b019c04988351106025c03f8d67261e353a506c47b23b249aa494c4fb2b9503de29580f691870b8c66946e983a2005404b80550dd2230c6b2808912522834325857b0aaa03a415f8053006611e46a693f51aa5283637d8015012e0154a4c95b51419230e6b2808912521bec00a88c3012d24a649486e9002a025c6b2808908f2))))) (q (q (q (ReplayFast.packedGroup 6 0x12842bd543f87fe0b5a7cec0490155201e38d927b0dee201a143c28704f609bc7ce42879c96098c7244271850e09c41378e56850f3eec1438e4a8ee340248058771200d50f637b87c30d4a1c6a29ec5190a79470e15a91c2a873046c0e253cb83f24f2c8be5437905e25ca992c41b264950c602482d6a853111422f542780fa494aa10c44308b5507617f82f90e02505e03c93389b3b19b46ce5195889a4652a01c0db05ad4ffe0c0838ca7eb054c1b34df18cd237c29f7c6570a661fba9f5c08327294fa69df85faa7cf10cc1d08454a193464c8c3811b2191496e228925aa7c30c840878350a7b70ffc1ac53d3881e1fb29e8c7bf10190b7e21282df06a14f2e0b292d8a7731b741ac53b18572470a9d6c70f0fc14e8e29287650e654e6e0768451272f45f42b89004a7130f0c18f8ce6a70b467c2325383a6f6413438282fa8257199c214812aa6ef1ebc9bd535b8f5238229acc7a9235d4d2e09f835082571ea44004125836a07e2002c12b000a04929a2c6410c8e158a8cec20d23394d0e8e08972a3b31dbc8ec5325a2f22194212865b19d225cc3f783ff018e4c9299ec2b5080949e60b59278a66701d4056532da5b245f28ccc0e123314c9639a82dca61b07dc96cc10525b14c160e481c300ee02b2976c61d0b364bb2981c65b0fdd4be68bc87eea5d7041c9c452df83aa0c848ca52d78cb6106c96b81dca433040c90c52d7a382461a969c4812b194b3e334919ea553020c12c529d83a2147c336878b0af54a6e1ff82fa9c1719947055295886e0eec66e8a30a4fb0d5c68885c8a4db109c967526582860d5a92dc93100fe45f2920c44b101948de0ab81a6a43f0ffc1fa8352a43303f4018520b88e6500a8ffc1f92346062a8fcc3230f2147ce1a9835500ae08ba8ecc44f021247da8e1c5250e65467619080309b3f19942408d9f0b85466633681e8a1ab2e541ac50c98f260d626f1c7bd1bc51576332855ca09b0bec82682fe8f1748ec32687030f1617c43e1503fa2ca40fc95c4c8d886a3232837c07f2665413603f9338a07f01440734c8d88663232816c44f23ed3e2619184049f0b1a9435087c29e2b0b7c1ac4d2d88e634b276fc0831261385666e924a9c27009c0c54e118e7a407a706c07904a9382e240855c857b030415e4e098902189c2e44e01843636426fdc451101937c60a481e89bd71db435e4de38f6e1af26d4c6651b5133b63348cec9bbf16742e14dd3856a14826e7c58f0ac9372e08d87930b91371e313956c9b8319d40f94dbd8b1e493a6ddc58f273536e621580e105b907b60a981ec9b6b1d9c2904dab889210126d4c4812a41346e2138d1a9b4f057c6d1c67503e1367e323855c9b3b10940a480e103d1365e39e953a9b2b1cfc80f42df87fe0b7a6c9c42722c9364615882d89b1f01bc8e14d8b84ee52526c3c04328fd34166818d0486d712e41b54d8584d64dda6c0c0651be1030e0e880c29aff103cacb4d7d80ca57026bdc4c52b7d35de13c948e85a3011c1684d75851a50a26b9c0652331335e28f8cd68a2b344c28a42178d9a085a538ca711c21336e01c8cda9ad3112caa44d498b3655ea6a2c6752b39340601b8d0086f30de476f4d438826536a6a0c42529e134fe02194809a7b0194a2c4d3b807e4c1269cc04727e934de08a8f149a6b184491b47e580d64f42393c7e50e4d23be3f288ee855f080c157451d88d6147267cc41719f125ce20d89728ac3197c2b048c380f6230a699c047287934c60399496845b1b841164d2b8846551a68ec4d12659346e33494d29a331984a88422b80a608aa68bc26d25f1345686a87c50f9a1f2c86448ff83a223fa119c6dd0465344e2388da29a23016c9e94d0f884654f2686c66f2ae9342e28193b89a13021c9054d07888a490c9cb88089a0b03b450991830dfa1f0a681c4432b0533f6227876d0496472a67dc6510b161a0267cc6592b3533d632a84130c2619fc8ef959299e748742ac82d699e34ae4ac880e699db459495c80bb23f933ae0a381e899d3106c32d886522f20774a74918699cf10a40a187a906a9338e12392d499bf147c2c8857e99b3113408481f499af4f842af4cd58856543a669c6730c0e057c2ef91610c5e55f2666c81723dd331633886550cfd30b60c093ee9827197c2c8868e962f49040f84a4587f60fc416c4a43884e079243dc0b7007a21ea518c67502aa07c250bc4472959284e2288808941b0ffc1f9821b05b126fe17d82ff0176538a4b9c65b03bd158628f85910ac1253e03f92c48aaf155c2bf494d8ea248f2418c83103e5155e96680810af508ce02982d5046515262a485570c9924ee36c95cc86d700ec36094310dce00ec360860f27ce11f21b4c36b07ce0da212ec25d03f124a60329382918713c46d8469b8dba0b4c1174645a7ba13dc27a93b88a2b1b542749427010e473427ac6650a3e489223cc077021e06b40c541ff83aa075c0ff4379898e134c6d54217866e085a07ac58f25c9022604480f5199903ee1e8829c81ef354c6ae84b71aad03d697584791aca07540eb80f5012e3e2495a855b01ee082401884710d360a4c4a740f7a5d6075c0e880f5012e038c15f8d65256a156c2958c1301ee12cc23c81d301f64b3451882e30c8a145449440fb81ea025c9758d651826075c20181d507fa0be407d8a1712b2331207dc47901ee) (ReplayFast.packedGroup 6 0x18842fd566380fa01fca3d5661a3c64cbab2fc6530ca2309ab2ec65327a5596e2cd92250ace17eab2cd21d06961722b2bc6530ca232f2b2ac2e905ca3ef2b29c67311a9428617482e521410c2656c8adf06122b52b28cad7060a2b62418c673086e20c2b27ccdd03e55936a918ae890b31bb442c54e78872539ab25c6470b0559261db83a115e1591e46d8682ac8b184c3ef564387462abab20c40b081e2c3a2edc6710bb558fe1d48b2e9c27007c70954bd883252f29f0c21b27c158b60b793cb0d721abc3e1551f88a2547a92bc667103e1fe43ff924907e21dac4054bad8e8a1d2c335851f25ca15fc37f86bd175a495cb0f962cac7b10f451855a5ab4a23c2b03c66724921ff2981c41b10ca45e44b99303018e581ab19c60f02aa546451855e7a3de2c7422295e7060e2c3295ec11b257953e63cc94f8aa731114a9c5631888a20226a4c6691a9148be917837e86570f141e5832aac1f583cb1886bca9e358cca7852c9888a58cc921880901824b22b1dc6d1053d500e10e9402aa7719a42e241e188a2074421791b32a7504e606d813903c10e061eb8fd4822b0e0408a5639836207e2b1bc04d015158d631094a6ac67009c010810aa503467c940563198f200ac085562f8ada490ab16c80907e21ff2a8fc1d32366547a08ac1150f1a0caaa85c43b2a15589633681392c49576e0b395daaa730f2ca9c519988564662b0dc42b2c3533ae334842b01b633aa6ddc6651b7558ae22181f899af335c3aa47eb8e7e1faab14c4090679589e0a788f4ac4b03740f15623881e1fbaac5c6cd24d54b2e8e7959119e24b2cac556218cd248920b5d2d902d600c2b0fc70325011fae3cc87eaa7eb0c6c1cd93f4ac3b141c9b3423b8d421b7411d55b5ab6a15fab0dc13d233123fe0e891b30cda23fc28f91a326592536216894cac331dbc3c85595ab8e56541b45617863610ccae3959506c9580610e9600ac2b189c3425613885a10128dfc413237d12362468564ac230b5c39486dd0ea5583e01480230215583622596050eca2032b05c7470e9a378aa39c45103a646cca3987feac131114af3436787360d9aa39c74728e5581e39a82daa99b10e4a6652378c1e48dab02c6bd1bc61dac406560380a20532b00c0df05ad1e3e3c785a3065557fe1cb95c6abfb0c9c1c555fb86360cea3c8c247088e472a278c4f1015516962d28790abf30ca420255f7804e006407255f588024aaa66cc14f19b157ce33387feaa3710fca8d55f18cce166c30e94470bf557be20a8d96abdb0eb4a568d42abd7081c104829eabd3012407251bb888646eaaf3c41f08c156f632d95bcabcb1efc9bd55e382aa069a9e8c44b27a1578621f83c508b9577e3cb879b0d3d0bbe1238a1705fa0ffc177529b9ade13d2671d5df142d07be0f7814f2ade338c401929aabbf0ffc6715511aa22219a8dfd1bf115a57761d78454a327106c8c955db864a338a178c59f0b3a0caa060c2f10181209608f81231049270636c89c0906720cc49655d982ea1efc98455d784a60be2aeac6d70461574e369871b0d5a1eb2ae7c6d705b5572eacd8647249d56f6ade91aaa32721948bc9193066a461aae4c6d50b91571e2198454922b106c32d886522f224526d3c43b1b4d24564b989150fdd571643281dcaa17057c33a83672a1607c2ae0c44108b956fe36987acab7b24dc4178d42a9f3196ca7c47f18cb6106c3f88972a82b014ca0a55bb89e217eaa4dd49b1f9547ce3d491f2ab73014c0288350ab6f20448f755b58b0612842cb55b38e56160a8f9c42923e62002ad7c01f002a039aad6c02b003a038a9a5c221269556ae33285630c8e172a92ec42724b9569e117804d06a1497609d925d2a8549a697a9268a2df113c8b7529d8ede4a72ad2c62f0bbd04260848cd90a3e1dbc9bd95a38afe518c2c79374ab430adc06b8522ab3f1554351487b8836464c43d8972a7d312849f446b38d661aac3e1559d8c36166cacdc48123e9565e36c8754924f228c493557b8e0a1f0a177c80305dd55d615b9544aadb082c10482faaa9314949125547884e37c40a4925c845f0d44370822e85df0bbc1c54deb8ed237aaa9ec17d02ee00c2a33c665244936f628f8dbc81830304a33553b8cde0744a9294730e5203b2a8fc66b247a1d14a3954cf8f66533aa8ec59b0b96171c30d8558a65b467c996526d8f5249b2a8cc8712a2321740d3550f810a4b92a75c57f0b021494a75525d8dc249741a846e186a21b841aa4dab863e36aaa81c11b2ac947ce1a986dd23e508ee14f82a500f2481a11cc23b04725472a78c07d030953a68c79186a7ff0c7c9ff54e38a5e34caa6dc41d2ab9534e18f8d68a0f7110c8dc47f190d61fc2138c27120f63932a2ac6f528a917d62fa8dfaa95b223c22a54ab8b2e401258bc675162d524e3b2949282d705ac0fb54a7894217eaa4dc2671f6952660b8951ea8e7284c07686fd27090d06212834128e5525e21282252861525640588090eca378aa49c76b2b0d523e06a80c4a0f70a14135907aa907106c8c9504d8ede4dec382904ca90312e474a547f8af217faa3dc31f0711432620d90c8a8f312a4a765437818e50da3f8c9390fe151ce1678404a8e307e403e917c828b10940a280db03c151b696c81f4a8d3190c2c154638a3e160aa2cc0770309515637b880ca89b494c96682dca887)) (q (ReplayFast.packedGroup 6 0x56242af972f8e6a5cb60639343a686351ab95c46f1fcd5986239846f08ea19942e1855d0abe1e4c39a80c70fe1372e8c38dcb29054e7636084d32cc10dce1b9939cae531a843558756a6df01e49b7572780c21364049570980c600e40cc827b01295b9603296e511725c22b92d3af066a22f2b91c4190e7e194c3f74cad8a6232b2b84c6c72e115c7eb8f90071ff212fc7f54f71ae463dc42ea8ff4ae47174c2e88f7ca7cb4f942e2571b8d925c6ab90c7d31fe55c7eb8f8ffb09863fa2b8fc4d5097a3fb2b8ec5850b0135ce37984c11ae5316e388870f18b5547e330951eae370b1c13a926a9a27016c6899474a34f106c8d38d46ae3306f40574cf780ee33dab8bc06d27195c26020970888f30d742e78478ae2b019c01b819f01294abe13792aeae271bd438e5711a6d20252b87d1e32e1b1b04269932eacc35b9cb308836ac3f11c4b0f570b806a024ab84c53508f551962699464ae0f1bcc13087e52302095aa8fc4232a3d5c16163926a9dc30b1c770570380f2013414580acae031a1ca2d56ff8dbe45eab7ec58b0e7a2d82b7dc7410e7e2d42b7cc6f50e020a82827c665209e172ab7bcd092deb159c91256f388321cfc5b056f18ce62d82830c44720c15bbe1d195c6addb054c925839b2a31488e28f9222add700ec363847c925f1b3c497421980861b3410c5415869650522e6c07700961732443c7e5023a210c44356e980ea02aab72c0352dc92dce01c8b72adcf0194b72c26b01254a9637992a4adc70a645ca4f9f9f3e3ed41328e4cadc3011c10c56df8cca158ab6ec65d0b855b6e32386430b8524be497847eadb316345a24c378e8230dab58c6130d055aae0a9843b2af9547e40a87fca2f7197430c917a9e2b109410d8f14a9cb196c33e91dd230d4dfeacc937f0ea54b26211881508c1495e2c9869092870c7c1e194e482cb113494c81f902ca4862251c65512862b24b5584a302120c3456145ad8a3e074c92b80ed14261d2c3a2876b2501128e32a894315925ac4b5584a3235e379a251c65512862b24b5585ad0b1e2b2c55e843709465ac43d48ac508120ebc3088d07adb211524a1c6551286251cb5896ab0c9e108cb6b88112aa61ff43cf8d06975b074c27a45ad8caa5ac4b5585ad15922eb4560923d902225325d6c6550c9e5aacb5885ad1592108cb6b84a31286251c15f923d2db62044222949524a2547c5d691ef25915b6e4088df4a47b5ac432a85ad1592108cb558811247916b632a85ad1bcf0c4c56045ad8caa5aac28f84a32d62193c8d787512a4212042d685b7159618446f3864cadb3591c45844a3adb2128c2c296ab0a3e1dac2bd44a38caa5b6425196daadb319542c296b12d56193cb6c96db8b1a2b2ab6cc51f1286251c24095210e6a1d2c3a286bd0b3a022432645218e8a1482b6bc74b0f4a2002b6ac4092bb95abe408924cabb719c4303867eab27104c0ee535b82864d6a6e3c6691b8d0dae033836a9af700e46bd5575881a5aba9d8c3c92bb536d615c8db4842f010c10b4ce58da633922d2c4132b250406080957486530ca42d247698ed24ec2b69c40301121cd41fb82dcaadb00e47d242e18b6e0b82a29c04728a526feab689be82b301a40ac4c4d829e31328d4c4672351334e3d98cd296c3194c5b0554b810a552ab65c40d2d9557e60ea95f8a14323e46624eb38bda5b0a744ce8909963aca79dc3fd09e93c7e8508f1f05ce3ceab68c4190fd95b3e329865513b95b3620b81dead5f105cb5756cba95a077aa04c12f281147068e09522ad9310dc51852d181064b4293bc43724ed5b1ea918b04ad175a2c56c56c589ce18aab61c085096121b64368680ad83171c2e287ab2d7f0154248473395e60eec55342bb85761ccab5ec14929ad5a3eb4785caad77191c32185c6ad73105c0ee56b788522002013c0270032039ab5ac5351da55a9610396a4ad6719bc40056b18ca619545694bdb8ca619545ed56af883631da117c019064204dc1174df1884e37c2b56c6112d592fa62cf8be8ad5b184c55956ab8caa1944566568386465a0ab54c4d321c936ae0e98daaad4f10340ef56a584160b62b42d68515a95a8e39a8088ad4318444e7569f8c222eaa774c2c7058a3ba2b26d64d15ad33c633791cf017633c2b4ec6d30dae0d4ab36c05b2cd95a6e41587dead3310a4ac38800ad2f0fec0fc5695829e55f2b49c43d2af958b6228962d03f158561e781432c2950262cf9408acfb59f456b425d8e0a4b0c12e569185620b5ab3dc2072cf55a3e90e8356acfb2af467c8ae2ac5b11446fd9583230659f4b16568d863e112c1c44be986422fa2a51c6dd294550261909408ad172c4c6d38b1aad131eec9bd565986925962b43c6530caa19445ef568595ae0c3c56f56838f464aaab40c6530ca22d422d9c017002a042a2d4c5b30b5159fe6fd845126ea07e2b3ec6bb0d621f0ab3dc209053959e64328cf8a9af1094a6b567787f20fc41ac567580960d62b39c39508a957f622587b72bf959c66f68096acdf01ec02680ac90db21b40f8557d8ce655f40f850619bc6203282ec31f20b940ce830903304ce09fc73a50339cca09cc8195061a0c23acc132909c96e3184c3088b70acdb109402a80591e295946b288adeacd70ffc1fa8358acd304bc09f92eaaccf1b5c36992bb05b60b6402893da8be317c4a23566582de) (q (ReplayFast.packedGroup 6 0x17ec0a7886c92fb03dc4c1847108ea27ac30386131496266469085fb147e053c76b469781ee260c3b784711aba3fe47f5919f0ae24a64341901111ee200c8ba93cf201e25f44f58a4b0d2e17645278811148125f607b89830d0623dc8ba894b01ee260c339843d03e217644be450d8d5e1a9c238846f0a1a029c38d577d8b1625dabb6c40f1b2d45deb6491772b512906339916103e210f452049f593d60c344fa4a81aeda2a02bbdc9bd2de62772bbcc64f2ed207448cf52838b0a4a0abbbc04113114a0e238802508e600ac941857aadb3162cb6c5775898e3a1abb9c8d911f95dc621b86318c621152bb7c089233d59e6b3c88f89a4311c423a81751a41280e50189b6aedb01044e554d9a9b223e2b23d647126d42be83a8261215d5dae0e8866d233d280e0208a02aed3195432889d29357184c30389aaaecf0a6438f57658e121f82967c1d1259d5d8e4089250aec3463cad4553b88de11d4a9d575f885e07a28f3c3bf23cd5d3620e974caebb1144ac1575b88520d52bacc6670b955d5e25d8e56aeab0c6c1ce87b32a1540e681c826b1cd55d4e1e68d2aaea311bc23a86670b895d3e0e8866f233d28365068d40ae9b0c7c1df8354ae97274c4ee86b50d4e0074237802b01d61d6c4de95230e8624dc87e8eed11b614c43415749881e4f9ab98c31f077e10fc1c44ee580822a6435a86a7003a11bc01580eb0eb628e40678cf91dca3bb4432852f2e613e7e8ef8682953f1c44b224287850e3e7a536ca8108e211bc309860713662a7c6a494ed02de05d44ee814f140629b4206916122ee5bba07bc0f70d5e1a9cba48718aaab197caaa57498b264afa541ca830d6a1a9c2398475151a1d4c39e8d650c995d1e330974588e611d4b9f57418cc2203c347467983a219e207bcd19112203dc238846f0b261432b9fc1d30c9928b639e873f145903de07b8a8cae733dc47ba4317858a0c5ca52528588824a12448c8912e7e130cb9c84b30d5e1a9c23787191fb95cfe237973908e23f5ab9cc891096e133c23897391fd95cee3318692ae0b1b24b8247f1858a1fc2b90c2c704ad5c7e163970691232244b9c900691235c7c25c846f1fb50c5e448831685df112c177571f88e23faaac4c2c51dd524be023892ea79f11c423a85f8a32715c475b4ed78ce610ec4364cefae4626f245ed3cf1fa51a5e3348041128d1656226917c81ef010407b8663128d03de02087e701ee165445e869719de188c45e869099df03dc4e786632e7e1a4234bc0f70b2a11cc23a86970c46273c331864c9527197cac449718cbe039245ec59301ee1f9c0208595139e19e6331919e8b2b1ad4353801d08de00ac0e88d53139e1d642ca80e513a61d4c67785351ac903de238846f01ed0106238846f0cf2010407bc8bd152603dc6ab84b512e12a4e549847308ea3b5c8c986890c99464e23897392e3d3b5e2398475198f1a2c3264a93917a11c47fb973b096e25c480848bd952611c42378fe71fae354c25e973f1fb5010633c84b308e211bcba0973900823f5c7ee84c70986393c7ed89830d0623e48bc9187117a06f43e98fc2917b009400e80aa808319e4ba08cc7096e0104063897310ca464a020c679198e12e4ba09739096612dc80384bb1cae5c847e587e7004a007476b80412e8a4d9ca1180ab1ea63ddc0c8810d117a464e47c8683130522f68c988bd22f2461c365847eae8b1ad4353852b0a6a1d4c8095721804a0074b904cc78cf25ce42598471004a00747f684d3099e39447f58cc71f8a5c860de80aa998f19e423897391fda133c7f5846f198e11cc2d4867908e25ce4b908fecae874604a1d57418cf25d04238846f2e863f5c25f8fdcae8712d42658fecae835ce433c573b88e211bc7f384b51fed5ce625986af0d4e1c62a40c4d329014f6e10d93db234947068e08cf8ae6323e4341572b840608141f756dd8cb622a46a35661905a1e0a4b8d7331ab65cfc802467992e219e431196dc9b9f107418f83bf19d119e64c1867912e25cac4bb8dcf0d06180c2c796609b9f5cac4bb897108de23e4432917912e6351c06387351b9d5caeb95973111f221948bc89730a6a351ab98c67912e2196c34186810ce619c4238847512fa5cc4b32894aae63184c4a0572b8cf211bc7ec86791526260c4b8858f12ee106c32d96fd1b2e1cf431b88a895272a4cb95846f0d16354c8cf4a9388de3f6233cc9712e725cc433c973b0b0a2a4ab9fc689233d5cee29587e71b9624dc41789730a661ad4353846f0ea63f7a6e5c41b1b2d19e633c86030cb65cfcb9d88f91b955cfe33c865b2e8223e4b9f574190ca45e42c2846f2e815ce64b886790b0a196c23797392e622a4cb9f88f910ca45e4ba0c9731a8e031c39a856512ed5cfe3018dcb8c36372ab98c6230cf12a4e54986652e61372eb9f867e8cf319e4b6e8982934f14cc7ef467988de19e46e589a68cf35cfc33c858508ea11c42fc84732886200c808573f8ce225f24d3c9a70cb619fcb9ec60712f9269e32d89a70cfd5cee20d886522f24fbc4b949a78b0a59842c2858b0d6a1abc353847108e61ae423a86132886269c2be96650ede583a6e5c8f910ca45e46e557398a6214bc9a156dd88de11d432e96dd0b8a5cde3c9811b25ad5b7623784752db95cce3468d6f2e655cd620d868311f245e46cb57338d0e467ab98c47308de) (ReplayFast.packedGroup 6 0x12424f8c05727e527ae913947693cf4d9c2e549df93be1cfc39e8c6c93bf32c43a08c6e93af1b443aa49c780f20a4c9b848b99a7622e4b8549c580ca2dca4dec28f2e3126de1638da09307012c03b81ad015525ae2c8851f0ede48ec94e8cdf0af61ef43df81070961227e1d691769123166c30c85c28d4f002416e82d90176483a0ffc1ff05b11436004844705620c7c17a92df03ae5b4cadc80312cc6575a23ac3ff07ea0d42238cf6d1c9a064c7a6446f88de2dbc1d78b6a88df0ed41dd8c4086df002436e95cc83ff00240ff809680073494001928a81ef00649794041801257f46f5402f83920dbc0e0401d803a395c1358fba803b0a141368e4a8013007448188b30011007600e804101ee260c9418682801300742378009259e26da004c46f003a1a9c18989e7005e002420696ef13ea0c544f8879113bd11be02080f71306007435384370ce64a0c34188f722ea07cc07789bc81d710dcabe404181ee260c075801d0d4e11c423784750c06010430389fd1a4235244f885fb14060e8c3339751233e06bc6a840418c0603ac2868041112204f4a9d404181ee260c33986a7086e002423886550082227c08d916310c621948ba88f903e61a04077971c913f180c07b8983005e5d44536489181ee260c30389d68a1b03dc4c186730c0603ac353847108ea34842fd814f22c245d445588f7113e2714448850d0b0a1a044b5935b2d9d2246301889101ee260c3538a6312825a824e2c0eb08de352244fc0f713061a9c23a84710bf6053c8b08871113e17e43d780eb1a4211bc4e38d491389271e07b89830d4e11d423885fb029e45848ba88f7115603ac6908673086e224432a840d0d0211542c2850d1949271635389c511ea271a4b5c0f7130603ac23784751b8e5da24a5c5d91fd5007600e80ea928f22cc4a0c40d2ddd1a9e017896a81d71a9c07592cf128d03ae017867712d6250420683bb01d6252c94197712d61277681d88f881d700bc00480ed01d65d12436c409075a1152353c0f71305143e225880a805f0024017974512ee19a4436402f8a1e002435392c1136646f49bd802f20dd274e21f89d28d730efc91446b58c260092017c4410a1e107c22d800913660ac401786b906560a443c484048d5f111440646a78d6a1abc35386b92c1e26f6004920a936711048e542eb9f7e408c1758f06931b054c76b4989877e34aa4bec93711b65ac2287c0f7130626342878585131225f432a86b50d4e1d540208a39136626f443288f92d6126f667c96cd1532031c8eb498da59e2624287858501ee260c004898d137a5ac447c924322f22044b9189dc93a70efca1a49cf9a6e10124e5d04504ea526a4ccced11f460b2c7f749898a1e161407b8983003a25f4aa8898892fb20444be4989940619ccbbb977a803b002400e962c92fb002492149779022490a4b8c6130cfd25762108ef68cf312fc26c8e8481ef03dcb99850f801234b2015c41d23cd00967cf85a480130094015800888e720448f243798a6214bc76c402b930625f4bbe4025801216142878679004a00ac4e985890c46273a012ca932ace0092015c50f0c4600242c2802b001216140209567151900ae35786a708e211bc32e871914e2467a012c6b50d4e1cd43a9865f2edd0026004898912ba143c00e802b004a19e41bc80e312ed0de63308a4f07ee1ffa012c97113120de44ae850f0c06260c34188f7120645d44598999004a289c4de89e70caa1034b7791612b5220c41868315144a053c1ca80ef1436338c50340258d0623e48bc8a2d13d62194189847308de272c01284170caa3c4c0ef49eb95020c4c51c4999801226244ae89ea92e300244c4895d0a1e180c4b88983133227aebb5974f13d6407a4ccd7450cca2662516c04119dd2666ba28667147d25c6ba2895d0a1e007401586792e8e25c44bb400993120de44ae850f00121a24075c667102d00964e58a2719f229d2004c025003a00ac8cf81d1133203ac004499983a23b924c4c95d0e6a5dbc35a86a713321d5a4bbc6b50d4e1d544bb865f0d0e27ac7fe49778d6a1a9c3aa847308de467c2b189eb1ac90de696783791006204c408895d0d6a1a9c3aa89830a1e180c3af95ad23ae27ac80e8977147201044de4977aed22624b918935126e20b446d87830cfa251c4bb87c50c6e033ca5e49eb945a28e43a08a9886f3143c1bc89eb0cce5a8caa94379a59e257428786030d6a1abc3538471004a007423787552b5a475c51f89830cba18943118a83233e02ac38c8378a3af11cc23796de9dcb0074239846f0056038c2b14a4b87a21a5a4aed2cf12b91e26525808886f30de43c4495d8ede3b944b5830d12b93c4e06391d69dcb251c02094f713112a1e20f94d4949f19848cf4a4b8efa3582520cfd92d6a3ff251fcee52e95076e08d80c703b51e26789878893d711cc23784750b5616a4bac49ab882e0b240ef450d88e211bc28649998cd61d5234bc42108b5143e44886af0d4e1a5c287871913325dac8cf89cf0cd60104546450f8d2e163c28749999ade200c92f450f8d2e25f42878ff892fb4a0cba2976b0cd621b6bbb89468d2f1a5c07b977d13051a5e34b886d0ae2143e07b8983112211c42378607200a200c9e789ab150e1436286850e90db4a644a580f713065de434b973d0ede4a644be843d01ee260c339847108ea)))) (q (q (ReplayFast.packedGroup 6 0x1012071c0e312b2259a071c2090416375a00dc01b01c5375e22795189a9b057c7bf4d0d898e13647fb856d200930d601f8c3524d52a5632c96ca92b30c344ac4a5b872e0c6cb144a35889e1012239c44508e528ae32385730bf1288647c8cfa943b103432c81dc942b10941a84a098c0a3312502d47f1bf5192e3c9864a93c7189495f49d98782538a4ebc6252aa9270e1a9973706a126ee49c88b32ddd26e632989af881e0ebcbb088f09337194cb2e8993a3ba576a4a9c2c9058e3b32168c2c505a11fc6339924a8d7753a422a46b78c1e1ecc3ee46b18ce6184c354c6530cfd192e08d917a850f203c68641858cde5d7a07dc45529fa1f7a071c9670626254a04bc4192df9006e222801a805b169c2a540298c46561a011c67f23be5b3200dc01b04160834211809680371aa435d86b701f61fc4011802d083a108422c801b0f5a276401495011ed255fc09089ba805327644cd873f13ad006e07d87f1005a108420e89d900461adc35886a904121aec10381bd07a21eb400d953b0b924cdc937401b8d521aec3d6801b040e00a40718286805b008c35b820b041a101410382c71a99008e3f8820b004600b410689af079a52bc20e8993144210140e989e3030a192a4d7c7f101f6082c10689af012f025c20249af8d521aec21084590f5a26bc4ec89c3140a0f444dc49d9803600b40db814c9387082410390ae8fe303ec35b87350d621aa400d802908b610844e18a3513b21cf43f88a2a93b3082410394949387116c4e182070412272c12f86b10d521c6a4ebc20714b628244ec49c381f61adc210873f142a57ac39a86b10d52006c0148741152a1fc638c85030a12038c2b2428785920b1c77140fb8d6e0a1c4eb80b30842107407d89c30fe128260908a088fe31aa410486bb040e1eb43f88a05058e41d24e1c209040e26bca9d82c71cda09ac81e40fb8d52006c01686bb040e03ec95887ad138626bc1638fb29387081c83a89c31ed128261638f4a93af0a1c23049c3858e54f2143c6b7041608341438405050e116c10382091bae0744354801b005a1aec6a682c7140a45c407d92b1135e1eb44dcd53d1ead0a1e22c89b9040e082414349b988b259ec50a873f14091fc6ad190388d6f02248d986b704be1ac43548209040e1c6c93746b78842107435486bb040e1adc4dc8a09142a28143d687990fe11ade210841d0d52006c01686bb13ae116495886b70f5a270a4ebc01b005257ac07189d68d6f108420e801b005a11649588ed914b6287435b93428fe31fc47d74ed98d521aec3d682072051270e103902913851ade35b86a9040e1d54a7540fb8412081c07d49d78d6e275c35d82071db23f347d594eb2b7e2874199901a812f006c011802903a2038c04b55a384ee098473c52d98cbe4b62ac7c66324ad26ee4ec873f1375482e33a81552415561e2c9868eab03104caf6557f8e7e296a81ac62d2069554eb2a8f08935f28743cc8a349337266c3cc89aeaa7b28744c98121137554ee5048799142954663b782faaa031cfc4d754eb85920b147d5436786360d9a1b7c7bb10090c9e22382b105fe07442158405064a0c9c1b780d501b600c2a05c7a92815538e1239228a97b5bec584873d161d526e20d86732df9525614f89cb1409039600f801501c903d625080f4a593110c964518982be0e743d9843b2311337666e81f09b730c7c1e183548a431d446dc42b985721482a49c1550c1255f2a36c451253229c428f91a2a8af20c49e7c0ef20594f2e226920ea5831dbc960530d888245c2979c6090cfd4bae2328808a5b3164434a52878842198ca54928722c9293e8be9471149d4b3e3dd87b50d794ace3048cc4a50f58ac81d8f0aa50710bc33781472b0123fe22188fe86df0ac417c91b106de0b5a93cc51f2b45497e94c92498ae203b2913c8132c6140b63b7902c8ebb171c3ae85c2a43345d48b0520fa2fa00240fc520b886e47f6a8c81f0a3f70eec2079176a33721948bc948323361fb28f3c80f08521ff28f2c6611012119440551d78ed61d9435e48b9899a22e26f7c03904ca01946f78242a33f0b3c1698404a33b1bccae892872dcd45fe051809d006141be135930ea0c300ec26680652afd411616480d2a07702ec02880089f771344a2b4fa3a2fa0fc495c4f9f8f5254740954f4d86ae3444ad544658dfa1ffc39484649e2701ac987475b92761ca43cf875a9def345c94b949c9dcb1ca437f86bc9daf018401a808e9d0b218c4968ed08abf196cb658e85234d120e24180dd0abd3b464b98d471d0b031c39a85609bd714943b2857e8e3b1b4438e4de3a0ba1f0a2a2c5450c9900062608000801300248bf4dc7801241820b2c00902c916b600485ac9a6f0024b4c4d2d80124672692c0092cd13486004960699df0024b054ced801254f20b5c00902d533560049278994b0024b024c6f801258325b9c00926192dae0048dea95330024a494a93801253aa546c00928d92a0e00493ca95030024a4a4a7580124baa538c00925b129b6004921894c700246f14a4f801233b24dfc009137d24ee004893a947f002466a4a398012563a516c00923f5289e0049586944b00248fe4a1b80125402503c0092565280e00492488a8300242a044658012119235ec0090d7900c6004803093fb1334a7149f580c6066404744eb809e01ec27584b109ea) (q (ReplayFast.packedGroup 6 0x3f4c14b94332baa1bd41969023024e22249874929806e35cc80181591b0a34bc811400180023ec4494900f09fe48742d38d6d2445254eb8c8fd2925335b40008fb109d224a47fa44e980b613a48e684f5289124a60008fb1125239746b6944f1f7e09ac7ac81a1006e0194262931c92530a64281872080033d6401f8fbf0002400ca28856f09f63b747fa8187201e0cc472e8293009e4cca198c2c5008609dc0d080671b0e023c8138837243634fc6728fd2830f0b1402193511cba09dc03393b505223f4c0ac8186800300fc7df8001201e4d4472e93b505223f4c0ac85b71eb23f4c1988e5d041e409c1ab8d87155a019c0df92f71fe900067ac803f1f7e00043428e5d0526013c05646858c06022c13b84d703422bd45598291039100063018f59008612cc28184e91cba3fd413b81a10002528441b902324364a7c17b82910d0a3f4c55583071a7d22f631285968653043443e4159834a067c80785b91eb100fe6b6803f1fea056472e83291fca191445e90168d3b1e0480145018ada11e63bb902286530ca423c900286530ca4783803f1fea1de42bc902288f30ca4783803f0ade3fd2194c1591cba11e476e804900d60b94023803f1fea01ec130850120061e0480b86f909ee1a74494825710ee211c07c80b50efe407400d86d128823b941948030925300fc7fa81591cba13dc37c82c72b62407234ed0030ef2408a280c1591cba11e476e804900d600fc7fa82610ada408c376930f110a486cb828257203a0afc2aa80e7016a366a23cc06b0d9e00fc7fa8261058a529405b8877186a220c298930f08f1056601f8ff500721a747f288bd202e1be449484d1099a403c80192150ade3df4783850102b23b72494c8bd202e1a747f286cf0072019401f8ff504c2362c76e85011e0e15bc801953b20c23684811852b0a5e0afc9b5901c917b00fc7fa86c98eee1e0423cc47920451a76032803f1fea098434e90170d924c3c68b90230af23c1a364c039110a220c90d94531a465c142598edd0ab2407234ec03f266a3fd2280c2e5007e3fd413086cf0a025c1412b901d057e1b2445e901726d61a748119003099a54ea45ec06504c2134c494888328a51a7601f869d1fe91b26295855520c2400a280c06510ee21fc441883b261e518481184cd08f315b48014159808e0b9413094a5016e056443b403f84c201cc2808479007e397426084bb098a400c7f2900f28a23b746979023261e221490d85b72896409a01fc47909661404379807304c200fc7f280470d9e12d425b9003201e4bc47e986c9110a486ca0f970504ae50ec76e901d057e409c2aa972928811b2698787e5204615c4783403f8a0211e4259804f04c200fc80184bd201e508c97885b70b723df47e990271eb2010c086819510f900fe2808d0b0a561bcc0398261041e2f64a28901d1dba254c10a803f110e21dc7838883261e15462b8902288f3140410785511cba1b24801850908f23f945ec9451203a0b6c4a98b0688f314042a88e5d0d92400c284849304c222f423c8fd3053606c405845518072315a280d0170a021e0478890028a03405c3798261041e08d425984c7097e12e42618e5d20063f948078551009e1404691807510ee3c1c44187e48aa3405c10782351dba3c4425984c70972130c72e8fe5201e01242a8850101ca56bc334842b0b724592788c07304c24eec72e8f1128a700e441a8092a7773c4445b877d203a2f649cf8fe48d931b24991c781202d1b2613093c51e0e01d49918edd00923c4443b88b728a63f9428185592776407414d86c92e0a0b1c7e9804304263d6419993f98b82409a991c2612646408c6568fe50a064fe437a944b2a7b5104813447988f254f2952c87f117e4e7a23cc6f300e64ff444288c5048611e495248bd9fea098445e829b25e2403c62cc5ff1ee2316245ecf7d04c222f2a9ed4011eb154ee4e29297a52e41baa8cc7d71fa554062ce9222850f559414385bb1a31152e0e8859b0a963522490c6530f32248447850afaa42122c85754eb8cce53aaa7ec42f2d6553ae36986d10ff153a6248854d8a9a150c94654e38076002c9fe883701294de601d84d126f152262689488a99f006400a818aa92b1a34282862aa90316948ef92b2a8ff0ebc54a54738e7a4d0aa05c3af0c614fd620688ab115a45d44329161032e07729b7d36f0ca22bda9b7c4a322d64d2e1898aeaa09b102482644838cda120a99bc61d28153e7e3338f9e913f102444f519583a64652996c04508fd4bae265948080531974014506f80ca41ba67bc04b19ed4b5630c93a48d7310fc35c48918cba22424e3c50b138d4ac6147936ea4d712fcb8b52378cd65b5a8ffc6cf2dc1479636992dc84330cdc10c4dd38e92374a11cc201047146cea3891fea15f074c996504d872e585a626c44f20991fae11a8c4c882310443f54ca58896329211dc6d1047541d61d494cea07b0ea491b4d8b807e362a488c27b122140e621d93f4a05310b4a39501b879e4d2a540c44b15013ebe91d82b9259d3eae96788089ed3108c2228ed89eaf166c7a5c61b294d3b8e0a794a69db3204497589769d9b074427a4dd7a6f61dbc15c8a6296d32dbc1898b6892cf194c57e4959902e4932318c6310cfd0836192816725a9082e40791e481c71e6489b401b8036038c20f96a50e6a0224105820d088a) (ReplayFast.packedGroup 6 0x173623c90030df6082410a8fe51ada043c91c808325523f4c4f882e305023ec42e68ff525ee403c0d286451e0e40ec66d8edc8c8b08547f284cd0076018445c80951dba20d4028884726da00c22e6cd6d010627c47d892391fa60a0410a8fe508f2400c266803b00ce024c281d3fd106d11e603f86fb042a3f942818e5d08f21414277900f1fea3dc403392391fa60a04a448fa1204d11e623c942f201d11e62818e5d042a3f9403f85cf1a123fd425d86fb0e3a40741048d6d1ee248e40418fd313e2212414081a51f623c1c8a584788a0701fc2e789c70a124f7480785cd1ee101fe03f94451f62140c3228e5d0a124ac2322c2151fca011c91c8f7d00c6156c460883d285e403c268819b04ee02522adc2151fca50bc672900f1a3a409a281c2151fca01fca228fb10d9e011c91c8f7d0a06397495884b309ee3fd403893cd0931140e03f94451f6208547f29003099a022c281827715f2156c2508ff48a0709dc3f5900280ff08547f28fd30a063974322807f200613341408af480ff01fc78386450a063974424c6fb1fa608547f28d6d050221247fa808713e2159c7d8884b09a216ac807484b8e3a40740308215136e3f92424c6fb0e3a407410a8fe5097600eca308837106a486c9389721267e3ec4a46902280ff19142818e5d1fa61bec10a8fe51ada01fc94f89f120460a047d887eb200615bc38e8ff5203a12ec03386eb2e4249cc24e47eb842a3f942668af48c8b140c72e8fd3041208547f28d6d096619147fa84f309de021c9b1900f200627c41ae8281034a3ec43f58cad1dba3eec81d88351efa215403194e302c51fae10a8fe50d9e39740d28f0700c25212322cfd30a06397414084b30ab7397403382151fca00ec9b480928a0733dc03c8a4705c61beca0b84471ada50147d8804b1fa6082410a8fe51efa0e341928031016a140c259850909ee400c7fa80710ab63c1c05d8edd04ea32b22add3570931140e02593a8842b156c72e8215202e140c9a88fbe8a0719140008215202e16e4807855b1cba140c42485cd1ee217fc7be803f1f6251147e982690fd5212610a90170ab6397441cc2990eb700fc7d846458ab639746b68645042a405a2adc001042a405c2dc855b1f6251148078fd30b821a763ea90268ab7000402c8215202e156c7fa85150d09156e13b80010b72403c2628067092600e42ad8f7d1ee2066cb88455b807e3efc0008215202e16e480792391fa6156c9fc45438a8616fa342c03f1f7d156e36680391af60ccc13d947c8aa33df481d8f0688f340ec76e421580021704813821506631f4480742158b7200020c3c25f0506254a02dd00f2a32118c02d4159a4aa3efa02dc7d1204d000602d8f070002054680b878120061ddc2a8405b8002405c0a8805b1cba13f434e405b82a212cc02d8fb1007e3efc000901704f23d64021806128c235dc0ac88371dba407490d86db0ab6242410b82bf204e1d6c23c415980021df480b415180b63ec4000901702a23974030877d203a156476e8d770f021ddc2639003204615b47fa4151809e05640a88edc82b309e436180b7058a30d43be852b278640720a8c5590efa407202dc001202e3d643718151007a00dc76e8e5d00b63efc68b888b119205647fa926b200613f4495405b8dc6016c6b6828b00f22e549f8901d0e021a120a8c6e300b635b40a88e5d030e0a2c03c8d1327e23fd438090232e0612cc6938edd172a08463b9901c830f054472e86e30002405c7df8d17110a222c42088c902b23fd4935900309fa2f6490e892b203a14ac76e80b72089056600090170dc635b427586ff08f10546371805b0002405c7ac8d6d050a05440cf819303423f4c7be900f02b23efc68b888b10765c9cb739003096653a20acc3770512517c041825526723fd417186e50007131c0014151850a35b477b8fbf02a205647fa947509ce0a24a8c900e82b305442598285293a20d4938806127190546142949d106a49c477b8fbf1ada48740a88ff50efa49ac80e854f2005054627a8d0880033d646b680011e0e05447fa86451cba00dc0ac8fbf007e09ac7d8805b09d202147be8193021a36046808fd3106e0a5c42893872ba905666b686451cba00dc03080870a2a13a402a8fb11dba09dc16280b7030e03e4171834505223f4c0ac8d3f10f252720c3c0b7006e21244258841243620e4068821102423b5a0a8c0011e0e3d640a8900328a213ec76e803d110e3efc10a8d0b243a39747d881870662403a10ac8871f7e514476e80b709f61b54295854f203a4114422887f0ee6408cb89825f051a08547d84887a8a23b7427d86d50de600fc7d88957243a407429582c9110e097cb8986858ee6408a0a8c0011e0e01b436a8f5912521bd469781510d0a3efc01f97671f611a1636a888882a33d640008f0700da34bc49486f51cba00dc2608c571f7e1a146b98fd305020564b8a8151156620dc34c81bf2436348a6b9c2912865348e6b68d228d0b39747ac8d6d201e06843428ab31f62070402d8d749a5f124c6b684b30a0613fc72e900f006e315c0d08fbf012220dc41a921b24e2126c24c86991ee2348e0419239289e3f4c7d88275283524a600085851ed52226149942a82a3130494540019eb2000403e8075010201fc7be8e5d1fea3efc01f8fb1006e04340c9805f002a09ac0a8900f1252))) (q (ReplayFast.packedGroup 6 0x3d64022811d118a1e043bb9003204636c4380929f20563b7499c82591e0e1a3403680b7093a173c3159571037a06cc23e8bab282623044128c42823b08547f280b501523efc03c807126e23d640228057049a405a038c0b501523efc02b901705163ec41478fd30fa6409c03885bb1eb102d602b901701523efc80780b5051e546205ad00f016a03e402b901700fe3164a03951881f3015c80b80f9021f09e47d840f981523efc03c8057202e08540268283030e3f4c23192b10b9102d602b9017042a3f94024804d1dba0b447d840a980ae405c136807f1fea02a49e28f068153015c0a8409180ae4c8a03fc0570d92405a038c057202e08547f292a504f9015e0388fbf0eb601fc05480571cba08547f286d7009a50347fa8091201e142c07c8f59016a06f423180af0e3e409c03a86f5275e3c1c8259022816b015c72e8091201e4c047be850b00fe02a403880b51f7d03e602b8e5d0122403c9808f7d0a1601fc05480711f7e511405acfd3071e0d7c1348c4a812302d47ac9445012102d602b8e5d015202d480185090e4102d602b8e5d015250347fa807f00e23efc10a8fe524aa23148f193130a5e14c480e96e31db902467e980a9069e1a7203fc0a9042a3f942598091201e12dc7fa86f900fe522c7d840a980ae397403888391f7d02460388fbf01223f4c03f8fb1096609a403880571cba013499986d72e260bac7df8fd326023df41af838f05fa30e2048c0711f7e1d6c02b8e5d053608547f286d7285a3fd425a942f2005015e0388fbf042a3f9402b8fd3012212ec2688ff5201e00fc7d886d71be502460388fbf04d6015c7e982151fca01c47df809101f23d640878fb1052e02a403289eb0d8e02d2087c0650d9e09944f540f980ae3f4c0388fbf288a1d6a05accb7203902a60388fbf04d6408c04880571fa601c47df806500fe3ec4a228f59252e4e2a048c0711f7e1d6c0488f7d00ae3f4c0388fbf00ca08547f2803b288a0a5c7ac819304d6025441b883523c6220c9d7906f204e408ca0a8cb71dba5b9480e409180ae3f4c0388fbf012201fc7d886d7052e41bc93d90228123403c97b8ff500e24c2c7df405780e23efc03282151fca00ec13780a900ae222c41d88c91afa025480781991efa4bdc04840a9842a3f9401d80711f7e12ec26884cd1fea403c80192f70ade3df46c08f0680af01c47df82151fca00ec08e8f0700ae36047be405780e23efc032826f042a3f9401d811d01523fd40498835108e3c1c03f8fb125ee021480780571eb227ac34c892280af081c0388fbf00ae043c01880b505ca03e208ec0a91fea01c47df857920de408a054c0711f7e09bc03282151fca00ec944807102b1024692a8ff480ff1a14038c2151fca1bec038825f05260a341488e5d1f623f4c01d807f096612ec26884cd1fea403c80192f70ade3df47838199293a20dc90d943b2a7901fe03f8f59042a3f94038828d1f621b3c1498e5d00760a447e9825f041202447fa80671b163b7408e883723c6486c699971b04ae14ac80e82bf0151047610a8fe500765184b84855081534daca509022812308547f28071051a3ec4281807f1eb208547f280710526397401d82911fa60a347d8825f04125184b848f071efa15bc81d9003195a3b7203fc2151fca01c41498e5d00760a447e9828d1f62097c0cf807f10fe20eca4e8f0701223fd42b79003099a2442048c4bb2e2901fe13d890c80e302a40388e5d042a3f9403f8f59008a08447838061023a230441e949d012209dc25d84d11f623fd46c4900e823b047405480711cba01fc37d8219203a1c742ad85051fa609d60e49266843301c472e82111e0e018408e80a900fe3d6437d82151fca35b43639477201e141497e9027265a4ebc6c3853509763ec476e8ff500a6021c9f94211823a02a40388e5d042a3f9403f8f59008a15bc7fa84bb00ce024441b91e3275e409c3698da4823b400c038811d1fa6397403f8f59042a3f9426689111f621b5c6d2411d80e2397491c8f7d00c608547f284cd015201fc7ac8045012220dc8f193af204e047476e9415273e3ec208ec21527923f92054c0711cba01fc7ac819f03263f4c91c8f7c80e308547f2807f1eb2011437d8d6d280a3ec40388edd01523c1c1088f071dba400c10a8fe50a6202dc36782c5023a30d4421827511763f4c69d92f10992403a108c5090e3a407416582151fca14d4022811d108a21fc97e8219204d02a637d929f20461de480185090e3a0842038c2151fca35b4a028fb10d9e01e452386fb282e111c1ae807f1eb2012423c834d253e0bb44df93c1275202a47fa84b30a16059c8078f7d00e211ea23cc5091b610d367838049200611e41a68ff509ee1c821a6cf7d00d208547f28d6d280a3ec436786fb282e0d7403c807f1eb2124c25a847b201e142c4de834d015d11ee7b891a8869b35b4a028fb100fe3d6437d8fd303860d3428592fd204d11e602482151fca35b4a028fb10df6505c03c807f1eb248e47e9949f1fea12d413a9400869b08547f284b504ea0d3203fc07f0b9e11e472e89c727ba403c67b8f7088f311e480182151fca00ec26685cd1efa018c3228fb1288a0d3c7e9902703321b2c048883723c611ec2978531203a33fc76e464584ee11e480185cd1efa018c10a8fe5099a00ec37d8093106e478c4fe906b2039) (q (ReplayFast.packedGroup 6 0x27446cb873d0b1222a2501c0b514061cf44ba4a0392de25d44fec46708d61624b6e49f1a2f25db24f5c8e5116126de2078657136d271e331842b10d2142c8b249bf88ce11a4250852729da4364243826a937b0f8483a49b78e7a22a46cb49a7863e0f0c6b446e789021b9c3c98d9f2db61cd4b96924e92a71c7c47085dc9277548c3a18929926a236429f4917885e082a488ccf9145d24360e7846d08d618fc43a81f091ff164c99348bb829245ea45cc0d701ba01ec0184889881e56a2443c73523a921e620787e3039e11b423588d5115624b4ad487d527a52166a21884d90064bba425c4a11fd5212632d865713a1211e39e96dc908b204c34948438c46495a41cc44b04151fae236846902aa17723e9c41d254113ae38184ea8d9f0d8c6f743038d9e1344a42427d90060c0a0fac27d03e91e1e6f88149084e551c16683508ef304ac3d490d4895f19a412c85ca8573147c217923725060744333864d2a020bac15c859f042a0a0cad09463095e00c23adc31f2eb51c7e235846d10411c762048121295a0762383c41b16c11b9e33292d7230e046c49b9437276d1b26217866f2595098e1d183a9073a2e1a0acc081239905460a881588133098c04c46c786f6479423983d68d830d2c0fc46bd884223fa353c42f19e1151622284230cd6151234ec59125c91a6e2ea85d11f191a66018814d01aa079a342c3f9236d1916b3089348b9b16449c845ad9f1a3e442e88f8e8ab71ca4ad94553809201d495b82311f3908f6172806b0479154636c872b0429006e00d90ae8a8b006c76c454180363da2298c01b1f5514be00d8fae8a1b006c6eb450b803640ea281c01b22fd140600d8ee489ef006c8eb44ed80364b3a24ec01b28d9119600d8464891f006c9e5447d8036483a105c01b04150c9e00d832688f7006c527447980364a1a231c01b0a190e1600d86a68083006c0204009803600221c1c01b1b8d059600d816486fb006c2d64379803634da1b9c01b25010db600d8d2486d7006c690434f8036587a1a6c01b19dd0d2e00d8cec82d7006c0b5433180363352194c01b19490bce00d8c6e85db006c5b942eb80362daa168c01b15310b1600d8a92853f006c546428d80362a0a145c01b15010a0e00d8a7484ff006c538427d803629b213dc01b14c509d600d938484df006c68f426b803628e2132c01b1459096e00d8a2684b3006c512424d8036286a118c01b147d08b600d89168457006c50142198036150210ac01b0d7900c600d803080df01bc9944211870a1ff2104c0430651081e81b8207214e099475e420784fe099c73b418787fa202a0acc3791d9d05465208379134d04761d983bc821f109482e40f98cba54d205ac5930eb102a631492568123166c30c85fc80ff087c6c840798b7e123c42640718cd6200202bc2a3009a0a7a029c38306fa1012005c00b00ae400403885c10b76014a038c2971f8e0a347db82991ca6097c6ad8f4f00e200dc0cf84e90102021477e8f731b1e5272038cf4f1fb20114005825f05320a3414b80571ca63edc7e3900100a613cc97b8f731b023bf40408579239a3ffc2e788588017503472986d7285a3fe400594451e9e06840388087010a3edc0e0826b154d01c600594450dae50b46ad84e900a61722005c6d7281a394ca168ff91ab63f1c14081a500e213a47ec805309a200ec800937900160194b928fb713e23d3a038c085038e2a9a02bc299051a0a5c7298fb71f8e015c97b8f7300e23f6401d8d811dfa020491887c9007d01c697b8f731ab616e42748f4f010200dc6c08efc80af0a64729828d1f6e019414b8fc704be356c7fc81a529123f642748081010a3bf47b981c705ca0d7c5558ce3155d014e36b82071fb23fe40298299051a0a5c7298fb71f8e134401d8d7d106e20d48f1888320de4abc7ff803f0f0a3b94b758ffc80a7356ca06834f00ae3edc0439363148e4fcc223805300e247841b6834b045a07041ee919f23a901c67fc8e531e9e068413a8fc680af3fe47ec940d1ca613441a78f4f00ca09ac9c589eb106a1a6444187e520de3bf42bc8ffe807f015c80b82151fca00fc2659003097214047fa403f80ae405c03f900f00e21e0480184ed1fea1b9c10a8fe5007e397401d8079251501fe02b90170eee408c02b8215007e01c430185170ada144a02dc03b273900fe0388057202e01fc7df803f1f620244801850700b501fe0388057202e35b43bb877d0f02408c80e900320561ca4283900f0fa2409c36c893b0fe61e1c3a985530a8901e603f80791cb901fe02b8285202d01e602b9017021e01fc80e80b51f7e01e4054902304be015c80b8d6d172a1b7402694a31dba08c49f8869b059e0a0c3838fd31fea0d041b98d271c1a0bcc78340b580ae09b480b40a984be015c80b8d6d050a09b413c82831cba3efc7d88fd3009a1a6c12d407f84be015c80b82151fca0a141368279050639747df8fb11fa601fc76e8f830ee63c1c94f902280ff118c8138d6d0456096c8118057202e01c403f90030a0e0cc203fc0570eea405a038c0711cba08547f28057202e5c3c4628837042a3f940388e5d0076015c80b82850eee51848118f070af23fd41b580670dce1e04807849d28ca400c2e781910c561a348154071842a3f9402b90170d82119c0548fbf00f201fc7fa86e701f202d40388a1126e2) (ReplayFast.packedGroup 6 0x1fae4a2866f0a82288c4a287eb0cde0744236846b11ba27cc0e7867320aa0facabe814f22d22684b558a610f7e4f442cd864d12b715cc30048d38c36171a3f5ca2313d2234c1f1867312921fac186895a8fd747643f548d3872a0e8c1dc83bb13da26444cf87bf089628dc4ec9435131e234cb4a49edaad225124f4ca2307d227a41f18673128a27b42048a3b14725bbc22a89ef2bca234a51cc1d11162236c341858b147128ee46e8944937f26fc9124a0b89ea25d24f6c8dd13d927a61ca83a307720ebc1dd8a51141626743df81752ade0c344f44a2387d225ea4aac66f0a8124ee4bd89ff144627fc4a4865308ce11ac98b92991476031c05d826b01ba036c4ba893b12a928ee970845128e24a642cd80c304b128e627a89f8937f186c4df4a3788a21efc9ff4a2d902e2022514c46d08d6073c339905489bf162c26f41338b4605e409993d8944f1a0c46788fa944719cc51149e5881e5bba2fbca130bde17dc88b43e987d2251234bc64f0a810fa61f4869722d2261c4f2813d13fe19c44ba858b08ce11ac33e890711f2255446b842b2ac214e2494c46708d624a4b1149e58036194c32b8a90936f119c23589e5127627e234bc3e90d2e27fc33889b7130e288e0e7846b08da194c3f19054941f0cc40fc49b7936e25224eac44305191136236846913a907d622681f48d2f45a41f4c697127d0f8e236846b0cfe0fa447b83e507c6235234bc69702aa25ac4a449938ca6264c47849d193a2488a4edc46708da11ac6e48dc520a90fa6236846b0c620fa41f5905490c31d0c29f469793fe251434b886108d211b433885dd11c623ec33f8653139223744a449c99402273453f486193fe11a423686710bba238c47d867f0ca619444a2869711ce21844e4898693a3167c13f49c98776069c08d89c911ba27e24e4d1990fd70c4c4aa469788d211b433885dd11ce218443a81cf0fd607c41f5855f0c9e19443298697139227442a289da8d2f07c4218896927c6046c0d383950d2d27fe00d898093fb096497049eb8236051c09a81a7029e0a7a4ebc44908f52736210844308f526d600d858b13fd25ae0a7931692a708dc1b4494d803627fc46ed317239e559428592988037006c46e8968924b203c8f748dd9026197434a8693248a58bc2b4846708d23f5c6ab928c90af204ca624849a906196c787455f88da11a44a9428788ce11a44e6401b80360a1c4ba401b8036180caaa40b5915a5bba00dc01b2aaa2124507870f016a114446688568037555400d855f11ba24941dd83af1a3618944ce48dd93ae237224ed4550e31006e0e9865f2aaa147c00d849d128a16ac06e9046919b4a642bc967e90af119c2348feb1fae3fb4a2a8900803711440e9865f0a3e468c32685912aaa197c00d85a70e6a5cb4908455f8fce23340a78a0f0e1e25344eb89b52aaa263c30c89fb10ae157a4a6d16b1445157e1dd865f0626157c4a689e4919b197c98b896b119a275caaa88dd136a263c1dd831313ca157c219894d91a60c544f548dd8c3227f446e48cda62e5554424c6250c322124407894d06262332512c80f24a124968b58a0f124a1e641898d1b143d25ae8b580b5061a0c4c4b58a18924b1c3c23384690fc2247c492917911a249d43bf84dc944727945008d1b13da10441d794c09437152cab84a0f816a25ba325d17910ca520c32591869407147c912859b03ae07545018173095a53b2501c2650062122c2e249fd886e073c236846b0fc6196c2af8e8511aa0eec33a86191351265eb77831308aa0e541dd83af061a26c44cf8995133a265c216846293d7147c05a876f26f6337c2e68dd30e06020425895e5268213b450783f7238d27a651e8a4929a628ea4eac15f1b4e48fc2ee49b7ac4a262e228828c91d71244448448f885621a406a916501b6123a46ec9d50fd6262a469c435086e27a2466ca2f132a1fac4f2485788da11a43d9974913d61782424c9b1153a1fac500447d8dbe1fe20b1c85702c50a1e50184df130e0a1c23e44df88ce11ac4db447d88fa14ac42488cd11a6237426f85852acd237630180b50fd6186454248d388fa14ac42488cd128a180c2c484df0fd6203c32c84372b0218649288a568fd719d43f5923f2d91233605a847d128a27f4206852b10922a2c2c484df0c324a5454e44df88fa14ac42484df0cea24fc30f897a89bf2514295884909be211c31289b089bf203c4a2847d0cb214ac4248603039e02d4233846d08d211ac6b8882111d6233446c85370efa13744b7447d88fa234c50d929888fb237446984df13b611f451b91f1060a293223ec663085621a406a916501b6114423e48dd816a119c235873d0cae103c6cb893511b2237429b48d3816a119c23589f70b12234c4db8a0091a7137c4da842f1152234a50dc80f2492559a508c7b32181137e26f8a03816a23762c4896e89bf137c228844f11a70c344f444df908e280c3018659016a119c234846b130e203c1058a11101610b42148a1b11a6237429c80cf1452137c68684dc94371034459886b19f2288caff8a1e908f119c23588469423280c1268a1106262792508c44b101e202c40486fd08d2559c0fc92151fed280e05a8a0313fb1cf44fe896e90932124501cd19130d27366aa8d59266a358a1fec3fd07ee082a454c44f04152126424840f016a119c2358a03139a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x734236846b0fc609bc82a867109d6340c4bd44eb93fe030c32a846d08d61f8c0e6826f20aa19c40b1800108d227ec14389f70c42212a143c9ff08ce11a4387858d144e1372137c44502c600044ff860304de340c2cd861113ee4bbc3da82871016119c23484a109ee121487142878c0609bc00089ff02c6340c2cd861113ee4bbc061880312520a1a137c26f12f5058e0b1846593fe184c49f444d8c36163c373416388e6261c0b18274850f27e44da884684eb00044a4416393fe030c32a846d08d61f8c0e6905502c619c40e98a0b12f5058e4ff80c30b16211a000c001018627fc32a816314521f8c4c841638c0600044ff867302c61f8c1f583e504de2a742cd8611151609d477181f084eb00044ff867301861954437917510ca23dc0ef81dd0d02031c08d85852b9609d2137c60713fd058e4ff86070002030c0e6846b08da27fc32a8673114e24dc13781630f26461c54e859b0e3e23e430186111516566c13a426f818607344ff86730caa11ac236863f10d6000408d88492b2629740a186131361058e06189ff0caa19cc235846d039a18fc43a8603000217240b183df081a104c20d890d14fe29740a7974d14d6492c6d389b1153a0f342cd9233038a49942fd807b04de1b8c27541638c06172406181cd08d611b44ff86550ce6229c49b800102c61cd46a38287152e12049b98a8b0b36181454e4287818607344ff86550ce61c7c5104163818627fc32a867308d611b40e6863f10d6077c06386032d761c7c47c86810b0a229c49b80012456058c6a3827599f62a5a0b1c0c313fe1954339846b08da073431f886b03be1c7c47c8681114e24dc0008533152e058c539828708762994ba68274850f000454b80c313fe1954339846b08da073431f886b03ba229c49b8603121a053c0cb89a503860f3413ad1ab14a9058e06189ff0caa19cc43c4001818627fc32a81631452357c2268163018627fc32a8a2907ca19cc33f88f910ca077408d846708d20a1c6aa8d590b6e17ac6b587c50001058e226859b0cce180c0b1872f2b3214c43fe879f08ca20141b7827488cb119428085f88e5f166c33387f90ffe1e94298c3f107ee14c4397880a82c7258c21b844d12be180c4ff8673018619540e6846d08d6184c0b1886f22ea208445584550fae0a1a0b1c9ff0ce6030c32a81630d02161422684370b36199c8b081f3029e03bc91988030f6a1efc4b489a12bb925a62cd8667018627fc32a896912822686456886503ba046c2e387a5058925a63338a51266e267a0b1c437089a173c06189ff0caa0044006800711ee23e4481917510ca22cc8b081dd2bba5bbc0b1812692c7199c2a0896892bf27fc061840d0826184c408866713424cdc529444d818627fc32a844d12be28a400d846708d2357c6aa96c51ab1257e4ff86130c0e26a2226c97b13fe19cc303844d12c611cc4ff86070186195451483eb07ca576c48188b32712257caee8968935b1d9429849a38bb62a72488c0c312222a3a424c0c3039a11b42358848933b108c40887fc932b10340af867519b9263e2d091f884eb202c0c383f104ea193439587fe930314943a3915e929b187449d49458912122c27b89d1053e49e46fd483386360e74419493b8cca280a494c4a10a3e163c2bd40c38036030c4c048d98236061246ac58f1c15218650281f68187030c4a247438b3603d428f959b0a16493a29fc0d701ba00c2203c80308c90fa636986d129f9051e25685fa8187051c1f480c3080e45a4254c6071539101e061860309523524243840702e605a4018859b0cd2074432680bf2ae112a606186111a924bb436f813d151606144f496be880f352409e92ed0dbe074498494ed09d60702061c6131a3619a40e8860313622674ab291cf0c22181c4d189a90b361504061864d1342263c05f89ed081219cc21b825919ba12a40a794ec828f0fa4233846b0ca6051c3348d1b0c26267420386110c0e23c49709165134626a449a80c708564b4c46c899510c22692203cd1b0ca61f8c301846d08d62674308860711e2268c4d4892d0186263c0e79652828f0fa43a18793028e194c233846b03ca55c420380c70fda24d446c873d0a7d1d0e0a386530c0e4804aa8957125da031c53c8a2f0e8624a20a3d55112d20794203813d0ca61f8c301846d08d6051c0e78673086e243446a814f115659cc0e14147aae2031c0f283f12402194c0a39583143626da0a3c1e507e255c40a3962501ae181c50789fa828f181c54740c38b3604d40a3893b018609aca3c80309277166c33481d103ee3e8c9c0826a91a719a42cd88d28fd7536433f43e9928a0fa400d893b0fd62a8454d894d003619bc2a08a7b086e27bc4f98a5908121154457885d135a10dc22a88af1056006c2cd8a230f261f743f087af0e1e2a2451cc61b25dd288e0c2866f2a3a53f24d6c1d10036046c09e89ad034e166c0a781530c9a29a44adc7bf12b64f424f9c1491f3e06124f7c01b072a0e8c1d783bb14d22964a6989ac8fd71fac328897514463b344a249ed875e0eec4ce49e98a9604f40c249c989ea2a5a3f5ca2307d2251449d87eb139127661ca83a3075e0eec5358a5d29a626c24e4c9c9003627645008a29102e35c24ecc9c90bef006c2349317102e17da4e4c453132228a44e4499188ce11a46af8d551ab2139c143870f1515) (ReplayFast.packedGroup 6 0x40a20b1c48302c611b20fec6030dcd058eb048acf1616058c0b08b4c82c72c2c00d8ae501862d54335837c81870f94567401b81862d4c106801b02c6117c4088b3f05c62c6c0fe8b4d0ca2162ca2b40c382c6006c106821901862cfa171c01b02c619bc2a0846c82c7006c10682e3167e117c4078b5309460c3458d833501de058c4184335a05a0832171c20d088a53d400dc20d003619cc5a982e307c62b3a171c01b0ce62d4c5aa820d05c62cfc19a830d115a2c6c18a876f15f21e444a08b3485c7006c3398b5316aa083420f84451026489c8f787af16360b8c55b8029168e18543878335123e1f7c1ca845c866b106c272401b96aa083400d8b53066a0f8e0618a87167d0cd61068acf07c62cfc21b830d16360cd49e781f2866b106c437917510ca45e4455948312e6461c6a38455066a031c39a940f16510f8e106881307c653bc58d43e3959e106c1f1886f09cb21948bc8d971da22d321f1c2e3156e204c1f142e39026083420f94c705c50f8e106841f249656f459a8b2905161eac18f83bf04eb089c1a9401b96aa083400d8acf04ea2cfc20796fd22d62d3213ac1d104ea2c6c329820d2aa22adc7c086b12d5623e459a917905ea23c4594401b96aa09d458d8677199a106c13a8b1b0ca6083420f891511f25bf4340867f00362d3213ac46d04ea2b3c21e86532aa22adc7c086b12afa23dc0a79175041a10ac0e8865324961ac459a88f922f223c4594905d13a60c7c1df82b504f60524370428781e20a1a13ac41b087a194c10682bf12f25bf45a682750a3e1cd4272917503e607c407980f1050e23e41f18680850f21948bc828688db0c3459f445f890611b410642e3888a202457c82e308be4e4c7e08237166a0f1c1df8ab72b7a2ca2272c65310c623dc4b98681018e16149154275800210f49a18d47125a24dc8ba882f03e607c4a41806901e209d2236c30d2c122cfa106c20d08d9120e8f78b1a88cf22ac47b892d08aa1aa43ea965c841b119c4aa846716162d5439f848316a619cc10644838cc6476c40995352b3e407a106c4df16362c2c5aa873f0832119c21081d103d6194cb7e972316c22d3449b85850b1a236c5a3867f26f61dbc28f84830afe4a747c0922f05060f1c10644df860e2c2a254d2d91699119e233846d967e11ae1898b0a88cf119c5678b0b04322d4c33981610a8a2d32233cb0b08ce11a61898b3e88cf2b3c5858b5508ce2c2c5aa91c1169a19cc5a9865f248a16443b2873f2686031c66b856088cf2b3c232c30716360f945a983eb902647ba1f2c8f3126e236c8e08b4d0cb65bcc1f1c67f003716142c6801a850f000420d865b2906077c6cb8275821a00f4a1241fd856214820b7d24f168d058e2c2858b0b1a2d345a387511b510586b3c8cfa8037180c00d40c38856030c5aa88a90019030e0618b292ad62adc20783bb2b5222b46ce91791b2e2d32061c40f075e56a445691790f3223c493186570e6a2d34070856080371b9c5a34011a3e200361868b1a800300344ff80010c0e25ea006c27508a2560c2328000800f28ac912400193fe001c3388163001a29e400085f704e900364ff80070ce225ec06189ff003600040b1827508a228b400687bf02c21a0c48188b31282137c008416193fe058426f800c82c3006c000816304ea114451687bf018627fc3d7800d081a00441d184331afe1dec07d400d818610344ff80070ce2006c000816304ea114451681d3153a1efc53596ef1162236c34189c90b1627fa003c01b0002058c13a8451145a1ebc06189ff0caa0734236846908d6415433f87e307d60f9447b8a7f0c62237c4ec89a2800300344ba8007000209d408491af061a0c4c50c400d801a030c4ff865508ce11ac295858b0d0623e443288d719f214dc39a80070002030c4ff86550cce04ac400842d1222287c33883af07c5004613a81d309ea2992006c287095225ba003c16313fe001c33884ea800f030c4ff8655039a11b42359055000e030c4ff865508da11ac0e690550cfe23dc46f816308d20a1c537800d13b638142738de4801b058c1438a6f08ce11a40068dd11b5a13fc27c8dd51b9a1f143ba8de11006376a006c163050e29bc233800d1b66139499a8de91bf21dd43e28dfd1006380a006c16313fe119c236846909ce13cc6db87c50bb6370c2f58a78800f00040b1846708d237fc6ee8dbf09ce0a1c5374001818627fc32a846d03fa19fc47c846b039a41541f2886503ba240c45988f711be0fac3f380010022003400384690a020f8c4a095dd0776049c427885502c217740b789968a0309d406189ff0caa11b40fe867f11ee237c0b184690f4a1e7c14384f714de37ec25487af0bb629e20fec16313fe19c40fe84eb94f20a1c53784a984ea074c33389be83fb27fc33884a902df09d422881d312f605bcaf881fc895327fc33880c30caa13ac25489a914ce1e943cf87a905160ca452b87f30ed2560421a8a4889d7030c206879304ea5bbc1d188af10561f743d78dfb0ed61d9411544a9895209d40e989ff0186267c27584f50d6a162c53244eb8f522942254d58504e909be4a3890282c709bc000816308e628020b1c26f02c627fc68184eb08e612a2275c4eb02c64c5c6958811036a4042275c163262e053c681826f018627fc32a81cd153a2644338855e84df058c06189ff0caa)) (q (ReplayFast.packedGroup 6 0x397c0d68f5a92f30e0430e893b0bf9241602793c2870f12847fb84b306ba4bbca53837b070e3f547e08269263517f633b8978892f166c33b88170cce125c2fe861d261217e449d81730956241497796d90b2e356c91249058cce1494293822b04ca171a2fec677102e125c4c085fd07ae098c3018d5109ea24124c0c42d0cce4f443b2876b0ebb08ac4008f5d0fad125e21686670b361ed43dd88030fae260424b45fd8cce166c2fe85f90eba12ac3d2879f045613dc4c04499885a199c2cd81d32532193429285771bf61ed43dd87d7092f08ac400406d8932495424b806d1f821bac78494912049261e33b8d6f09ea25e24a2c677128925ee207840d15a525e6b6c94aa92eb25d44bc84b92ead25e67f684d31ca125d67eb8fdd098e393a4b7c27f01b1148e02780590381036629180d90061060e21581830b3619a4675961b0c3a04f43e081e901aa05a4a534969856228d24b1c4372da91a66abe8437087a2c520c1c1d10b3619a43268ceb0856173c27a85271a364b1c8b2869900be12b40c1890504c60f5c30196ad1f8a53b42598499001201dc04188cb1df239347da888d04a1257eb218ab092930eecb1f494780fa480a4a2c5972db23fe2488c42b22c9060e0c1895a920b19dc13183d71f92186c2cb96d91f8d0e06926838104c72414131891082f7060c0bd8030870349341c0493f843645b2488c3bb075e2e12486d29f072524161318b89076a328a476c6131549234e3098ab4914f33640d3487b873e2aba3e0c7c11a9121e6ac692db11a51f06a8492ec87270c7c1c947498e9e1d2410a45238a4600c23dcc7c10f7231e243ad57725d65dd486b48558a0a0a82291ca070a45129e253821490930ac4424484b81b6087416d48498856500a423c6030c6120c620495fe904b240c45996d482d305cc0b447f981aa1fe2411c3252c2513c603d84f090430feca388a068d5f0e9ca73453daa0e558c3574469895a17fa0b4c16900610bb6063853c825b05a409681c282ff0ecc38894be828b0b5c16d86d1297104ce099814505da09fc0bf826b140e11a240ec47529e60d5a40cc21b234a0b6c3f9921e8fff1fcc2e444f389e6222a3fed7730a751fe606d80308aaf13dc2ab47d78e9a1d1c10a478d85665512008c0df00211dd621683c1063e350499e87a70f420ca23b4c0c700211c7e7c286b3069d18fe158863e8e0f472c1bfc37f0f1a55ea373c41303bd1b8e03b818e8d831cd49a246b5883e46ea354c81329950d96228828d027310ac09c423984720d9234fd2230b3e540422889448c7f1dbc62689b28c0b194c34091dd2a4517de31386e68bb71c441d987e08ac34c0c456448f8cc6123a000c00110f5157e00095de8a7300044124239800208e2009c001002514ce00088188a430004476450180021a7a27fc001120913ce000882289d7000440e44e7886e10d460544e58b4e488a0a8c1511481137e9228f0b0ae203e2122c2450b3e0a0a254cfe709071a347ed447b8cb6350a23cc42b08db114423d446b885611ea234c527291d119606384770a71117e0708dbc88bb120431596ba8893184c1da892087cb3e246f143e3882a5bf21bec3a11c2907be12381ee85df091c1e281ef85de03bc0f743358ca6536435842e388a2074c2118977102234140609347142505ae33194a922ca014422486c1017645f208cc145231a550c09d864101aa0cc40fc83f9023205aa0b7c0c70309006e216820a802319ac8d7851f0ea219342de9344801b006c572800d00222cfa061c42504360c7c4e1400d80362b94221800d25922d4c40889770a8a2d342c59396801b006c5728b55001a11e4567881301862c2c8e084a881872a1c006c01b15ca00344e68ace801b2d5400d8ae5001a47640848b0b23822d32006cb5516a62c6c0618ab709be006c572800d08860a3400c801723062cd45aa841b0c6e05bc5a6873d1b2e162c9a18933126e5b740638899105e236c23b94830d06046c3018611168e1724281879300ba07241078225072a57ec594416f80362b94221828d16aa074c06f86652446122c92c93450b0a163c39a8b471a8e1844b2340c396a6030c58591c111e61cfc5a689372686147c46d80c72d6216142c6816e8187064420d8b531f02030c5a995bd165206447c0801b15ca074c33282e31bf6374c1be83a9166a09ec3d5833486fb37ec3d78dd30a3e110c0e995370f2646cc19ac41f20ba0efc13d8227243d0b8e0e995010cca13dc3a784892a4215c478540c3969a365c2c59646801b006c572800d16a6030c33092c9167e203c814846a8187006c572800d16a6030c5678479167e4c5c94c89c708d507f68bc84108187030c59f801b00222b92061c0c3001a2a1c5a940c396aa1194585400d80362b9406181fd1616003459f41fd818611a20f0c81103c1058e1dd86308187006c57289cd0186058c4088b3f00362b940fe8b0b001b476400641fd8186058c40884688187058c33b8817159e2d5420d96fd169a128c06185850b1a2d1c17188f903fa19fa171c86522f225cc6a380c70e6a36ea061c0c31616006c57291d916362b3c5aa841b2dfa2d3428f84a303a61c1c340873511f221948bc948312e6461c8d5811b018e1e4c5948dbb2e9a3c5491595ab168e2cd492d8af90e42122c24494e90c221c3c11b909c8187030c5aa420d8cce) (q (ReplayFast.packedGroup 6 0x1420f8f3b08b5018e0058005083e26a427a400b800a107ca8d800a80b7487467982d88017002c002841f2ab9002e0a28005083e002c14a805b00ea283a02dc00b014a00141e881450cee016c03189fb0a0e271a031c09f28b2480c2d1806309fa141c50085c480c712844db857d05c226d202dd2690155002e00283d1028a002ca788f5729e2001420f85cf0cee5ab42cb96d9128a394c6ad8f7300c6166c02d93151fd2200c7ff86eb129e3eda02dc0810af2511c2f5944d0fea4d92005c05b1eae002a02dc00b0cee128402d828905224b0c04189a52b6a186c9a6405b800a0f441e5800b13de128433b859b0c3617e450088032b6a149402d82a1043e13b202dc4fb0d8e170a005c00507a2115c12f82bf0cee5ab42cb96d9128a394c1478e53138609fc8f6800b243a3edc7fd805b1fb10a3e77e80610b9e17bc2f6803f1fd21bbc7f48efd093e232c44687e51dbe3eda052c005028a097c22986770b66087419580a5051e012402785972db23edc7698fd91f4a3bf41728316865700141e8814525ea08742d98015065612844fd89c713e62152195c00507a2051497a821d0b660afc33b96ad0b2e5b644a2827f9ca63dcc7d289c323da12ac2f582a11f6e1c6401f86f10d7e1b3a0a2d585000a110c20f814508b505e610e925b12620a720a2c78f000a110c13f8005083e1e3c22181f902f251c40a283850b9e00cc10e89ed05ae015422181d31022496c50c840505421c5ca58832a828b0014408814486df166c51c4145800a110c0fc81791042087415a83cb04be0afc33b925b028a029414d804f0b2e5b6446684971f4a34e47ec4145843a00cc002844303a6107c2e782a128aa051402a8a190e2e13b41b78a38943319dc2cb96d9119a394c7db8fd91fd212ec8ce4211aa4a19bc10844898cca12242e246eb8dd6127c988906e84cf3ee41338fa6842308443eb4a0fa4a64b3416b4a0b8de6127a4d6c445135921ee15891c72c02092c43d828281b30ac4b0082b1238e092417595f901b10c9e9428253064d1ed632996aa8e931cd46f6444188820ac420f95e525824dec3b7863f020e1ed43dd89b3237a0a246c896910e6a1d240448405065600644fb92b682eb05d47ab4a05ac6e49ba501c667244928062508641109a51a24ffc6d12b9d27ee25089c293f31224abc49f7a58e1fe24f9d2c5240e1c049ca49ef8942186c4da40ab815601ec4e193150b2e200ca3149ed843a50c24ecc47523490b8630d861d0b362764292821d0092013c02582e105b5031615980c493b701dc03d94ec9263012449849d9a84602ac03d89c29263005410e893105b658ec2fe49c9981a557c60049c7894217fca5389c59006592a40ec21b1039270e2c093bf137f200c30049b78942465a41ec21f107926d62c0857d10064d32394c23b0e5220443a94979854625e414e49b185460a7436b92609353100c044873505b20a5c3c442e185c2172a4d2c2a12df2481a4d1c4d11a71264610f82a084ff07e40bc827e9303168c50383809277401c1368fb8918f163c3a48e0a918b0664718487babf208520c6c18d1c6239340d18e548f1f3c2c00247338d423082361c1d5242517f6a5d82da8b43086c90f91a488d3194c3288b9884ab47b4aa6950704aa558c9f5407da59a01f423443818f1e10121b7c5a10f1e4cf410a418389b6133c74340df8ed60dba002c0df07024944002818316864a6c564841b167a162c39e96f127362b7a168c99120310b160768a130f6a13da06fc2d1070219dc40b84990cee205c1c080df058912663339336800b12648f7800489330014168c3810cee4dec3da87bb102e1f5c095400585a235bc27a800485a3001433b881726b20e02002c0050c3a0014168861b0bf90b4633b8381102e0b163d4812b0e8e1d34276898f0fae1264162400585a224ec00244a782865672233c677070f4d6440b42d1800a0e0415f82d120224934b5687330966120412f821b1fce34e47d942d1800a037e1c08677102e46bc3d389810f421d4406f851f05a20bcc6e9837909564c54a78858280db10cc21a8b12800b1b0c0c88381065a173c25385fd096612847fb859b02864944b0a94ed070e59947ad814f00da231418488510ce610dc8b0800522ea10344558467118d129e1c08677094d20f615a82148e670f6c7ea964910f61cca361c59b0702173c33b84a70bfa12cc25092ef070e529c7fb806d258623144658fc1243620f436183db13463f52361c32d057e097c10d8fb323fe084c4e28fe70d86397c6859018894f166c40b87a90256199c3a3874d0b86171c27694b50bf2263c25349a384d21cca4c0c80313450b162cd898109ee12ac2fc86010c3653c42cb82c48beb19dc666448d8b1e401206fd29901fe123406f826b262d123694c931701fe147c0e9826b091a19ac8d7864d05a217d2246c451102e28b407687bb0f6a13dc2b8874909190de633583789347374c27649a185d614ba4cfc7bf071d265e329865517ad264625c8ff692f31b5c38c490f8c222cea463c94116711c961eb82631fa9125e7f48ffb0972131c7ec804f1ca50e060c185cf0b36125c1c0861d12f212cc25092ef294e05d47fb806d118a231c8f1890f13221c923b1c4870a251c967fb91ef0f6a4b0c7e086f309da13dc392902505ce1d8a4c8c4b30d7e12147f3932f269e) (ReplayFast.packedGroup 6 0x3458a80bf06862b7a0bec17d034e1fe446c49f3981e02fc64049ef8ca219c4304867f11f245e44f780bf07c632524f7d5ef1839277632889cd000a003430486710cfe23e48bc94f7028b029405f814493af1944002800d0ce2182433f88f910ca270c4e3cac91a862c8a4e1c4730ca219c4304867f11f245e443289c3158a372c59649c38b4a264c56949bf9eba0bca1f2c6fd07c9119615b893083d319a40f484650b9526de3048630936b226c83a49ad99f2219447c8906935310d40b1498d87fe0fd41aa4853878249b23c7c59920a9141e5828cf915910d0e21589d68657540c0ed42ed8ca219fc47c886510a621341768ac11b9e2c3a18bc2dd05b60ffc159821d06960e320edc6092bc506e660d898d1965039e10d85a103b60d5a05fc43d292500160738ab500161e3c4d681d1000a0c5c1dd8613135219bc2179565239e40fc15b80bf089e06e432683431f92179c9bd4317801626b40e8831706550df621b837c8657141c19549ad81ce2b34073878f000a06748f88ae28f1f141c0738b3c833b103432a8673086e067433f86310f1e55f24d4c0050cee141c66648d38caa5aaa283c0e7156a00148f880e715c6039c002850711a65aacaf28b32934b1ac44cad1dd2e45261e56689819a862c9a4b8cba31a863042463c8c71775256e33395990e5d253e1d09594928b1cf48a240e7800a47c407342ed9582350c58040e785da039c55246a7881e5bf2147d72920d5039e176858b0016001433986510cee1a044a7828f128a56448e786a701ce02fc3b795b4929f0bb400295b70b1619cc4a7800b1551253e3028aba851f1944339868111f245e4147831308822dfa4a2c8f910ca2aa467c8aa285db0bb40058ad7128a0c4c56f49458016162cb5888f910ca45e4b3e89552c990bb62c586730ca21a0447b91752496002c00282ed2bca0bba27ec7f320010bbe3398b2f086e13f2176c6730ca21a0447b91752496001417681610c0a0bbc4aa96af158d0bbe2278b39062249341778afc85db002c58196af0d4652f46b282ec92775b1c5a14931888e4a8227ecb0309fa2cba3a4d1c115d1068e1898bf4833b10340d187492b52218c0ce92188347458c2068749034656a2483c65112e10ef623783b1077923b63398cf49197184c2c597348fa70efc8b746eba97e23c22c3c587160d193e0a98b388a0f193c2a09680800b1f4c55a87d3000a141c3754859ac8e5c8a283c50712aa2d42283c5072e4624dc46d86b1139a2b8a375c6130fa6001456688590a0e23cc49b882f11b6166ca4186b12d62046c57185852db25614375861b25de2ccc3c987af075254da463cd4318d921662398b508dd7186c2cd96bb0b92216424286ea90fb304467a8ba290ab320c6a18bc48fa7162c463887d0fa6001442a8b1e918f21f40058afe90fb1f4c00586a3297a359418382ec90ab4704a918605126e19cc46d868311da2734b588aa285db002c3288aa9161e5ac447c88d722f2372caaf8ac11602166c3348df105da1932426c68311f2219442648539606241c59c484d99f2241c56940259706009464247f58fea0ba41738f1c8f9b3f1c3e68ffa895b2f0467c8c6489571dac9544381843e149c33381d12a9212ac256822b0701208638782e90f051fee6cc8ac28feb426c1728f368fa711cc002478f832a27723c4c51f118d1d0e30d87428f0f10ec4ca471d875a1c722a9c55325fd1de621487788e9319549fa4701885627da375c9ad24851b3e323895a8d3f074c34f46cb87fe1e1a363c43f0fa51aee33180a88d6f002c00645f98562285a2f5c6cb265916ce20686ba8a7b10dc66e452987521ada021c04310f9118e21284628a4b10d421b8c0888b7194c22d450780162c2227ec40b02c5125e207840d17bd116e20781638c26058a22bc655081a18c2136c3a104d9110639e9622870b19543288bc487030964511437786263192195d27f2499004e4298012862f19bc21791cf207e02fc91242e1860e2de215dc30717ed0a5639e8d7e851f2e3c5c9860516f1001600288928513184c1dd8d0684ff0c4c5d8426d881a571a135c4290f4e1fea130c25b0ff507e613581f884ab14a415d421f83a258820dcc3810c9906be04487492da5002e00284410015051658f955f1621029656d955f15d1027e37c85f8803b281400e4063809a018a04ecd152275018e0258475292d002e0029609000a027c681800b083e1114408859b2aa257644a68063028a116c30e859b000a107c1e680a51eae4bbc04e81af26a64d54ae440a58cee1c84b6c8597014902764b6801d013a028c0d889812c69051656a8abf15ee526c57e409f813e582400240ab84aa0d149c983770c01027e005809f068a001429e93d10f7e1c049549314814b3fec1368fb6813f002c052809f0c361c84058801c813f02940028445083e116c2cd800b013e5ab47ab92ef06f6200c3dd83d91252346c055801d24de276cb1b40aba0d6599c9a940a5801619dc5768aa70c26029430d872115ea1e242c6870f09ea165c7fd40a58b363ee46ae82e709ea402c4268944813f3ee449d826128aa521c7d3406384aa0d149e88701255226fa005c00b000a531c04f8005083e002caf080a51eae018a052c1b929e1027e0058063094212cc12f859b0c363d5c2fc92c31e123fdc9e28fc080c7261c005c0630016)))) (q (q (ReplayFast.packedGroup 6 0xc341a186a7191d068e01280030ca200140dc8289001a19c4304867f11ee240c8ba889b11665b240f481a308960c340ed876f0d910a2621781d10ca2003433886090cfe23dc8ba96c9061a2b6400ec2b1089e00744b441b9804a000c14486510c1219c433f88f722ea5b2447c917908a619dc40b91ef061a06e2144c00308a6001433b881723de139c2c58289081e0c3465041db86262fc20dccd1b139100960dc80251bce000a0dcc003081a076c0128651000a003433892b311f2240c43288b319f2350c50e93e7023606e41a091f106550d0600692b311f2219467c819d15ad0cae2568c6308520c543d48c2b0782545a0dcc40d0371076e01281da837319444d4402580060014012800d037247641868ac323b2194430486710cfe240c459831511f22194216840d143a5a9c9f3811b018e0cac0be8c390f524f6a195cd4323b22c420dcc00d0ca21824338867f11ee45d4b648abd0ca2003418686090ce219fc48188b3062a23dc8ba96c911f221942068d43143a4f9c08d8adb24a206e4177c76f15aa1e4456e417d885a05f20f4c433137a5bba0dcc42d17ca300c1e0881c82fb1ea418f81f706b10096001800502fa003430480250ca219c4304867f120622cc47c886508a619dc40b91ef061a2f2418a89412d4e30f464780c707820a2c3d585a0804b114c33b858b199a00920bec00313ba19c43534025804a0c345e44025861a00920a2c43510d902f620f81f7077e3ea2052c41f03ee0efc9de401d8ede1c1c9bd4003803a00140528003001a182405e88dd0ca2003433881e8817b19441954003814a000c00e8651028a10a40be81d10cde184c0dc86710cfe23dc8ba8adf207e05546d391cf0d320bbc05e8930837300140528145000605f400e8c7503720c7c188885318a505f6052801d0ca200140be832b8ce2182433f88f910ca141a0becbd5183631d433989ac828b029400e8005028a182432886710cfe23e48bc832b17ee05f41ef9492865719dc40b86512a4647bc1b8417dadfa31da0a2cc1b18ea051465f40a580060074002817d014a346c0edc9dd0c1219c4328867f11f245e42c5884d1582372c587417d800600740be976303b50bb60ab815515b9076e68d81da847711140f795c083b7194430486710cfe23e48bc88f722ea59346d3858b05d905f6001801d2ec6001468d817d0b1619cc0ed860502c22f820edcbbd293631fa001c01d000a275c00181db001a237432886710c1207a633f88f922f224ea0edc01d13ae000c56f8651003a275c00189dd0ce2182433f81db11f6217447b88df22ea351407781e902aa19bc21786090ce24dec3b787af0bc6124c2c18527207d07a632889fb0655076e4ee801d13ae000c33b8ccd0ca227bc4f941458ce6548c49b88db120d000e4e68005001a255432886710c1219fc47d882b10ba23e48bc88f711be45d4b26949302aa02fc6a283df03b65bf45878b2d26f61ebc18883b52c8a178c0d5870b000502962289471262e4a640e9842312ee34ac06089ce803b194400280a5028a109400e823b001a2cbc33886090cfe23dc47c88fb11be235c42e882b0b16055c29487b3207a1e4c2ef811b0c7216640f4423b814a051400e84250ca200140068b2f15921824b5592b315be23e40e9845125324c5ca3891791c26533c69680091b962d0c3d4812b06b20d041aa41b98ca2162c0dc401d9a360072108d16f02f30f2c31f401d800a08448ec9763000a0844328800d0c1219c433f88fb1056217447c917911ee226c1f18157003a54e450985f90f5e0e941b483b10355007692d8445084a00741e5821b02f24aec11d87530e521acc6fd401d8bf211142369471003917e657e8dcb157d11b6212945520d6599c38d43e3958e372c59c43b184e65912108c651001a1824338867f11f245e40c483e302aa08441d843e3957a2b746e5815715d208464088f7e82fb2e944658c28828b02943288005028a05f4215800d0c122cbcb55846d15bd05f60068ac929022c8a0a2c0a5028a27740be821123b20f8a108c1d10562107c22288111a560f6467e821087c7194433886090cfe23e48bc83b115b657bc57443b18c1219c432894932d560f7cb7e8b38828b00140be8955001a19444e6814482fb00144e1800c828b1824338867f11f245e40a240a5814a05f40fac1af05e905f60528d1b02fa029418f84250ca200140fa86710c1219fc47c8ac9162a02fc56f8dab03ee4c5c159822706962d0c0a59290849f0c7c22583c1049d0d261a4812b0ef25b4c8cf4227a2f2219486441f7843610946d582b308960c7c0e9933d044e089413d834b1bf624340fb4371992a02fc60e41f5863e1094225865117aa324c4658cbf06e2074c99e81f50616314c127cd4104b61ef4127922886e3184c2258c1b2d26053c0fa9435069a04aa0fac3c10616314a0edc6710ca2524c05f83df2dfa2c7a0bed4af014b194400288d906e207442158969064a02944ee86710c1219fc47b88fb22ea217459181db07c62d0c1da8ceb03ea053c0be41db88562b7c6a280ef0bf22bcc1d892bd03b50296193800d01de19c4304867f11ee23e48ba91791a8a47644aa80a486e319440028371001a19c4304867f11f221944e3437191b2107c0d78969237a0dc49bd49fb876a27ca4fbc3b516452776002800c91b3194400289d713ba) (q (ReplayFast.packedGroup 6 0x2e122d0c65d0b8d160eb97893e8a4b106c8cd4475843646942d0973708e90ea61fd805a849b093455c42b3863e0d62126c2b304320acc126892507520b845c043a9924a0ea2273c42d0e9a1b4c40044ada1ce44942688ea680ff10b43a6807e88df0ac42238822823b0474237424d8566203c1268a250e49125e4478a1c88db2aac22dc30d15610ace55c82b308b62a1c351846d102636545bd446d85662a1c351845b1026384222dc813150e2dfc18391ef17050ace1598aba800f4f443df800687c706246a642b385662ac2000c10d00010ec61898b5c87530c4c1868b7485670acc55a4349829e1efc048432b83a210ac4b442b3861a0b741598aaa85bb0c4c55442b38566476455242b3881e365c49c88b3061a0c4c4448aa9072a2aac4dd8aaf08c60ebc556426b8ff221a20f4cceb04b253fc01841db82aa039e0ed8d428007051468d8003159a039c002817d000600349598903116609b459e40e78006039c59941e18c5e462a0bec1452ec6051468d800316a2000c566800301ce0514002800d16660ea4b43802511f245e48c387931a8e1cd44329483023625cc063817d1e2a52f20bed687004a23ec4158af70f662a7a0a2c145000a0acc00680e7000605f45998b2706360f8c59e417d801a0784408818904d50516001814505662734002800d01ce000c30481e902fa5d5419542b381ce000c00282b305ba11cc0018005001a5a1c01288f910ca261a16ec26305ba19c43048349194e2f2c654843308ad0d2633883b106360d241f1c433106226d4455434999ea2f4a16ec2dd17b90c9e1a0862f2d550ace073800500060aca135c26b1efd0ace15986710c1221f41a483272dda0ec667a8bce8693329c4698bca864f0484baa8bce85670acc5ee43178f662482135c15702aa30520f4cca718221ed465840e781ce346c07381e911ba0c5c0018145800a19dc006832704d6240c4598ccd069232c40a28c9e869319c44c9845b086a320a193cca9132632f218bc1e9139a039a0f4c0e71a3607a2135d681004907a6001800504d6003419380050006039c0f4826b001a1824ab2811b062e482c59e4317876a0eec65442898f3e1e94194426b83d2255407341e981ce000c002828904d607a4002800301ce09ac1448317064f30441d88c18862f009447b9175000619dc6668316851309acb40802511f245e447b917502fa524c05f8d4507be03bc1448b5084770f1411d42898fde264c4ef8327190509ae6618c25066a32ba0f4c6532cbe595c44f8cb082fb0a2460840e7800600140f480e706922b342148dab063e074c22583e3256623e4432826b22c6046c18a831302fa30cc1e0835284d723e4432865504d610a46d5831f08da31cc20b81dd023604ac3d4872d27721d5a236c26b063e074c22591950eea32441858c5087c709ac0e98cbb08960c541898c5f0eea31ea135c4291b5620444bb83bf14261cc43de827b04b609ac36e921e869307a40738003000a11cc566865505ba009447c886513010b7632a8cbb195e0eecac085a50242184c21a8867193a217445340e783d2000c00282dd1312039c5e98bdd174610dc1dd86710c120554b64949323fa21c48ba862f10ba238c47b85df0bba06ac18a96b10f621304a3740e78896000c002865508da4acc47b88f922ea21941a496c9062a2fac18987a90782039c5fd4349a56623e44328655063e10a460c949307be077408d87a90eb60d641e0834918a20c4463942dd83d2000c00282dd17ba2e8c5e5889f17a61a5c5e5889f17a6204405f91ef17890b7600180050caa0f8c236802511ee23e48ba88651a860b72236ccbb033a30921f1c65503d2000c00288110566009447c886512e202fc8f78854856730943398cf5195d07a600180052d0e0acc006802511ee23e48ba917907c62f7c5e996c91746074c0f49723061a2eec17a8bc487c75a1c00280030566003401283e308da125c65e831518c20f041868313193e118c63e449791f620ac47c91790cee351c11384970776205c50987af0efa591224bd72318e5089e18f81f7084a089a236d687000a000c159800d004a23e44328d43196245e46549623092e0f8c3388163086a26ac42a91d9118d0f8eb43800500060acc006802511ee45d4236841b0cee33341f1446d984e5b2465e43e3804a23dc8ba8671062e30642928162862f5b2405f8c9085bb32a4b64897085675a1c2258003000a003401288f922f20f8c0e982dd083a0c7c6d5831717be5c8c5dd80a5017a4cf4159814b0f560d2c13d89d2862f107418f83bf19d22d4216ec3e32d0e0014001800d004a23e48bc8865089607a46a18cb112e6351c063873513be107c8ea8855061631141e2831705ba4c0c3db87bd10790f8eb438005000600341f1846d174602fc3e98bc488db0c7c1df841d004a23e40018ce9184e02fc9568c9e87c75a1c0028003001a009447c917910ca25c4a4980bf07be21541f18d4303be32c406397230fde221c46343e3800607a21d8c89f15c50d4e09587a90e5a0d4c8cf920c86e3199c8f9434188761ecc58b432b932632e2144c993184d07a65ef89931795076e09095108373055c3d9836683470e841b440258ce24bca001c0250346237400184530cee06e440b91ef112506e600181a30ca20014012800d0c1219c433f8903116623dc44d91d903d2) (ReplayFast.packedGroup 6 0xc4c634428d80a655a46498bc3051a3312166c15f06810a3647b91751b4e4e24643427f980a303460586072ad22e7c662890311660a349c48c0283ef09fc00581f684ff126402941198232250413f428d928255a45cf405380a62c420a2cc950ca620a40a241f7992a0c4c6354145ae46319a08cc377190d014e052805302322aac56c8145051a07dc35b841d059e0c7c1df82cd0d622c7a166c8f9059a2c7a167c269162507de20e8ad91556184c58f86530d625aac47c81f7063e0efc166cce915850a360a28d9d15562b6430981491d9a003413481f72e9a1e4c1468653163d0a36339867f292623e41ef91790fda2c7a134c1550c260c9a0fbcc8f134a31920a2c66b0f522672029c677014a224c35b842500160afc0a28817100e35bc55580030a5612047f3892f1f66086c18481551efe062418f848d0b0a07dc02984051f8210c41ba94931faa09a44b341f7859e0b342b24145a6b204660018aaa814b0464052814503ee2c4211bc86511f2576a0fbd07b162905160528b11028a0294555817d0cee15145d6800d0ce2182435e8237051a194c01288f711f223ec46f886522f22174415834d03a607dc4438bc0851b1824338854503a619dc5e492b311ee23ec46f885d105607dc4438c8e83ef199443e903d0a52166408d879303ee193211bc00d163e2bfc25189952bb505160528119162902960528119028a08dc0058b23001a1ad45779183262e2c840a7825d8c0e097211bc0a5046d05160528119051a051455684a316462b14001923d165a1adc01288f910ca45e41a6d48312e6351c8c3811b018e1cd43c9876a857b147c46a4285911a14020a2c28522d60512146c0a50232074c1468aad1602128c59180030a8a2cb4b91893711b613d4400428d814a04645568b230d7a0512142c9cd170d08de1838b0080af0a8c02b9422824b272c9e3827081db4a6422882bd0182459c6fd40a5814a11448dc834d084a0464052975d08a219dc006814303ca0a3492d8b2f0946181c3d980ed0f520e9c142823715e503b60a1845103a62d0c51688170d663e1407684f7064654043d18355167a1d4c0928944874f49440a18393884a0f3c40e428d884a0f0c1c94285801a19c40e9867d0b160a340088b3c846f0e9c11b88f711f6226c41586af0fbe0c641aa8285024a58e473a434d814a11448dc889284bb1c4405e41f78c8e1172052c45108da10743c4800b262e51c48b8814f111e00347c08aa70e2202f40528aae817b1ecc1d38953124e1f7a052c3bf03ee02f4052834d0a9216ec67b825d2065229e0e989d0911f002c0e980030a3e221c00184510cca46ca443c0bd014a16c4911487d82ae1ecc2ef478988da1e24426c30715511e26a57878900064a6498b81d3299e27423c4cbad00051dae34f95aa8d8325cc6a380c70d811176332845d0b9511b6449800b08da074c33b884d102e03b4403876b2a021e22433c58d2de5216eb918aa890a72b4c3e3d72315811dd68bc8865083625cca4187ef018e046c39a8f4c8e87163c3a18f56872707dc7d4422788a230b49e88a370f7e06041c983c1253d04661868b11061a074c08c8451044e55a42518ac310a61adcaed89031166250418a8b130eea2bb2113c30d02322aac426800282330c344298b1f001600343e38aab0c0e19c4228840f08a6074c33b8119145a2b0c40b8cc501da5bf447c876b1632089ca8087c28f8f194c3e38025162623e468d82271585215635b8b0090a7114c449446d800611b2426c51f0cd610a40e9812b140648dca80874508a20ca48d9483d89ea0032411c5d91fed201e33b8d350c564042400c02500191f1e3388433081e194c1d089b687570cec19e820f02360a941d581c88f7b1e643ee891d123e237c8bc95a48f3b060c3ce47a7803200540c741838f4e060c25647a78992135426b8e8a8f4b402472c81a11ea91e867a88f49033638c23cece891d491db602c849084e73ad489c8273213d1c6e3e2803e829b00540a646b98e9a1e94a7e45c78f8e069a27fc3fb07fe0f241c4432589fe24643ce4131864a04c49fb41e18242069c0f080e68a930efc18f969d0e36369437b86b885c70b8c94c41e183c2216a297d4eb100d122609587a9246e1ed44df437986f21d143a589a109da1e844c743798cd65adc6da83790f4e1db429744078b3619ac2e384890f3e2682038d2370cd61d9c3b6840705d608ac2ce92ab00e2172c20085488f6f48dc33593491bd61dac20384f7045657d4a80447d88fa5482302c3af0c091ed63a2874b04f51de61f0950a84eb1964ac0425b863e10b43de827b04b609d23b0c2b527451d761cb95fa8eb70c7c92e44ab89ee2032144c44b085a0a24405876b0eca0daa1a6c44b245250d4255880c85130a243b58765100610b4333875c8513112c216880d069a199c40091c3051113ae26e8067027f13ac6a5412f825e04fc0184731829e50e2394c667082610b4ac981df0236031c2e387f323611c9e30e859b12b51c96276898e8e0f086c1e789d88d9310b4397874706d51a9e30e93a48d3313ac41b89f48d2f146c3b08739055a1c9a337c3a30f0d18161dc8c468027004c09342038406081445245f9844a00c2296d3ef0a5a54522eec5890e1e1e0a170c30d05c1082e214820a8b4b05642bf43ab8c065d921cfc3ab073e485a1d5cb6d0756))) (q (ReplayFast.packedGroup 6 0x2bca13fc1d708c909a697382710106063c99c80192821040e0d99316807b03f4081803c8497159456541f58a0e2cf20bcc31306222bca04bc32d004a025c0bc81f50495093e01f8f730bb23fa2125c211012e1adc127826882f30cb401291ef012e119c04b832d004a45bc3e981788423025c1968025000619dc10882f50fa60e1c6b74211865a009433b824b199a025c19682110049092e2368096845316345a542218ce2003209bcbcd0a0231c204bc24f044204dc0018469012e576c47c917904522ac41898b7f08822dea114c1370442000c234824f012e576c47c9179045223dc8ba8da7295e2e2c5bb9523171908a65b18b672a462d7204bc003000a0ad45cb8b7d173619cc04b4137aec60884125831f065a00942238003085204ac3d48735011224c494782b706a61d5c1e0828f0dba08a41ac81370062094c9378b688497093c11097631a3609fc30380030c9e09fc338824b0cfe23dc8ba848d1b4e0f7a125c3b116bd0886110832d23de0092110c32d004a19dc110824b06f2100c40b424b8c0e0032110c6770d62205c2149237065a009428686770d62205c095873501121d1421492370f521abc1968025089e1994127818917d20dc428f876f26f6246c3c583732c9615ec12582830a9e155422d814b044216ec02e4371865a009422783db06e20ffc626845a8d635d8c1968025261a1abca5786b10ede4dec3598f85287a1d543b846b1a95e5d8c357832d004a19dc315851f26f6163c70586b31f0a1d52357c32d004a19dc1bc8817065a0094201d30d22de113c27a876f26f6100c99882fa8cf71dbc494434d869a2f8a114c14b045259aa327c6550ca22d6a304d5c511f109fe001800504fe0c4c5be45bb809a59d20cac19511891596a728b4a8a03105c32a81dc88bb1c5438b821485c345e443284a305c2214a22dc3ff06460bac17d43a78f5e54da170c9732d9a2c3a143cc5d175623cc618424f865a47c4012c2e1049e00940558119014a26241df831f083a19c422d88f711f245d422e8501087a0e9c0f88dc1057e24f455d8aa302ba0a1a280cb6719d22d6222ec45b077e10740e8905d02921b2c7d4821b074d116e33885cf1f0219fc3298aba874f23e48bc885b15750d066d3815f22ea23dca6e95db0c5e19ec1a042e1849e02ac05282699a362a94134917511ee128caed42699b4e2aba127c0ab004a04640528609083a093c21e8155017e18bc58b87af04d210fc18f83bf074e1b84170951684d3093c05f86550ca65d8c68d826917a1093e222824e85c31e8c179424fa2e20c2c56a40258156046405282e1049e116c1868609000611744cb80bf004a30745d088f911fa106c432917911a207740ef87ef0fda046c06387350f263c54ad58be708ee120460b858d011a1c4c271448d96be369c5c4424f814a046405582e1091a0c343388b5f26b204ac5c7874719f623dc8ba8da706162e241278b6e891b0b84236d359000511768b5800285c302ac08c80a508ba0b8468d846d09130c344cb446d817e096a22ecd1b0156046422e846d08520b84244800288db0b8405f8655061a09a45e6445d814a096c08c43df86262dda1d3c11b087a19c42e780bf02aa18bc8fe8b17072a1ebca1a92d1245102ae055800c870b002c1bbca210a5652f4432917910a633e46a38b0e83ef5b642cb87cc815707dc97d837703ee0464002800b0ce6107468d80ab0ca613d43a184012d5a19fc1c288f9077e21948bc83a7011226ac3e343858ca619cc33f88f922f233a43e340ab800a151468d859b09ea1d0ca6d83bf079602ac2518721070a25b45b843a795525aac5814385887a55f43278aba86ef0464052800b060e2b5a1a6d72317dd0c9e0058ac91686470458242cf883619cc703957d0cfe477c00042bb8ca619545d342b580062d9214acb9d2e462e9a146c92d126e45d441781f10e62520a130c429103e098213fc003172109be08d959a84b70c3415d4145a76623e208cc053162103ae32997230b1a537a029c05325f603aa000c06900020772075c0a500a603ac08c814504b619cc329867f11ee45d447c8893084a1adc13783c312864c943c9899b178509be005968a828b04640a2825b8c0e07de35b8892828b19cc329867f11f245e409d84270fce07dc1e195170f2659743f481450e7a45ac64841f78ce6194c33f88f922f25c8c47b917515fe45ac35b8da7190e11046444119980a290c5cf81190c0e18446058c07134e11346018c09074610cc14a411994862e7c1898bf1084a0464601831f134e0f0c6058ce9214104661d184331afe115c39e86711812253460540eb80a64bec075403d825e0722009c03d002503ae02980a503ee09fc07581190c0e328208cc6730c0e0464308956919322f1c9ad9389193a322c1378cfa8233181c64940eb814a014c0fb827f0ce603ac64a8ca1086e290c5e4866f198a115c64788f9062a0c4c1ca8865187a31ac8b184250436046c7d440eb80a655a42148673051a10dc19383850cfe03ac47c8903029e21944598119059e057cab483850cfe23e44328315069a115c8b196a7072a046c06396d30e0e30e4087844b056a096ca1a434da7122f02167cbc7059e458c4a083cf0436046c7d48c8a864f4d6408c42cf978e30ec1dc8456823355a41679389023222ac458917511b6369c6628bc0859f) (q (ReplayFast.packedGroup 6 0x4c61868118824f059c098405f80ae049c0a0805f027f2c1456f867302c22cf2066c5f71675017e0938b050282049c0a3867300022c8c44989650caa06443b7937b2692518c38185850b1e124c3408b3b11f223f443288d12d9a1404487894d0192033408f870f09620c44270805f027d051e093814580ae2b7a0a0cac9024f00041898b0111260c54180937b15d608d43d78247209a2c0a092c31315ad0416410870f0a6a13742ec84950abe1f62081c173028d03b6b4d8912814719cca05405d886e209202bc0010cee015c092955113aa4a6407480ed020a0174b6c812680bb050424380a300ba040c28b412780ae0494aa889d51a06003433b800101d24a6407681050c0e3fe2076c12500ae0b8c33b86270b2e5b640764125a3e2224a082c10501fe09942cb856f090e028c3b1805d0207072414b84870b92530c02e40ed8d4652f47fe405788a2074c0008665028a0b8c8c181090d3e246ca8089d501da0bc40a08d05080a116402b85c903922704024934480af05140e995010212341422880012306199448d82f101da101422c89d50282496c052929901fe147c34f8d03001a19c498b82e30c06040c31388cd024a37ec2bd8f85024e16148e488e300ae09c447d89670cf9049633280010ae213dc4d895210da20494578802715f905160848892826f4d148fa41278f5e19940a7816d0662177c7c2848b0b324b742e54069a3e22b0a029c3c92add009e303839d062d004e0ea859f12350006009832d004e02ac052806900020aecaed88f922f20a541968027014a01a400080ab028a0cb401380a500d2000415d80ab00a62ffc5ce95db11f245e46a382690d8a1e4c3ca8127061a2fda093c00100d20cb401380a517fe02acaed88f922f2351c39a841b10ca077c063805311fa234430381cd0fc6278404b81430ce210741e6974d06aa2fd418c840108720fbc15582ad1b962fec3328e092b562fe423b858d0e1e137424a8521123614743c74069865a000401380a500a65d8c12d4001865a009c05586070001004e52180968003025c5218001024e01a419680270912014a000c09714860cb401380ab0ce219fc47c917910ca014c21e957d02b623dc70380f301e2049c0348097032204dc18280012e462f5a000d57500025ae4b668a7d002504de21e832d012e064409b830d176d04deaba800103ba077c5198012824f0cb401380ab0c0e0cb404b955100d2009c05585cf024e194c32a946b045d049e1968027015619c433f88fb105623e48bc886500a610f4abe814f1c0e03bc04b83cd083a554403481430322049c18f894313a65cc437087930f461ebc3828215026e5b4456987d91bd633e4b66858516a2031c3878dbd049504de5878ac112a20b3a093c43d2afa057c59c828f12c20b3a034c32d004e02ac093860700d1049e196809714865d8c9c4802700a602ac2e78655024e0c141a08bb480d30cb404b8a432ec64e240138053087a02ac33885cf0322381c33f957d01e223dc47c815f22ea21940df8305179a04dcb6680cd00d106fe04b9389037d0a3e21e957d02be2b1a0dfc32d004e02ac02985cf012e5d4c18681be81eb181c07a41458caa576c0a28ae885032e74aa88bf6845f2f441a08be083eb24b449b9175105e07d2101c8650001049e5e6834117a901a60f981f100d20434093884f0a66297c0af8a7683eb07c4000d1750fc6073c0f98203000106fe638834118e9009e01380972a7e17d2013c7a9012e050c01383cf06b6339c932898d07f20c8c190822305d60a0c17f40f58ce619fc47c81cf0fc6106cb9582ce804f025c01380f5085206fc0a1812b0f52528c1ab966b06b206f41fc83210b9250740278282837f0c7c1e1828081eb346c0fa8027012e0a3c0069409037e184407a8b4a837f009c04b8143037e07d4147800d05ea0f34301927d0f2647c411782b70ce6502425196d1126e236c340894d01ea5b6217ac90f064e567459e42b7812e2ba455e91c10c222b8c2538ae0851f181c0fa422f812e07d40df8027160a10741e686070c2208bc00680f5160d04063298655177d03d6051850302020a0c07a80e883eb346c0df91f1056e0a3c25186730cfe23e48bc8865065a025c0c88ac9168625940fa9187059e1e4c21d877507862cba15bc09709462ba455e8ad715be47041e68ae3056e23e466282b4856f45e43ba879304d10ad64a6800c851f54fc04b4287aa624dea140c12f2b4d09a68c396d1173906fe22985f4804f025c0138499050d009e01391f1001a181c04b83cd001a0f0c1ca828f037e09a41408b2e84d309a46d3887111c6334a0dfc1bf15e50a3e1e69684850f025c01383cd0be90a0621d815f059a18bcabe4269861e2c0a0dfc67126de10dcabe863102be06fa0fbc0552a1106fe2058c2e825f0c7ca4c827f025d009e04b918523e2025c14080270932050c09587a9037e0d5c3d39540804f0a048f880970cee09a49d0813b2a8656bc01381bf031e17bc310803f0e4207da134c2810c0647c404b81430c3a189c0df800d0e4209a433889670cfe23dc47c917522f20d346d38c4f185e23cc5d44281812e4e2404b831f2932111c301875b050210742a4827f134e04bc00681bf1b723ea437086711a22189c3d1954b05d625d45ed867f11f245e41438271241248ea140c677102e397c7ea82812696) (ReplayFast.packedGroup 6 0x34a408ae9163e2b4c21e9199076a046cb1940f5804e03d40b881d102ff051c4c9883c82e32c3c1838b1e81eb009c075c0f501d504164be955e81eb56f456089a5157903ae57488ed15a5009e01380eb014a0a5400582aa804f0a5407580a52306340c00686b501ea2c7c3038027020a2bc207ac0eb052a029435a9317029e340c006918313262ce412e8afc81d70a540758025001600341408aac81d7554414a80eb01ea04640b6c00b02d90416aaf879902fd03d6075829501ea2af421e800b001a264c56286530682181c5638e0701de041207ac2950016003407a827115b60f3432995db264a23e207ac2950016003421e89930ca603d2075c0eb163d04160a183cd083e11147d48127020a0894503803103ae1b1a082c31f02e20e34079838881d72b4c57484a3052a03ac59683cd087a002c006841f088a0d043038b391c0e55f418f80ef029e0e341c4814301e70c7c1a886e1043609ec1a2855b0ec103ae209843d130a002c00682bf2bb60d0430388f711f223f447d8b391c0e55f4075886511a220b441583c7024e03bc07880f3029e056c08d81230dce14e429980c7107e034c2c58697020a2d2c31381c50f1a140a155c28100190a560118aab0046213205fcadb165a194c05f428193262aea138c99315d109be02e868484d3199cb2d424b84de564a11cd3771241084621a813e83ab19cc21b81d48407080c45641f38512008a0f7d6d5231e557a0eac3af2c9d060e1e18462825f0f0c097417d8c1e21f20bac4090eb905be301818282c31a9439240138cca004a0a3c19102f905160ea846e826f06441084025865a0092055c32d0155000e0c88002820310e411c40d9889e07ba066c2f701b1017e334887880bb0ffc1bf405789f253a2011c05700460174aa8817515ae19cc1bb802300be2c22064c6270902564c373811b018e092c70486d9026d017e066867302c2040402f86550cca008c5878b070bee120431385850d0223e443291790191040615a805f1412008c0b088f922f2195458788f103e50336332805700ba008c0008bf3129a2ff44c9854117fd017e011805d2aa2114c02b800105022ecc339816102022efc4c9955f177a24dc46d867f0c221d0c5dc402380be189c0ba800100ae051c066816f004600342cd92ef0f5e3d5c0a7867300ba55441c295d9164e2d445999723087620ca011c607004605144c98b508497189c704959b046f16743d6416f819a195402f87431b7a003406382372d990586332824a819b058420c805f00ba5544000972312662b1444c882b06221e6455f80a7019a0c1c561416180ba55440ba8ad281931b04292405f828e0174000805f01922c943398161168a15141348b4a8193051c02f8673000203243f3865502de184441491aa8193051c339805f082e195402e9551032200040ba8985165a0584114870f088a18445a8868101d6199447b88f911fa046c091811f22ea0b84468882d018e032414a825f07a209c423b95790e6a27043c185cb23d20c1c3af8599001a2c7c166924303de2ce214ac175051f0c4457e427189d6138a134c9930569096e4788ac480bf0174aa88acb00be051c3398866845f3ba47d2405f80ba017caa88ad307a234aa02fc175028e19cc02e955106225a7c02f414780ae05d4117825b04d219c40068ae9089a051a134cae9028e5bcc2c285f684b70174aa880571579092e2a0805c845f05d402b8ae100ae1634308885915d106fe27a8596830b18740e4417588e60172066c3d123de5564a9680cd158d05be59688671649051656d8023164d05060a082c91dc10506ac4906281d719cc304867e819b0e7418d83aa80bf2ebc0758baa804719cc32880cf0045017602e8b0500be01740ba8145019a19cc09e8607001a352423b87410b165bcc0a0816f1685033602e80cd1679051602e814482eb05d4328805f027a017402b8adf0ce619fc47c91791276061406386510ce619fc47b91750e820c44183814115e62c5423b8d49001a0d045978447079207bc8f74175819a017c000805700ba45a4b2b8c19195232f433987ea82bf19c43398c1a8283162c3fe8cfa80bb06fc0a0867306261944117824b001a057c02e86810b0e05d4581415f8812194421b8673072e211c0af424b8812028e32880a2845f0c4c0f9c001160106fe18980cd1611057e32884370ce60e5c418853d115622c40a7917511b607cc34080ef0b0a4fa42c3413f8ce204fa051c607086e028a09fc607281503360af8b0500be074427a815f00be0034338813f0cda2d0c00996f310ce04f42c280cd167504fe0df800d00be015c09e94dd0b0a04fa0dfc8f922f2057c02f972322d22d0a0afc31300be015c0008ad7160219cc21b815f13725b5458788ab085e27a48ba800d03e6537407781678b0a1eda0afc31300ae2b5c21b8001104a2c0209fc1d12a02147c2178185057248dc2ab40cd857a38246de95970a7e1d94252915c80bf015c0af8167027e017c0b3815f037e19cc5828b432de6219c2c280cc80bf057c582894d0cd6147c0b3865502be017c0778001082e06fc0098b23001a5d5430395db165e381c47c843d10ca2c540ef937b0506031c3da848b0ac506fe0af814482db264c00641679592057e18981410ce6017c077843703e645d445580012daa2c020a3c74915c50506189805715ad))))) (q (q (q (ReplayFast.packedGroup 6 0x9e8c18b38804b05140094023915a09b2008c22b1eb9001610f800c800710b4af94001800a000c00080970022113c96f8013056247bc3b791f706da0e4c00ec76f089e4e0a009c425078609fc097831f1f5252642fc400b85060092001c003000b05c40084003802600440018005003a008c0058ac5155a06740848ada803b00440098003000a002c216875105621adc56284a32bb623e443291732d4d001600882b90007004c008800b004e00740058027000a00343388003164e2ab45628cfb120622cc18a894115de2c841e48040804f000c013401d8022001400e4025a6f61dbc13740138016009459140118022002c098401180160094008813716450046012867700da004432a80710026205c5a18d6f0c0e576c80888f909ca21948bc86c1244501c603680110caa0094aed88f922f2004c5a18dcb167901b6005802501561adc0118b86802300440128ac9001645ac05f40118016029401280bf000a1adc0af8ac90026004407a95db11ee45d456f86b70c0e10ac35b800b0232009421e8da71c0e07c45918b2f01de053c09d844b078651ec07994348027002c05280bf020e1ada008c0031561002e00580dd00fe00440099317029e000c1da8613094601c40738de68027002c03f8011262e053c0128613076a128c0738ac88023002c06e80a3002600440364071a35e1e4c35b86070ea210b41d784090946084409f95db07ce23e447d8865112e20acb14833b0fba046c10787af05b637ec06380712d4e2b0a009c0a3002601b601182dc80270374002800d0146102403f800b094604fc14491d900d900468d7879f085a48dc22881d30026488c00888a709ee25bc14f80852c95028e00580dd014601fc0e9802509462ac456480230d6e576c47c88650ed21b9a051c025000a0034303807f001603742518ab12bb6008c47b88f911f621944158289165e1ecc1ce87dd0f36009459e8ac909461b9c0659593023e048c002800d0146476458a40a39136181c012869701d60c6c3d981010f2e1f7203fc00b11ba0372005c0dd0016028c03f8147004a06441da8003065a2af4a40800d0d6e05b4b284147881219cc21b84a302c501fe012807e8147002c01280a315be19cc67a80251591028e06e8025001601fe001916b0572224a005c00b00fe03740a383af22d6008c8e780d72aca10242178aa50ce6258c0ea853d116203bc0a788db04b2059ca6e8683001a180ca3c96ac80ff051c002800d00fe008c2048aa501462ad203fc0dd000a00343038671028e0ebc204807f15c61944318843305122b7203fc005001a102421b8341027e19441448b32808301fc020401d885e074400e400b80160014006814708120374251813f086e10cc55281f315b905b6af2816c801703740a383af0946002c00686b70b36008c5528aa30ce6258c21b88ad08ae2194301824b2d59002e2518409042204fcaed843711f22a9455e8ad910ca008c0ef842d05621d448b94005800a002c0114147804a051c00580231561051e00680dd020f00945588adf00460d04075c289165d037606e865301d6184caaf893711b619fc0a381d1000613d411040dd838a041c22880eb076a051c0128677001a28b43d780030cda074448d859908a2004c34f817f29ba161492c80dd0a7e229ca87829e820f03ac083800d113e09c20e2c14701d63b34001417f8ce2184c00181910cee23dc47d88df10ba20ac2ef89eb0fba053c3c9829f0b9203746de862a82e300942fa414781d6051c00180250cee264cade833508921ebc0b881ef086228b20b8cbd5175a2e820a3c147001a03ac08383ad0322000c19680250cee25640b6c4f507ae35420a3c0eb29022b4a075c14702da03aa0a3c0eb1576051c8ec814706ca128c005800d020e10241088b1e828f041c204800b001a051c0b881c522d605fcb2f41c588120aec0bfd3cf03a905c6005800d081204fc21b8270828f051c32884a32c362d420a3c409027e084421b8c0c820f00945a140f5acae586c4cb40eb852a47c4012802315762ac44dc8aa4804b03ac01291d901d60094005805d883e4dec3b78107136606bc02e896881d703d401295b701d602fc0008adb160226945964105a35a00fa075c0eb01eb47c401240eb82fe03d40758025020e051a075c0eb01ea051c012810502e200340e28613076a08e20e2c67b045105c64c985850cda07440b88228820b03ac21080f5038a041457441c5820a19cc0128b0f2d6223dc8ba87f1167208ec14741719b7a1dbc48d80dd048903ae07580f5804a56dc0b886b701ea0a0401284451496257431f417182e2008c002800d00460a0207ac0252b6e03d20bfc8110846534401240f582e203d400282aa81eb5a1c01186b72bb623dc47c88fb22ea20ac8bc8023083e009435b8671065a09c46d380f5078e3e2c06c817f122a096a0bfc0230d6e009457e87110c0e0ecc143417182e20094140800d26f61dbc28f87af125205fc1ca955d07ee519a0bfcabb2d5a24820b8c025020e008a020c791048e0102083c2b1083e1114960937b0ede041c4d98dd310f631341c1922f0e9e07fa07ac993167102fe000802780462ab2012c473017e009401380a503a605fa05fc025014a009c0e98147107a52044e68ad2804b03d408c8027032200945968adb017e269442a40f581ea009c0b681470016) (q (ReplayFast.packedGroup 6 0x4f422684f522e2059a05ec12f01fe25cc0638133017a0f2c14140ff81fe04b40c08311026106060a2835d0c7d03fe097808b0272204408c814501fe04bc092930d2b7a04da07fc8110232106c3f181450876073407f8181026e0c6c1ce8799235624b44998937114a2264417833b12e6083c06382c32d2204c20c0d53f028903fe3f387e3083e1074098813703ee0c6c1ce87990581022e8f88145011607e205ec3070261022e8f88145025e022c14f8125262e053c0c083bf0796051c0968711017a03fa0c0c08b083a5082045c12f053e049409b841302420ed411381190cb646ac3cc89332a1a217444c882b262e051c19f814f0302083c006860f0bb61f840d4812d0e12022c1e282a4853f0a7c1138118853f4c5c0a79183028e340c006829f20f604da14fc41b0f660e748d58799125a24cca9b889b113220ac30583692bf60a7c3ed8105046a083c0968709014e0a8204bc13f0fce025c8d342af8f5259aa0bac20f02ea4684418428f80d6220c14740ff81fe0032156c52702f61b3a155c29b0e410a7e38883b30fb50a5614a8c3718c10a5639f873d1865033e09e80cf025d0a0614088ea851f1bb49c7426188a20982143c6190bf50a06448805922f5098607f932701fe45f40e9856b038b19749124163a16642e425d8e8081ff03fc09f91f1038903fe0b18119139a04bcbae812501fe04dc0909585028e0c6c1cd94f882c7058c113c81100d9058e07f81372eba049446e812f03a604fc8f8958502c609d414040ff81fe04c418391f1028903fe8ec80ff04c208960a281f9861a04fa07fc0ff23b211440a2917102670c2c09640ff82664a6407f822708a25d7409f8125028e04bc08c81f904da08942b0426190220a1c06f8260850f20443a682c4850711d440c8118850313d409e427fa43a499213ec6451a8d02f630780bc834b402c7e781a51cb509ee320869084e31094159426f873e0e645c3425d8d3642f212dc66109cd0916122887525d619e212ccf791cb2064c7aa424d8c464872125c37b05e5065e3d08197032606847ba41979caa065c71f424590ea091426684b51d31091674584c121b5004600882148477190c3484239876a58ca118c1d10b36198c326861908a24eac115c56b22f90786684968c81cf078431680e6845353140064169901e05a2110c79903ab103c444853d03aa22b210fc66123cd084620e94d481bb109ca5480dd2532142c98b4203901e532a0ffc65d015107f67e895d31f9507de08c88f32aa204ba0f9c5912aaa00b628f922b005a15720f8c65f2a41067e2388e3f033e3d220f7d4bd1a1e04f43a0813083cb1c3c37441678e42059c6b041df83be255408c41df83be554409241df828e04dc1cd89cd0272054c20a831b08761e64a99811b067a543481a889483ab18b4a7d419d9f9a39640cf8f54812f046439e813c802705fc092813f033a025c1dc812d038a4ec40098313026107161868144833b04fc1d18146830b346c02f417f877604fa0b9c72102ce40620b8c5670c9905be1f9943e8277133c45a88e9027505b622582eb2a5d05a62cd866107fa1cbc393864d0e5614c4276836b100a1bfc3534001800209320b3c00118b5058e0008c8c82bf00044bf414780022cda0a2c001163904fe0008b40827b00045a7413b8002185a09cc00115cd04de0008b2a82630004586412f80022b42096c00115f504960008ab8823300045ab410580022d22055c1050155042607e834a817702ecaf44107856258448d840798cc6463402f401f803e149c03c41018dae4caa07ac3f127bd03ce03d84b081d715d4a2d40dd8cc6364a05cc65b081e1f8c93b96cb0b66469c45588ad0e6e1cf4432948302460cbc45280b901a620fc18682ae81af3dc44a5803e81974c5c3d99626814710dc32d840d24ee14f410188aa80bf002c006805f0196028c331861f0b3655c440d854b0f81032e05180ca813b035c04e8d15219a1f3c8a940d78f26242c68a913d0faa433a055d00d01564052051c6bb00bf002c00691690146017c06b81b1037a06dc33492ed0b360794ab88d4910360fcc36f92db0922556c45c85fe81af017c065c00b001a04f497695710c3a35240fb96250382411c06b816880bf45a4005800d0c4204f42cd805f25dd028e005800d0196028c334813d0b3655c430e881b0f8204b40e181730a7d028e06580a701463f548b488168197002c006813d030902ae3e5803e814b1e740b780a5095a133487940a589b25aa2051c0010c0a32ac1d98c54812f000459583af168101fe2158a070ff20b5a020c30d163d002e68d95512402002c59183131601002eaa8800b00fe45a431292010082025c05181250f3202948c4889d22f25554a5e9262814b0c4c58140a3812e0104005920115be2cbc58280a52311025e8b480972402028a020d1f10081025e8b4800b008232d4baa8096814b07f444e4097a3e23072029c447048e014c27f827c801701fc052807f0016025c189804103ca02ac05fc31515d502ae1e4952c814b1894b9d40a386262c3a04bc041088e2c141888af32762091c1e481e507e60fd41c59499027a1894ab881c90a7e4bfc13e973a801701fc02085cf03a210ac118813912d20084005407faaa201fc3f38ccd008101fe000916916ad01c630593ac80835544020406d8002579a020d2011125) (ReplayFast.packedGroup 6 0x59bc13340938966024a107c4b3093500ae268802a8417134c01541fd899e00aa0fcc615005507de266802a83eb132c01541ef89ae00aa0f4c60d0055077e305802a83bb131c01541d9898a00aa0e6c4c3005506ae260802a835312fc01541a5897a00aa0cfc4bb0055065e25c802a832b12dc015418d896a00aa0c0c495005505ee26d802a82e71364015416789aa00aa0b1c70f005505861d7822082bf1cd40f741258cce04920a6c21f0021051e105801080b3016424885af2445051632d81f4819b113c066413f881e469c22a8bc5115a195c97c4101876e0eb41d08c3e812b0e7c1378b6e806b396c04a84d11fc2514476d8035098a3fc42b78f050c063f3c6b3801102023ef414e8d8109d202147bd41018a2a164402c812c812b396c12f802b0a0a13bc27d8715201606947f88fe100ce4de401d9021012a20d44419271263200fc3c291b51f7a04041818fac827b1b543b640218042053209cc4c9005504de2e48d0b039104ce8b580008263142415540d781ae5ce2075c6f901d612c2097c3bb13ed01c601583bd07ba02c4038412d8392063400041138226045c05ec1c10179049e30783bb035504963cf8dde8247066c13b89a31f2902960528517005504660a582ae820b162401540ff8cc20042062c6470b46031401840f180f6159c0e284b081a700ac1688fe6811b167c257407182c639fc73e84c1216101b64a4895e80bf0234015401d8a2209140154011803a346c008405d8bc618d42f0401d80da017408c801d08f2004200ec01d002204fc09b813922d626bc32b813c80bb0044334806d0856007409f813700be04941d6840900ba04e444f95a922ca22ac45688af0236226c44b885d00e2034c0a34071875a054c81c85c714b501b6098801d062604fa02ec8dd0021007600889cd0272007409b95510cd204942a0811900ba04c4208873f126a20b4038800d00da1ebc9bd8307028901c6008866903a213d49e88007027a1d7c30d85dd005501760088ceb00ba0034156800480bb004433485410232554409283b5139a04e42e7805d028a10f45188799002221bc4389179105657bc038813d08be00aa069c6b919d619a40e8800d000a166c1c095490a4e05ec30087b903d100ae0698b3b020a137c08282190055037e09082388057049c09180df159600ac23d8b4a80572c9407f80f1005503fe082881316622b8407f94c507c60032091c12304320412091c105102604bc093886322ea04b40828c2323de326cb1e8122825b04bc096810510d624e406f8acb1a8e1cd491392450dfa19746e58c1f0b22304ca90890109ca37d43bd8e0e825b041432e8695025a049c435893910c645d408280df159647bc2c8800d2c7a372c64b412f89be0412093c1051026049a096d4c50209049e08280ff0191048ea628cc0823f57dcb0140ff8d5203c4a63817281e3204c08240df81be0412077c4fd1ff903862cd937e81bf034c8f58b3a81a7034c8e840d98c4a0002069c31323e22b84227810501a6245c21b919124022d2c559840f01b256a443693e7072a2c942318b3081b30cac18c810524022acc2278917169622b444b91792eda2d148cc80e102360eec6f88b250f3258a2069c105124a2b2c8f88b4b0cb62c1c57082b1062a2bd44d78b250b064692061c3c10185033e4f1800081934b6400040bd832e000204bc471032a067a045c3a5194501b633a81550c1e0ed43de4053adfe124200ec1df0021004e158801c802300440368011011604e4097813f0026014c006840d086e3f548bb866f024a051c1e183c9089604dc09691bf02321c44297901880a7004402991ef01be1b244494053827e04bc0458139086e004c08c80111ade13d404b4011817a089400880bd011604e40978137002604fc21b840d08aa22b443280c9001a5a24029813d19f204c421280cf0f5204ac3a381610fad033e48a8118819304dc21b840d08aa22ac8ba86752d92369c09280a3028e4e2408c405386f2205a008c0bd0026022c09c813f086e04bc2068455115a225c43281cd237e046400881470cde0c6c006830d028a014c09e80c914b607740ec83390f2618cc8d783ef058604c2064c11b0242101c30e812480a704fc2068455115a21942cd865919f209d409881250c3a1ca2008c12f017a022c09c8011027e10dc8df81190512224a008c12f017a004c0458139027e10dc2068455237e0464455917500220034b648da31b8204940a780ef00a60c5409640118cce4f443df96892bb21d9c008812504ea1c7409e80c70e9627e205ec08b025e02f40a380c9028a03fc09b80cf2bca0032067c1390cea04e41968811023256f43cc91ab024a24b41e3917501b204b41d9871103f9032605e8147011604e409781cd02be10f407f81370826204408c87e30cb656f43cc91ab024a4b5c4968933126e0f1c09395d90246047c8ba88cf105620bc00689730cea368c6e0815d01de03c4299883f0192041438780710c160ecc34c87d9060e175c2ec80d30a5a1382064c12f023224dc4178973018e196c09b808b0272189c064828d019e140c3c6813081ff02f4a578146817b02f44088118817b04bc07f81cd0fc6106c05e81370f3246ac4968933126e533444c882f054e0aa4a9589730262083c063935e817b04bc0458139088a02f4431886b22ea24e46d38dcb001a))) (q (ReplayFast.packedGroup 6 0x21fc441883b20de43ac2bc8f270fca527437890ef26ea048a071c0e321ca3a1c0ec90d681c7038c015819f2205038e74a81951d4901fe00880e30dae033c7d2825f05361b5415d87170da2052cb82887711060a4403f8daf1d0e420486b906f04a203ac79385770b5501fe36b80cf1f4a097c14d86d505761c5c368814b2e0a21fc45f86bf00fe11fa0a5c32f21d1047e840819f211903ae17190ea81c716d436a86d12a42038c0678d5a81c7033c36a82910da21c5c15380e30fea0bf47fe80eb0ee643aa075c01100fa2c62071c5730b5502360c98208800b1c5c29580050b2d02067128e751cca5c1c74b400580fa14ac148856f0ada00141f4825b01d20202002c65d00fa15bc148856d0e2e14ac36b86d50da21b4c00280e301030bf44ff8892800b159c2b6856f03a201e4000800528ba47342d581e322ca10acad7400585fa0e54449842b05b20fec0fc8f1f163e2c542358005081e45dc56c407d80fa14ac36a86d107d2096c074815080fb197438b807f011a0a4404081cb00f9020638b80cf052201fc04680810e2e01fc046852b05221b5436983011126038c4ff407d8af20564a2385f1054e17cc91d8861112601f44ff40818cc6074408f808101d61a4208fc6d106023ff439e80411685023606786d50da61c5c1e5808d13fe47ac29580e381ca22448e6408d8a561b5c36886d323d603a4117815f161e038c580407f819e1c5c295829b0da20cbc29a832700fe03a41f494bc80ff197412f8717019e0a6c14886d71f4a0afc12b887711061b44295832f0a6a0c9c6f686d50da601fc072842b05b247acb5e807900020cc41eb889106860d7400681e9065a3a54881832b0aee509c2d58f9703263d8203fc717019e0a6c36b86d1065e14d419386d30daa047c425807f01aa023208fc25f0e2e033c14d82910dae3e9415f825710ee220c12d86d10a560cbc29a83270da61b54137814b2a6a047a0a5d5f729ae45b40a58a06823f047c74a8e73032a4a9c752835d0c4a0f5a08fc535064e14ac015819f2206189408f82f50e7a2cb2198c3311d2a39cc9fd8eaa8663067c171906f21190bd617a8337033e38e2197d107033e3aa2196c19f254e39ca195cf2b047a4232193ce19033e3b9a18cce53033e3fa215ec2bd1d36065475a431183f2195c3cc86ea861f416c0cf8e6a8617393c0d58fd681f307dc72c40cf861e1c5c2c286d50da21b4c008831101f20414008858506160044067831915c60c8e8f88321861a2c6218cc01123f60c5e448800c862300442c286d50da207c2187c0110e2e04142c286d50da207c436886d316a2203c820430b83e22cf2182c49f0de639cc0cf908086070aa4346824485ff04ac3d494b685ef393c0fa8e5685eb3d8419b910a85e739347e381f71f850bae0fb8fdc85c7067c0fb9108829b1ea40a642e19aba354c015828c84df09bc8858ead033e43b216ed0f721be076474742d18fe652da167c2cf05a207340ee8eb485a33a6c0bd9110859f3af489c81d922310b360cf8ff685933b1488f819f21f90b161618eb51d1a07f475e42c3858643d40bd90fa8587082c015913885830b0474d8eb5032a3a32160c2bd21ea076486e42bd8056067c88842bb9f4a55b40238e8684df09bc87081ab1d2109be0fb826e85730774729413b8276202215bc40d08162b0212ec25d1ca50ad689391071d663e62159ce55039a3942157c2af21f244bc0fb8eba855f0abc87881ef1d250abe09c802b1d610a3672b828d1ca90aa615482af1fba06347f642af83ea06a47eb42ad82c6077c3ef42a99fd23f640cb8ffa8193032400842a7810203aa145c80f0b22197c97487b508fa0a2a064c81301910a967798ef1033e387a14fc14103b2266214ed61d2b75022e04a808b18920e6c620408b8732022a146c1fd1c9d0a0e72881951c9d002e005800c84ef43bc886819f1d5d09767fd820b1fb108ee11d825c84df3a7c0c68eac84bb393c72b81971ca1090697293ed0af908de314865d04ca121c2e282370b9108ee11d8fdd033e3fb211dc1dd04163f5a0aec15d19bd08e6118864b1581088638587b10fbd087e2d6821f21761764865421f8ba609720cdce4d1f92066c7b6420f8a2609120dec24111162324107415d8daa49820adc06f0022204c0de80b7a9920042037c22103fe02dc0378011036206f40b18d61200e056c0ef8bed062a306a0adc65d2cb64c9a09dc3e5101501be0ff813b00de056c0278011036206f40db95550cba089c349800d2666271406b415b809e01ec056406f827607fc0c28011037a02dc122806f00f64f5c4619555047602ec2bf40b783fe1c82037c13b03fe06c40de8245072200fc0068239050615bc03785d503fa3dba037c07b015a00cc1c8803f1a123dd477f8fb9043e3b540ad815d016e0804279806e848b09147f69007032a3f7209dc1ff0e4200440de81b72aaa09bc13b81b7002207fc0de955504de1c8414690071fba04e409d8ffa851b06dc00881ff037a5554137872102760a0e14181f503fa3fe2141cfdb02ce3f6209dc191036e06f42e7813b002206c4345965a827734a46a98d610276357213bd0111fce07f480c426f809e014a133c50f1f09091612281cd03fa3f5a122cfeb032e3f6a11cd0070baa3dda0ffc1ff0021089e32e93e4844b2bcc1858b14844306c498b421f9a12) (q (ReplayFast.packedGroup 6 0x5b0a01ac7170daa0014008815f011a15b43b9803482bf4afc00841518a6a0b2c584414b8dae1f547d3412386323f62075c0eb1d55047e08f8e72821b42cc85c819f1d01038e85f907d20925c7c792406580ca34c2047c03926ba50ea046c08d1caa12a40cf8fea811b0a0c01581d91fad01f67e48e4d00563f0a01ac035201501960239742808b06cc07b94228087010c0ec802b21c5010e75181951d2500ee0cf9116800b010c046803b00fa0a44368856d000a0ba417290a8800b01f401d856f052215b417e8065072a1b4c38b8709008a14ac002859707a20f2ca8f80c916220c4458f40458022337c58c4043811a019401d829105361b5c12f808f0086392472597212302038a021c08f00fa1b5c02180811f65010e046806100ca023c12f9721008621dc0c88883011a00ec03e829104be038c6a78fc10d1a0112071c6a10d4a1f9411e86f106ba220401f408f80ca00ec03e8717011e00ac3b9856d2015023e03e803b011a0194148829b0dae097c7248e4b2e4221dc4418f130ada396a046c07d007602342b78773246902362b786d11e05019601d807d0daa1b447ef87730ada3f82021c03926ba5c1201dc0430daa00ec7eb40438daa010c01d829b1c9d010e38b81d900861b5403e803b00a3120c008404380760a6c36a8e9321c61b4436a803b21fa00ec36b86d520a21c5c36886d50dae01f401d804304be00e4b828877110641bc1288f290ae243fa021c2910536097c8428e6f205e00e4b82887710fe49c441d908b052241fc14d8e6f03b2420c033825f0ee6421c401857121123c64377949d093e06442e79494807701f414886d70da21c5c12f8043033e00ec02880651b1a40c4848972110fe20ec3b99093212a1a3402285710322527478d406580a21c5c021819f00fa1b5c368825f011a0194346912120de221490d80e280cb010c032805100761c5c0cf825f021a20dc442906f1bb201140c8808e821b01440218717033e1b5c36886d304be486c0868d65223a415c022821703763d8a086d7210ee64162046c051008600ec38b819f00fa1b5c12f8571011a2214445921b10760434346814b2e4235e40918f0c82970144021803b0e2e067c368825f1aca3cbc091c04503225272086c0430e2e067c36b86d104be038e82f9721223d023603e80510e2e010c0cf86d10da6097c04680110ae2038c89185690d0e1644820810d1aca3cbc326823d0bce0d747c2410d9e621a84352823d297a0d740d795270f85038e37889231e610236028807d01031a3400840518e2e010c0cf802b00fa0a4414d86d70da2097c15e908f20a65c8443b888320de444c88b85711e5a1f9437888032229010e03e829105361b5c368825f0086398c7388e9b01c65c82022c07d0e2e0202021c04300fa0a4414d8717032a01440228e7519a206ec040829b052201f43468e7a80a3010c03e829b0dae1b4438b887700a2399c73281bb011a333c31587730b6a48942b48e6880a301f414d86d10d7e097c12b9721283e0afc6b28eb500a2386a040c1bf0c5501460288546808b097c38b829b00fa065402188830de61f94039930f008a02047148ce10ad616aa040c5710ad233242d54045a3263892021c07d05220a6c36b86d10da61c5c12f8081008a010c1878e9f1cf23b0cb82971f254621dc7158883261e15c476340819c6e38d47198e3b00e6011cb82971f10ee3874441930f0ae238f2021c07d05220a6c36b86d50e2e097c0918195010206441e48151029639d473081b500860434720415180fa0a6c36b871704be21dc45b82170bd6399429588bc82971bcc039888324e24a9c98787e500fe173c7c2814b0ae23adc76481b506c6391a0a5ce251c5a06d41b182a4824701f4148829b0dae1b4412f8e631ce23a6c10b80e390ee220c3b98e9d0ae2388c3f286f11d42200c7514081808a01f4148829b0dae1afc12f808108fe22dc4608883104e085c73080730de61f949878e210ae239a2040c717032a01f4148829b04be14ac000859701c6085c0408877110649c40918e751c8a4a9c0ab807e82470a4414d8e4300fa1b54368871704be1a3412c82c71cf65c1c953930f00fe055c72385710549038e03e829b0dae3994046c68d1cd90206295807d0e2e165c0ca829105361b5c368825f042e21dc4419271011a0af473a82c700e64c3c8c98080811b01f4148829b04be1a340468e7b254e0d747c28a13031102362e78e7b00ff01cc505407d85220a6c06786d70daa1b4438b825f1f4a0aec046814b2e0a21dc441927102a2048c12f87170daa033c14d82910dae3e94071807f011a1b4c13782bb0da2052cb828877110649c40a8887f117e067c7b0807d0bd50546743908121ae0194953835d060a173c7c287b304ed0236071807f0dae033c7d2829b0daa1b4c12f92f702a23a1c8768f5f011a3e520a8c0e3092601fc30186d7019e3e9436886d30e2e1a8412f812302a244dc15a808d1ec9054606786d705361b5415d8fa50d7e097c0a8412381c601fc36b80cf05363e9436886d31d523ab471c82c7066e01f449740e38dae033c14d86d505763e9414886d10e2e1afc12f812301c63aa40a8d70510fe22fc23f807d80fa0042071c12301c600ac84b91272e0a21dc441906f225215e479987e50de244b440182ae8247038c87290e91d0e4204b8282c710ee) (ReplayFast.packedGroup 6 0x1e456082b7002205a4aec8b0f1606192c05a4023818202fc5828061001a0eec008880f2c822c3c0118ad7111222b48bc864b1b2e2b047668b0880470044118958504722b040118b0281830184059800c817f01840068857002102cea62801080c3018458280cf160210742e78011088a204c92280b303a63c2c060813a816701845828011019e2c04aa78aa90cba107456b815500f9028e24e80050e4101f69138813108a01f41a38f7e80c3004422980611602052c5879641017e2b5c33a91fb086e02cc5548b0300f20f0c56081450146461c312814307721e4c2d08aeb24ca26342ce822302da224a05fc14b00c22c0405f8b0f002203745608aa903a604046a3873503e652f2080d299262e004406e8ac10cba0eec3078933127220ac459810104da0c3418a879316062bfc575810907820d6a05fc0611602460c58183a30f660544499882b055a585405f41518022052c58789e300c22c0406e8ac11a8e1644a5e414b80c22c040088429029620e4581414b80c22c040598ad701c711440a340b38f660e8c22980110cde19d4560807915521de41be406180c22c3c05980cb155102ce0308b0f0812004405980e301ce2c0c217816b252a2b5a030c40900c1039e21981b881c702cc20488a110e65b2456b88dd00c22c3a059c60f075e2b040598b030f66055c07340cb84060042030c0cf160a0ebc00887990196198c03c8aa90c1e45dc56b931708a2053c8be947101c62c0c0bb8101123e45e46cb830d16122bfc29f8060820300443f0884302c5038e21987b30a52249c1b340cb819e2c1456080b323562c0c496866f1136032c56b40cf8022033c3548aa8819f00440678219161d033e1da860f019e00448f59227074e2b02067c0110f261e64a8f8b0e81672b0400883af01662aa430781212b7a482c5878ad7101e4ba43d7896b01cd02ce1d7801123062b5c21b91bf161e1984407862525d21a3c3d78963115e20ac2c982ac81330e9c913408f887607b2045c05f1c9209e472b407f8e420014930407d902650a2035c65d0c4616e42d385b72d1d0196080808a80c303f44fe4047862a089201ac0a102c9001601a8047000a02ca023c07d0e2e019401a86d70daa1b44369825f00c243f48ab9071008e50ec43b887f110620ec0358f430ade15c4164911f22aa0a4c9fd90aa80d743f412f806b0592447c14990ab0de61f92035cd6504be15b42b391551e2642ac1498d091d8a00aca4e817f228901860478065006a01f436987170daa1b5c030806b059a397a035c07f011e019401a807d00221b4c38b86d50dae018412f82931f823ecc03597212e3e21dc441823d01320d7489188911f0901fe01a80650dae023c12f877300fe221490d97211e2e15c4839407f811e019401a807d0022164438b86d30daa1b5c030877300fe15c407190730aa627fc0a88eee80ff00d436b871704be3cc478b819f2e4238bc43b829324e23c84039809900fe3d1a047c03500ca01f400887170da61b5436b80610d7e097c880905106660b1c10988770ee6220c87f808f0ae23ca2047d0e304be224400681810fca422c14980430951018612f856f0ada033c1498d090296159c2b6877322b241cc7658f451c2e00ac0309149011e05feb80817e819f097caa9814b019e1dcc85640cf833206d43768f13019e08fc9ba83611e8d06d68ac8f450f9208f48ad835f26ea3e6a0ccc88524365c843b9907282971dcc87f407f8d421a94953932100fd038e890819f1d95033e3768f1328323bd203ec71700ca00d400286d70daa1b4485b90d100fa0a4c741819f217e15b43b990d280fb1dcc869856d0ae2038a032c011260e00d60678011006a1a3438b86d50da21b4c7fe8065092601f40a5826f0ee603ac40187c904ed052e0328493002200d4344868d0da61b5438b814b100616042bd80750c8e279a0a5c29300fa019424986d10daa004401a868d03e2204c00286d30e2e4dec4498a0d13fe0124a11838f04c601e405d824080fb019424986a10e2e1b4436a80cf000a004401a868d0dae3e947fe86a504be42cc08682932e4241dc43b86f300e6220c938849f0486173c1ae87c3142101960678005002200d43468fc70da21b5400880350d1a07c436b80cf1f4a1a244098717000a1b4c12f8fd92002356c7f4804725ee0a9ca1d8f731dfa21fc41d807d00020664729829300c901f60c8861f00f24f748e68e5301ca3b5c7694065a5ee4f7403d861f133e4d9c1ab8262806b004440986d30da21c5c00286d70daa057c3458591006a0a4c03e80650376052c3ea8ff2829706543ea8fe280cb1b54008815f09061b4c36886d7000a0044409815f006a1c5c36a807d0d16164414981bb1fd6097c0da814b2282427c831914305ce01920ddc56f0ada159c9ee807b060259c44499341148a20320a5c7170da61b4436a86d7000a00440af803500fa0a4c409825f036a3ee40dd814b20cd06ee03986a10d4a5c8443b888324e24c3c953809900fe0d7498f9146836b200c2b8876f11260afc0da81bb2e0e428c3e490a483773cfc3e48f3c836b419c3e4906880fb0a4c03e90c5208642d483c8773218e15b42b890bb2e3e3c8a03ec1df062d00d638b80050daa01f4008815f0b221a2c4098717000a1b5436886a1006a3594160856d0366071c000806d025e4f440f041b3a442)))) (q (q (ReplayFast.packedGroup 6 0xbc107856702121cd4044805b02321fcc3a3874d069e02aa08cc13503420204390815b005e016c90087350112083c2b7816f02121ccc0d9902d038e08941848395086e0104186813e80b71a8c0a280b4805f05bc0d0815b01021cd44ab86db0112016c3518757028a1fdc396802e80b752d405e812d0db6016c22c87f7084a538412583d480b74f0c2ac94b5017a04b436d872100b617f408c81450fe60f541bd80aa805f4f0c00a94b5017a04b4017811307aa1264070402f805e4cea0b7c1090342056c0fe8081296a02f411b812d0ab21b6c4ab918303a607ec2b585bd02de08e60bc86a282df05bc22c842507a905be0b785fd06b205141ea41fb8db6156c0fd917d07521d5a11bc1d30ade06cc0fd917d07525ca20fec7210102233410741f58ade488492341a18002056c390808102c6395c80381a1005652d47a9415b920a042404081f51306056c32481fd03661ffc39941fd920a1c84040824482b707d44c180810162056c9828109103507d6058815b120a1c8404081c32aae01ec12241d785a24dfa04ed64b0b62200c04e419f861a2bb2081c17b04160142015d00700563f72057c0af200e17447f640af856605ec0ee8fea80c7109403180af27c200c2046c103011905460cf8eb68173444c16e802b1d39014e1868ad8803f03c405c80a70142054403280530b8206b400f41a59df63bfc0fe8f0081e305dc05c81a5014e026c0a8859b043e06b4132923303ae1c0c07841a582a2166c10f81ad29d902e60d280b883771be408040b982a2052c0bb859b13b6206c10f80b9015906960a8817713b64f5209cc7810efe44e2081c13902ce040a09cc1bb034a04e486d41bba1ce06548824103811a07340fe90d6803f066c0dd859b02a2040ca538265003e084a04fc10100f2027a0cbc59b043d01f603e8ad481c3052c07041138f4e063c0898222811b023487290d9035243ca046c08d2206065c892408d831a07d48874011811a0042118ccc7002108a6181801080d701ac0084227846e00420aec15d0021088e1138010843f419400842198516004206cc0d9002103c6078801080a7014c0084213850200420e2c1c500210846126801082d305a40084209922e0042101c27b002107ce47f80108037006c00840a9815200420f8c925002107b61f5801083c7154c00841e191520042048c091002107562e68010839f1a7400841cba60e0042014c029002106fe96a80108377224400841b9ae8200420daca870021066e8bd80108333495c0084181aa3e00420bfd567002105e668c801082ef4c9c008416d8eb200420b5d21100210586312801082a3187c008414b8cba00420a3c80f0021051640a8010826b204c00841338b260042090c59100210456349801082231a4400841098d160042083c689002103363438010812b198c00840878cbe0042041c9e3002101c60f7913880cb555400840138c460042004c009002210ac3318701257100268b580112402042406080130012094c03283d30106021c04a842b091e074400080cd0b72188c0908070819b00340a2821e812b0044215866322ca00440048095010e020c2cd8286812b004409a826a80270044215866322ca004400981d1085625a422788a90012092412382b10d8604443fc81072475004e0e8842b12d2002412380cd2332044491d4009a40204cc0089201001203041eb8263012a004c215848f03a225a40cd82f1031204546c19204828b04444b4409580220254900916b00020024060848f01b604860088189001a0f5c131868d05da3e4a04ac0110c46480400480c107ae098c009842b056245ac02d82f2802700449008013012a188c05840958022004c311884924020ac4b74844f05f1004e008801310924804816958f2dd1004e004801280cb019404a4109802210aca8240db8c320042004c0110856198c004916481ab04140304009ac32004400480db10d1002690080c107ba00442158663257203540e882b1088e0bec17c80090aee0e3c40185ab0d25040639080050e31037e20e835881bb1e64a5f9262819f473400a9360817306b414e40b582f2008a04cc3c902b501f621b81cf15fa2afc05c8aee80f31c8400291c880c302645718061164e01e459e80112a9e000420e94af1666054c32e807c80f302d40308b270896051c5a88079159a0c4c58480c3062a2bda05ac079159a0184593809915c62ccc1d18787001a02d40a68b50816b01e4566840d01322b8cad488ad0c96004203cc061164e0044ab58001084e198c0e8809915c602d4599883916a247ec0068619000d01860308b3d01322b8c00880cf159a01e400080b51666112c48b8b5123f605841a4800c819f004404c8ae300c22cf421b91bf16a20ebc4b188af1056203c067800102d20034baa8b3325d21ebc01482ac819f004440780df0451018600880610002030456695bd04322d42060d1eb0021026606e8b332b0a00340678b27018200040088323167a4b245a889cd159a0ed43cc860f013103760678b27018200041cd831b06462cf44e68acd0242004496494f916a1033e008832304222cf2060c32300c22cf205ac0b516a20304006800b23f60002060c0b516a2114c1ae801100f201b4000815303aa05843c988bb164d02d60088917089e0c82030c6a90021008e030800d017e2c140118aa90022) (q (ReplayFast.packedGroup 6 0x324a178461083e022c351802c80a3004c90e80db009616e42db841d01be59dcb3584010275012e2dc85b702c2004c028921d00960f741ed8271016901460e58d6f0a99012e0b0806b023a3f52021c30b031a07dc728403380261c82016c2950017002c0168e5903563ff2005c00b1fdd00b6005802d00660b3c040915103ba447a019c03300160b0404082c88073048400040338daa00cc01c8d65024201643d28000807300cc005802d28a23594390803903920a5c14f82db004500ce0b085b90daa359402b8019002a048406c8259033a00cc06d818b01ee0dd4115402d801600b41678eb51d3601e480e81bf0ba2003201cc543027900b60408ec48017002c0dd8477058a00e46b2802f005a159c2d58050805f0334042804302e206440174039801600e407c8ea88073002c0fb8ffc805b021c09095208017359400580390096021c090851f005a016c912807f0b4900b6090802c8097002c6b280550ace01d40e28d6500c648742b7856d1a12033c103804b00e101d600581bb21f501567ef80390016359402a81c51aca033c0a591310c9a07bc2d3913880ab487401c800b0aea15cc02a8d09019e44c410381ef227216dc2dc8071a0da3d048a690a7229e3d9c7899181042d015601c800b01b6015402dc0712261015690e936100aa0b6c011814103de08ba01cc00b1aca3a3475e86d5007212440a58015239a489406d8567022100e66b2851f28ce05640ae400b9aca002c74680391d6a059c754805b1d86018e2b385bc80b700e43e88eb48097159c2df4039807217b402585b900a3096406c404b807217946b2922280731c246b284e51a1239dc6b2921d0b72399c1038e3b029616dc2d394471d86193471382170ae621dc1478ec0801735940b9804b0016017c01c80511a12016c90e85b9029616dc2d381711eca064c0b9817b0926359484c8fa5226e0ad4a2382170dfe3cd443b9135110634f202dcd6509c9014600585ed0b72096201cc04b001605cc0bd91271aca159c2df87a4801705cc0bd870900a2449c02d8d0904e6427c2b781210ada3ce4000921d2282002c8318d3d110a222c90d80391076242476b82bf01d23baa02dc17b02e601448938d6502965bd2028cd6509ca0362025c709058605cc874808121f9010e09080d8807700ec75081cd1d7d00ee0ec817b22350076206853c802f005c008801c8067052c946401d85821dcc00e402b851a00ac105817b1fb5007605c82dd032a054200bc04321f200ec75d4011802e4f0c019801101020354a11801d25ee097200ec01700660044a1180d52786020400e807f1996040439086fb057e1ccc12f81450fe609bc02588852436016c14b821b021a04bc06c404b823e03ac198906f1d0d005e09a80330022020439a80d5002e3acc97b937500961cca00bc011010200cc06a8161002a005c028890501620aa436891c91996040437d82ab0e663f1c03187f704c64e9c4f640519fd20584729831903ba3f647fd82110b6e332c08086fb1f4a036c80082bf0dca3edc36694cf06ba37ba019c011010200cc03a890501aa01447b9407580660044040807519960aa203ac011010200cc03a858100fe0aa203ac0330022020403a8721003a0584058407580660044040939900ea1b740bf875280eb00cc008808100ea1fdc3998101055101d615f825f011a0044083807526ce244405d803301020aa4b48807f25c65a5c16b408d8022020406a80332732007436891c900fe040437d875304ee15ec3728e43023e1fcc323826f0c02016c006887711061ecc121405b8576562c7d240518632394c7ec85b91e9e064c06c403380660354399801101021be43818735009703bc38d8ffa80670404008808101aa00860b18ffa802302f4010810100221ccc10180ff05a100be08b81f48043016c0108001017a057c017825f0ade15b406282bf034a00cc055821f05c2012c2784033829619242cd96f7001a07a40288fb92016401c1058f13051a2214278921b006601344848fa680b702f41224021817a0234084802101361fcc02d85c2813702f404680210136042439a80890ad6016c326409b817a083c04681090ab61d4c36c95990b9206dc04e4021817a02342b6856f01361a8c39980208137026c05e81030119026e05e808d005e03c404d84b102f21cca046c0a5011a05dc03d84b103721cca05ec905296a02f436d93c302be00bc0bc86a30e6653843a99293025a4f0c00a8017120a52d405e81252d86156c08981190215044e05e91f12c32044a09fceb9227a077488a412d81c2084c9e881d308020fdca59901b25e90496a5a8905025904669168dfa8023040439987f30df2042404080110b85040e06287f301020424a5b81250e8e1d3410a81030022083a081c6f90102040c015c02b0519040e040810305190316040823880b7020412280118b3e00bc040807f19960404399964b0fe61fdc2e4801100ea016c0258a0680b70a640f182d680431cd404480212c96016a055c1090102570c9bf405b821202040eb402180420404017805b01e63424150405b82121cd404481b30102596a010c735011200bc08482d305aa087410d81e700b6159c0d98231004255cc0624021820202040798d09096202f44bc80210b620f242ce87c30155016e36e921d0102156c3a98125042900be390815b0102) (ReplayFast.packedGroup 6 0x41d40d1805d040a0c7437982851a61005601680050002055c3d9894f005a0014000831502ae1ecc30784330776005483a88a11136239448e805d007e0ab200ac201005a001400081570f66183c1dd806107da0c7418d801500ba238446f917911de2474bb685290fbe08843868324802b00b400280010f66183c1dd801503ca03b43c14015805a018401f8104800b006c8c1800523e200ca002c3a30036032c98b975d029e00343d9800500322cb447a889b123a052c05482ac800b006cbae800d0f664c5c0a783a3005a0184bb68313125a24cc0118315061a226c41583692a260ab411a80192532032c5888aef02ca03f405380050029006e0128453030a006c0138453030a006c0168061158a012c20488ad22f2365c02f401b804a0c4c0118035085a0a2400d814703c20feca948793007a0c3416b8b1302ea2c4201ec313004600d400d83fb085a07840128453234a011a01ac02d00c20c4c0118025006a2ba401e8053001a269c59c8941115a219450e811b00aa0c5457e4055879e086c16f8a1506ae5384399855108020712029c313004619bc59c8183008100f601a8041006a2cb45748963115a21940168061143a046c1d783130046114c0c2803d062a01f201ecb2d075e05840169619167206bc3c3800d033601440e2817725b6018c9a64035805a018418980230cb20094bb6893911660c544f2830d006a00f417789af16425864577403d861a2b644d78b10806b00d40c180c315d900d657891d31625009e186831315860c5401191d3157d00960168453030a03a4063806100aa01dc032805b081a196454a96a7062a0c341ca83a310d624e46cb8027006a460c0128052806b058456e8b1315e200d401e405b88a6061455e9183158e0e8c071805a80ef114c0c2805500ee00b4074831f084a0f0cadc92b52bee0394503810e80ef01dc21b8453030a01540638ac70746053402d4077886e00b4229818501d2015421280c700c2103432c8a952d4e0c5418683a310d624e46cb80771626078459c4077805a0614074938915fa586458f4055805a114c0c280e9018e018402a8077086e01fc54a830d07460ebc5909619162101fe03b8437005a114c0c280e9018e2b141d7805b00fe0a24563407f88a606140638077086e2b141d7805b03d6012c45591751b4e05a40064077818e114c0c280650196114c0c2802d00c2016c1d183af004e51cc562405b92f600b40308455152a22b44f88ad280ab114c0c280c700b60154032c02d01d2031c0308431086a10cc00d80270e7a4d0c0348abc804f009c574405f81962b4a02dc453030a10dc02ac315005a018455f947f15dd012e55e8963158900ce1868b12805b0194009805b0242036c01981bb005a012c272402d80aa00b2019c05f0065016e28f808703a6016c2f4931680b711440e9851f02c2021c01091b30896004c05181210a3e08642d584e50b52413c2ae80771a12016c15082a3078208ca03dc16303f2027c861405b82c2016a00ac015044d0116022809080f3036c070405582c20152039c14b05fd015e06d8268807b00f42ca40078296001a002c0051321014606d8196809f058409b404983320042023c047033e0892022c14b244206fa021c013032e12140a5836f2a9213b201fc6f300e606f201cc0430067058401c8077001a0144022804f2dd200cc06a90051f0e093a01cc14b00ee169c040800d1ade01243268045009e00e402b856904ce00fa03bc2450552020406940758102497a023c25f008d01be0998100806306c4018404d835a00c2021c56d0102010a024c0491cbd010e2878081019a159c2b68042809340640ee8ff6808720140c3871e807703fc0cc403183fe00ec00f816100ca00c4008807b27ae47343b8801f03be003201dc03b00f20584021403b82c200ec021c5ff01ae003201dc03102c20194114852309220584a7686df1f0a0264391403182c202da017c07900fe2012016c043037600b2015c13302d900660a58161033205840328161003200bc1e7806f0e4200ac0a581610286020c00c802f079e01bc1e181c10062088c2cd800d0c921c8424886a11f0a06cc057803a806359640a581150e42004401896c105b602d2018c6470c92166c3d388cd041e02d42de966c805f052c0b08115002200640a19185005e0284026804905be02d2017c161230a050c0e180770296045400882230b3616742cf8031005e17243d584f704aa0ca44c586e2805f192432385bd04fd00660b08143079a46140e180770032088c4ea859b0b3e52bc0c74019879a10740a18019014201340178fa920f61b8a038c14b033101ae009819880b30b6c02c403b807604fa02cc1410045014602880588087010c091405f80fe0752028c051035605cc7f6402d84ba00b417b405b81e6015439940599fd20ae47fd405580f63e740b5403990463dfa019d6e9039d00be2cd80db0296206c4ed80ac804300cc06d800d0042058400980b1047623340b18e5700aa35840178f770072017c0aa8ad480ab0bac12e402d84ba05cc1754021802600b4040805501aa1c8401040558026058c2d380130e423584911402d805a072a028ce5703523942016c013005a1534390804b82c63582016c16101b6012c06485b9002602c4028802d087e110c1ec8189012d00b600981610162012c2db8181243a))) (q (ReplayFast.packedGroup 5 0x2047fd400781aa44cc03a8038800b002401680050002001c006860f001e401c004802d000a0004003800d0c1e04e40b1877d0266449a007c02d000a0004003800d0c1e003c0b187770f02005c0148803026644a200bc029026644a489687c526fa44aa007c02d000a0004003800d0c1e401c004c15f00de00b40028001000e003430786ad0d421aac00486f90dea057c007801b002e04cc3904017826200b422e8297002e24ac02c401b805a0014000860f07763f22007c14b022a00b40a580488013057c00486ab0d421ab401680050002001c006860f000601840998163227e44e439e814706522ce2004c02d000a0004003800d0c1e057c0998163002244fa003c02d000a00040038d5d03e607e2003c00f0b36000c0168005000201840038b390e7a0024014813306de3d2c25088030b02010c1308946801f166c016800500020eec229807101aa058c0fc807b013e01cc8928df707ae015c1bd80448013058c0fc809f003644fa001c02d000a0004007800d0006036c2cd8009016600ec00dc02d02c607e4008809f227100560a380b2801300241898022801300b400480050002018423c80152eda24e418688b304da01a200ac00903a6003c006859b0296000c219802d000a00040308ad30cb256041368b2d115a006c46b80512e7e11dc28c853700860412004c00f001a036c0a58003005a001400083bb00c20c4c011800912f64f9c08888ad0b0a219446b91792eda2ba45698153003a196450e8637023614dc23b8050801300b4007800d03a201e4002800100c20024bb6893911665d22004c42b062a010457e8e010011000e01680610e82008c39a8015004a051c0014025805a01843a080230e7a10cc0028001165a09d456980090081005639a812b0029006e0168005000200940304015802a00b4030874100461cf439a800f001a0014000801b004b046c0a48ad3092e09b200dc7bb033601443b0822c802b00b4030873d0e6a003c0068433000a00041dd812b2d06346c569826d152a22b40638865143a046c0cd87ab005a01843a080230e6a03d4255400f861a00b4002800102ae1ecc30784330776018418a8313003600541f08409081a41d444e88a11136235c472885f123a01740d38127055a1f7c01b80670f02024c41b91e310822144b8681290a76003c06840158f6600b400280010c1e10cc1dd8061002a18dc31c863b0c7a146c0be88e111ce237c8bc88a3123a5db407390750a521f7c110831d0e1a5cac1924015805a0014000801b0f66183c21983bb002a1ddc07d401b862a00b4002800102ae1ecc30784330776018439d87390efa1f7c48e889b11be) (q (ReplayFast.packedGroup 3 0x5d545974005800a00ac016806100062d0c39e81f903be2ac40068089003e01e4005400580062d0c01680610e7a00145588161000e058c00480110032002c89c91c5006201340274009805e44fa003c003000a07fc55840058322000c5a1802d00c200145648dcb126620ac49691750e7a00ac06a816304fa1d7c00387df0f5e49046fd937b165e2b7c58a82e9011d001e0b1802d00da112c28780a30022404a002c003012a00b40c28001000a01845a1873d1a362c8c09780dd00d6058a002c603033207e2001c31300460c3400280210026000c00381010dee1bd467e92411625001e002801302c600b406a80db000e) (ReplayFast.packedGroup 2 0x40608473026a00b400180bf297a1a8c0f6802d01d2018477683070ff5000e0da8001800a032c0028147000600a40a681f1162a00b400081f9025e00540068003029a2c8c0a3802d00c2001c564865903b60c1c56f820d1609001e001814d164623741048adf0896)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38559 : (runProg 6 (evenMask 217) (s38559,get4 s38559 0) p38559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h56 h60 h64 h72 h80 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38559 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3209 u125 125),(R (R Z7465 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4247,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),Z5222,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2241 u111 111),Z6646,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨(R u65 Z127 65),Z3496,Z7589,(R u65 Z127 65)⟩,⟨(R u24 Z1006 24),Z4548,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u106 Z1749 106),Z5510,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6831,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z3763,(R Z7767 u64 64),(R u103 Z342 103)⟩,⟨(R Z1199 u88 88),(R (R Z4800 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1859,Z6082,Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z557,(R (R Z4031 u8 8) u72 72),Z557,Z557⟩,⟨Z1402,Z4968,Z1402,Z1402⟩,⟨(R (R u103 Z2028 103) u111 111),Z6386,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7307,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3323,(R (R Z7483 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z923,Z4322,Z923,Z923⟩,⟨(R u93 Z1529 93),Z5271,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2277,Z6734,Z2277,Z2277⟩⟩,⟨⟨Z181,Z3578,Z7614,Z181⟩,⟨(R Z1038 u88 88),Z4703,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z1796 103),Z5575,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2506 113),Z6854,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z471,Z3860,(R Z7793 u64 64),Z471⟩,⟨(R u93 Z1286 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z1905 109),Z6154,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7106 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z580,Z4079,Z580,Z580⟩,⟨Z1419,Z5062,Z1419,Z1419⟩,⟨(R u109 Z2121 109),Z6502,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,(R (R Z7401 u16 16) u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,Z7513,(R u1 Z42 1)⟩,⟨Z959,Z4380,Z959,Z959⟩,⟨(R u93 Z1581 93),Z5341,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2314 109),Z6766,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,Z7710,(R u65 Z232 65)⟩,⟨(R u24 Z1096 24),(R (R Z4753 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1825,Z5777,Z1825,Z1825⟩,⟨(R u49 Z2525 49),Z6874,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z3976 u8 8) u72 72),Z7823,(R u106 Z500 106)⟩,⟨Z1335,(R (R Z4854 u8 8) u72 72),Z1335,Z1335⟩,⟨Z1950,Z6254,Z1950,Z1950⟩,⟨(R u56 Z2750 56),Z7158,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z613 u80 80),Z4136,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1441,Z5103,Z1441,Z1441⟩,⟨(R u106 Z2182 106),Z6562,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3045,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3439,Z7546,(R u1 Z89 1)⟩,⟨(R u24 Z990 24),Z4471,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5388,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2358 109),Z6793,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z293,Z3718,Z7738,Z293⟩,⟨(R Z1147 u88 88),(R (R Z4774 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1843,Z6014,Z1843,Z1843⟩,⟨(R u113 Z2557 113),Z6952,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z533,(R (R Z4001 u8 8) u72 72),Z533,Z533⟩,⟨Z1369,Z4927,Z1369,Z1369⟩,⟨Z1974,(R (R Z6326 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u56 Z2791 56),Z7257,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z718 u80 80),Z4193,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1469 29),Z5181,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2213,Z6595,Z2213,Z2213⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7449 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7469 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4262,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),Z5226,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2249,Z6658,Z2249,Z2249⟩⟩,⟨⟨Z139,Z3503,Z7595,Z139⟩,⟨Z1017,Z4571,Z1017,Z1017⟩,⟨(R u106 Z1755 106),Z5523,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2473,Z6841,Z2473,Z2473⟩⟩,⟨⟨(R u103 Z346 103),Z3774,Z7772,(R u103 Z346 103)⟩,⟨(R u24 Z1206 24),(R (R Z4804 u8 8) u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1863,(R Z6098 u64 64),Z1863,Z1863⟩,⟨Z2628,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z561,(R (R Z4044 u8 8) u72 72),Z561,Z561⟩,⟨Z1407,Z4991,Z1407,Z1407⟩,⟨(R u56 Z2042 56),Z6406,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2928 113),Z7318,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3331,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨Z929,Z4331,Z929,Z929⟩,⟨(R u93 Z1533 93),Z5301,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2286,Z6744,Z2286,Z2286⟩⟩,⟨⟨(R Z188 u72 72),Z3613,Z7623,(R Z188 u72 72)⟩,⟨(R u29 Z1044 29),(R (R Z4736 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1800,Z5599,Z1800,Z1800⟩,⟨(R u113 Z2510 113),Z6858,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3866,Z7799,(R Z484 u42 42)⟩,⟨(R u93 Z1299 93),(R (R Z4832 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z1917 109),(R (R Z6174 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),(R Z7136 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z589,Z4099,Z589,Z589⟩,⟨(R u60 Z1423 60),Z5076,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2165 106),(R Z6530 u64 64),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u106 Z2991 106),(R (R Z7405 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3384,(R Z7521 u64 64),(R u65 Z62 65)⟩,⟨Z968,Z4399,Z968,Z968⟩,⟨(R u93 Z1591 93),Z5352,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2324 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z255,Z3649,Z7715,Z255⟩,⟨(R u24 Z1111 24),(R (R Z4757 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1829,Z5958,Z1829,Z1829⟩,⟨(R u49 Z2529 49),Z6879,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z3983 u8 8) u72 72),(R Z7829 u64 64),(R u106 Z504 106)⟩,⟨Z1347,(R (R Z4863 u8 8) u72 72),Z1347,Z1347⟩,⟨Z1956,Z6270,Z1956,Z1956⟩,⟨Z2770,(R (R Z7173 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R Z617 u80 80),Z4147,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1447,Z5113,Z1447,Z1447⟩,⟨(R u106 Z2186 106),(R Z6567 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u60 Z3056 60),(R (R Z7437 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3456,Z7550,(R u1 Z99 1)⟩,⟨(R u24 Z994 24),Z4495,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5425,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6802,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3726,Z7743,(R Z297 u72 72)⟩,⟨(R u24 Z1158 24),(R (R Z4782 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1847,Z6030,Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z7011,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z542,(R (R Z4007 u8 8) u72 72),Z542,Z542⟩,⟨Z1384,Z4937,Z1384,Z1384⟩,⟨(R u103 Z2006 103),(R (R Z6338 u16 16) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2829 103),(R Z7291 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z722,Z4199,Z722,Z722⟩,⟨(R u29 Z1475 29),Z5198,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2219,Z6603,Z2219,Z2219⟩,⟨(R Z3179 u64 64),(R (R Z7453 u16 16) u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3294 127),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z16 1)⟩,⟨Z904,Z4273,Z904,Z904⟩,⟨(R u29 Z1505 29),Z5238,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2259 60),Z6674,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R Z163 u8 8),Z3546,Z7600,(R Z163 u8 8)⟩,⟨Z1024,Z4603,Z1024,Z1024⟩,⟨Z1761,Z5533,Z1761,Z1761⟩,⟨(R (R Z2483 u80 80) u111 111),Z6845,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,Z7777,(R u65 Z440 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z4813 u8 8) u72 72),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z1867,Z6118,Z1867,Z1867⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7089,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z565,Z4059,Z565,Z565⟩,⟨Z1411,Z5006,Z1411,Z1411⟩,⟨(R u103 Z2058 103),Z6422,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2942 u125 125),Z7351,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3339,Z7492,(R u65 Z34 65)⟩,⟨Z933,Z4348,Z933,Z933⟩,⟨Z1553,Z5317,Z1553,Z1553⟩,⟨(R u45 Z2299 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3618,Z7688,(R Z192 u72 72)⟩,⟨(R u93 Z1070 93),(R (R Z4740 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1815,Z5623,Z1815,Z1815⟩,⟨(R u113 Z2514 113),(R Z6862 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3875,Z7803,(R u106 Z489 106)⟩,⟨Z1321,(R (R Z4839 u8 8) u72 72),Z1321,Z1321⟩,⟨Z1937,Z6194,Z1937,Z1937⟩,⟨(R u113 Z2720 113),(R Z7144 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z599,Z4115,Z599,Z599⟩,⟨Z1427,Z5088,Z1427,Z1427⟩,⟨(R u106 Z2172 106),Z6542,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u60 Z3007 60),(R (R Z7409 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3413,(R Z7530 u64 64),(R u65 Z66 65)⟩,⟨Z972,Z4423,Z972,Z972⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5364,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2331 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z268 u8 8),Z3656,(R Z7726 u64 64),(R Z268 u8 8)⟩,⟨Z1138,(R (R Z4763 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1833,Z5978,Z1833,Z1833⟩,⟨(R u113 Z2549 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z513,(R (R Z3989 u8 8) u72 72),(R Z7836 u64 64),Z513⟩,⟨Z1354,(R (R Z4874 u8 8) u72 72),Z1354,Z1354⟩,⟨Z1963,(R (R Z6306 u16 16) u80 80),Z1963,Z1963⟩,⟨Z2780,(R (R Z7195 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4155,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1456,Z5136,Z1456,Z1456⟩,⟨Z2197,Z6575,Z2197,Z2197⟩,⟨(R u60 Z3066 60),(R (R Z7441 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3463,(R Z7560 u64 64),(R u1 Z103 1)⟩,⟨Z998,Z4516,Z998,Z998⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5443,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2383 45),Z6809,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z314,Z3739,(R Z7747 u64 64),Z314⟩,⟨Z1190,(R (R Z4787 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1851,Z6046,Z1851,Z1851⟩,⟨(R u49 Z2590 49),Z7058,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z546,(R (R Z4012 u8 8) u72 72),Z546,Z546⟩,⟨Z1390,Z4942,Z1390,Z1390⟩,⟨(R u103 Z2013 103),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u56 Z2841 56),(R (R Z7298 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z747 u16 16),Z4208,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1484 93),Z5208,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2229,Z6618,Z2229,Z2229⟩,⟨Z3183,(R (R Z7457 u16 16) u80 80),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨Z908,Z4315,Z908,Z908⟩,⟨(R u29 Z1509 29),Z5259,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u106 Z2269 106),Z6723,(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨(R Z167 u8 8),Z3566,Z7607,(R Z167 u8 8)⟩,⟨Z1031,Z4616,Z1031,Z1031⟩,⟨(R Z1787 u39 39),Z5545,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2490 49),Z6850,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z455,Z3842,Z7782,Z455⟩,⟨Z1254,(R (R Z4817 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1871,Z6138,Z1871,Z1871⟩,⟨(R (R Z2675 u120 120) u124 124),Z7097,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z573,Z4068,Z573,Z573⟩,⟨Z1415,Z5027,Z1415,Z1415⟩,⟨Z2083,Z6438,Z2083,Z2083⟩,⟨(R u60 Z2959 60),Z7372,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3353,Z7498,(R u1 Z38 1)⟩,⟨Z953,Z4364,Z953,Z953⟩,⟨(R u29 Z1564 29),Z5328,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2306 45),Z6756,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3633,Z7697,(R u1 Z200 1)⟩,⟨(R u93 Z1083 93),(R (R Z4746 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,Z5678,Z1821,Z1821⟩,⟨(R u113 Z2518 113),Z6867,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z496,Z3879,Z7818,Z496⟩,⟨Z1328,(R (R Z4847 u8 8) u72 72),Z1328,Z1328⟩,⟨Z1946,Z6218,Z1946,Z1946⟩,⟨(R u56 Z2737 56),Z7153,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z606,Z4126,Z606,Z606⟩,⟨(R u60 Z1431 60),Z5092,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u106 Z2177 106),Z6550,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3041,(R (R Z7416 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3427,Z7535,(R u65 Z70 65)⟩,⟨Z985,Z4451,Z985,Z985⟩,⟨Z1645,Z5376,Z1645,Z1645⟩,⟨(R u45 Z2338 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z283,Z3675,Z7734,Z283⟩,⟨(R Z1143 u88 88),(R (R Z4770 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1837,Z5998,Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z524,(R (R Z3994 u8 8) u72 72),(R Z7850 u64 64),Z524⟩,⟨Z1358,Z4904,Z1358,Z1358⟩,⟨Z1968,(R (R Z6315 u16 16) u80 80),Z1968,Z1968⟩,⟨(R Z2784 u120 120),(R (R Z7200 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z692 u16 16),Z4182,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1463 u124 124),Z5148,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2209,Z6586,Z2209,Z2209⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7445 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,Z7581,(R u65 Z117 65)⟩,⟨(R u24 Z1002 24),Z4531,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1734 u42 42),Z5464,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2440,Z6815,Z2440,Z2440⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3759,(R Z7753 u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1195 u88 88),(R (R Z4793 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1855,Z6066,Z1855,Z1855⟩,⟨(R u113 Z2604 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z551,(R (R Z4025 u8 8) u72 72),Z551,Z551⟩,⟨Z1395,Z4955,Z1395,Z1395⟩,⟨(R u103 Z2022 103),Z6366,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z7302 u16 16) u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4219,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1489 93),Z5212,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2236 u111 111),Z6631,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3205 u125 125),(R (R Z7461 u16 16) u80 80),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3242 127),(R (R Z7466 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4248,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1496 93),Z5223,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2242,Z6647,Z2242,Z2242⟩⟩,⟨⟨(R u65 Z128 65),Z3498,Z7590,(R u65 Z128 65)⟩,⟨(R u24 Z1007 24),Z4556,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1751,Z5512,Z1751,Z1751⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6838 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z343,Z3764,Z7769,Z343⟩,⟨Z1200,(R (R Z4801 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1860,Z6086,Z1860,Z1860⟩,⟨(R u113 Z2615 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z558,(R (R Z4032 u8 8) u72 72),Z558,Z558⟩,⟨Z1403,Z4977,Z1403,Z1403⟩,⟨(R (R u103 Z2029 103) u111 111),Z6390,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7309,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3325,(R (R Z7484 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z924,Z4323,Z924,Z924⟩,⟨(R u93 Z1530 93),Z5275,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u106 Z2279 106),Z6739,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z182,Z3579,Z7615,Z182⟩,⟨(R Z1040 u88 88),(R (R Z4733 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u103 Z1797 103),Z5587,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2507 113),(R Z6855 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z476,Z3861,(R Z7796 u64 64),Z476⟩,⟨(R u93 Z1287 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z1906 109),Z6158,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7121,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z581,Z4083,Z581,Z581⟩,⟨(R u60 Z1420 60),Z5064,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2122 109),Z6510,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2982 106),(R (R Z7402 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,Z7515,(R u1 Z43 1)⟩,⟨Z960,Z4384,Z960,Z960⟩,⟨(R u93 Z1582 93),Z5342,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2315 109),Z6770,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3642,Z7712,(R u65 Z233 65)⟩,⟨Z1101,(R (R Z4754 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1826,Z5805,Z1826,Z1826⟩,⟨(R u49 Z2526 49),Z6875,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z3978 u8 8) u72 72),Z7824,(R u106 Z501 106)⟩,⟨Z1336,(R (R Z4857 u8 8) u72 72),Z1336,Z1336⟩,⟨Z1951,Z6258,Z1951,Z1951⟩,⟨Z2754,(R Z7166 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z614 u80 80),Z4138,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1442,Z5104,Z1442,Z1442⟩,⟨(R u106 Z2183 106),Z6563,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z3049 u124 124),(R (R Z7434 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3451,Z7547,(R u1 Z90 1)⟩,⟨Z991,Z4476,Z991,Z991⟩,⟨(R (R Z1657 u80 80) u88 88),Z5418,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2359 109),Z6797,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3719,(R Z7740 u64 64),(R Z294 u72 72)⟩,⟨Z1148,(R (R Z4775 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1844,Z6018,Z1844,Z1844⟩,⟨(R u113 Z2558 113),Z6956,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z536,(R (R Z4003 u8 8) u72 72),Z536,Z536⟩,⟨Z1380,Z4928,Z1380,Z1380⟩,⟨Z1975,(R (R Z6327 u16 16) u80 80),Z1975,Z1975⟩,⟨(R (R Z2813 u39 39) u63 63),Z7260,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R Z719 u80 80),Z4194,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1471 29),Z5193,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2214,(R Z6598 u64 64),Z2214,Z2214⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7450 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7470 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4263,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),Z5229,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2250 60),Z6662,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z141,Z3505,(R Z7596 u64 64),Z141⟩,⟨Z1018,Z4583,Z1018,Z1018⟩,⟨(R u106 Z1756 106),Z5526,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2475,Z6842,Z2475,Z2475⟩⟩,⟨⟨(R Z347 u72 72),Z3801,Z7773,(R Z347 u72 72)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z4807 u8 8) u72 72),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1864,Z6106,Z1864,Z1864⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7084,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z562,Z4051,Z562,Z562⟩,⟨Z1408,Z4993,Z1408,Z1408⟩,⟨(R u56 Z2044 56),Z6410,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2933 113),Z7323,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3333,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨Z930,Z4334,Z930,Z930⟩,⟨(R u93 Z1534 93),Z5313,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2293 u124 124),Z6745,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R Z189 u72 72),Z3614,(R Z7626 u64 64),(R Z189 u72 72)⟩,⟨(R u29 Z1056 29),(R (R Z4737 u8 8) u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z1808 103),Z5603,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2511 113),Z6859,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z485 u42 42),Z3868,Z7800,(R Z485 u42 42)⟩,⟨Z1304,(R (R Z4833 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1924,Z6178,Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z7137,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4100,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1424,Z5078,Z1424,Z1424⟩,⟨(R u106 Z2166 106),Z6534,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2992 106),(R (R Z7406 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3385,Z7522,(R u65 Z63 65)⟩,⟨Z969,Z4400,Z969,Z969⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5353,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2326 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z256,Z3651,Z7716,Z256⟩,⟨Z1114,(R (R Z4758 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1830,Z5966,Z1830,Z1830⟩,⟨(R u49 Z2530 49),(R Z6880 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z3984 u8 8) u72 72),Z7830,(R u106 Z505 106)⟩,⟨Z1348,(R (R Z4866 u8 8) u72 72),Z1348,Z1348⟩,⟨Z1957,Z6278,Z1957,Z1957⟩,⟨Z2777,(R (R Z7188 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,⟨Z1450,Z5118,Z1450,Z1450⟩,⟨(R u106 Z2187 106),Z6570,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u60 Z3060 60),(R (R Z7438 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3458,(R Z7551 u64 64),(R u1 Z100 1)⟩,⟨(R u24 Z995 24),Z4507,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5429,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2363 109),Z6803,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z298,Z3733,Z7744,Z298⟩,⟨Z1167,(R (R Z4784 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1848,Z6034,Z1848,Z1848⟩,⟨(R u49 Z2587 49),Z7017,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z543,(R (R Z4008 u8 8) u72 72),Z543,Z543⟩,⟨Z1385,Z4939,Z1385,Z1385⟩,⟨(R u103 Z2007 103),(R (R Z6339 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R Z7293 u16 16) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z724,Z4200,Z724,Z724⟩,⟨(R u29 Z1476 29),Z5199,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2223,Z6606,Z2223,Z2223⟩,⟨(R Z3180 u64 64),(R (R Z7454 u16 16) u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3300 127),(R (R Z7474 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z905,Z4280,Z905,Z905⟩,⟨(R u29 Z1506 29),Z5248,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u60 Z2261 60),Z6690,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R Z164 u8 8),Z3547,Z7601,(R Z164 u8 8)⟩,⟨Z1025,Z4604,Z1025,Z1025⟩,⟨Z1765,Z5536,Z1765,Z1765⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z6847 u64 64),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z441 65),Z3828,Z7778,(R u65 Z441 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z4814 u8 8) u72 72),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1868,Z6126,Z1868,Z1868⟩,⟨(R u56 Z2647 56),Z7092,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z567,Z4062,Z567,Z567⟩,⟨Z1412,Z5010,Z1412,Z1412⟩,⟨(R u103 Z2061 103),Z6426,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2946,(R Z7352 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z35,Z3341,Z7494,Z35⟩,⟨Z934,Z4361,Z934,Z934⟩,⟨(R u29 Z1554 29),Z5318,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2300 45),Z6750,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3619,Z7689,(R Z193 u72 72)⟩,⟨(R u93 Z1076 93),(R (R Z4741 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1818,Z5657,Z1818,Z1818⟩,⟨(R u113 Z2515 113),Z6863,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z491,Z3876,(R Z7807 u64 64),Z491⟩,⟨Z1322,(R (R Z4840 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1940,Z6198,Z1940,Z1940⟩,⟨(R Z2731 u125 125),Z7145,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z600,Z4116,Z600,Z600⟩,⟨(R u60 Z1428 60),Z5089,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2174 106),Z6543,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u60 Z3009 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3417,Z7532,(R u65 Z67 65)⟩,⟨Z979,Z4427,Z979,Z979⟩,⟨Z1606,Z5367,Z1606,Z1606⟩,⟨(R u45 Z2332 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3660,(R Z7729 u64 64),(R Z270 u8 8)⟩,⟨Z1139,(R (R Z4766 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1834,Z5986,Z1834,Z1834⟩,⟨(R u113 Z2550 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z518,(R (R Z3990 u8 8) u72 72),Z7840,Z518⟩,⟨Z1355,(R (R Z4889 u8 8) u72 72),Z1355,Z1355⟩,⟨Z1964,(R (R Z6310 u16 16) u80 80),Z1964,Z1964⟩,⟨(R Z2781 u120 120),(R (R Z7196 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4156,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1460,Z5139,Z1460,Z1460⟩,⟨Z2198,Z6578,Z2198,Z2198⟩,⟨(R u60 Z3067 60),(R (R Z7442 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R Z7563 u64 64),(R u1 Z104 1)⟩,⟨Z999,Z4519,Z999,Z999⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5455,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2386 45),Z6810,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z317,Z3741,Z7748,Z317⟩,⟨Z1191,(R (R Z4788 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1852,Z6050,Z1852,Z1852⟩,⟨(R u49 Z2591 49),Z7059,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z547,(R (R Z4013 u8 8) u72 72),Z547,Z547⟩,⟨Z1391,Z4943,Z1391,Z1391⟩,⟨(R u103 Z2015 103),Z6350,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7299 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z748 u16 16),Z4211,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1485 93),Z5209,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2230,Z6622,Z2230,Z2230⟩,⟨Z3195,(R (R Z7458 u16 16) u80 80),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R (R Z7480 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z920,Z4316,Z920,Z920⟩,⟨(R u29 Z1510 29),Z5262,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u106 Z2270 106),Z6726,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z175,Z3572,Z7608,Z175⟩,⟨Z1035,Z4675,Z1035,Z1035⟩,⟨(R Z1788 u39 39),Z5549,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2497 49),Z6851,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z459,Z3854,Z7785,Z459⟩,⟨(R u29 Z1255 29),(R (R Z4820 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z1879 45),Z6142,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7098,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z574,Z4070,Z574,Z574⟩,⟨Z1416,Z5045,Z1416,Z1416⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6442,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z2961 60),(R Z7394 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3357,Z7499,(R u1 Z39 1)⟩,⟨Z954,Z4371,Z954,Z954⟩,⟨(R u29 Z1565 29),Z5334,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2309 45),Z6759,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,Z7698,(R u65 Z221 65)⟩,⟨(R u93 Z1088 93),(R (R Z4749 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1822,Z5719,Z1822,Z1822⟩,⟨(R u113 Z2519 113),(R Z6868 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z497,Z3881,Z7820,Z497⟩,⟨Z1329,(R (R Z4849 u8 8) u72 72),Z1329,Z1329⟩,⟨Z1947,(R (R Z6234 u16 16) u80 80),Z1947,Z1947⟩,⟨(R u56 Z2746 56),Z7154,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z607,Z4130,Z607,Z607⟩,⟨(R u60 Z1432 60),Z5093,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u106 Z2178 106),Z6554,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u127 Z3042 127),(R (R Z7417 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3432,Z7536,(R u65 Z71 65)⟩,⟨Z986,Z4462,Z986,Z986⟩,⟨(R (R Z1653 u80 80) u88 88),Z5377,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2339 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z290,Z3677,Z7735,Z290⟩,⟨(R Z1144 u88 88),(R (R Z4771 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1838,Z6002,Z1838,Z1838⟩,⟨(R u113 Z2554 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z525,(R (R Z3995 u8 8) u72 72),(R Z7851 u64 64),Z525⟩,⟨Z1359,Z4912,Z1359,Z1359⟩,⟨Z1969,(R (R Z6318 u16 16) u80 80),Z1969,Z1969⟩,⟨Z2785,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2785,Z2785⟩⟩,⟨⟨(R Z693 u16 16),Z4183,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1464 u124 124),Z5155,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2210,Z6587,Z2210,Z2210⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7446 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,Z7582,(R u65 Z118 65)⟩,⟨Z1003,Z4535,Z1003,Z1003⟩,⟨Z1735,Z5475,Z1735,Z1735⟩,⟨Z2446,(R Z6817 u64 64),Z2446,Z2446⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3760,Z7754,(R (R Z325 u8 8) u39 39)⟩,⟨(R Z1196 u88 88),(R (R Z4794 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1856,Z6070,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z554,(R (R Z4027 u8 8) u72 72),Z554,Z554⟩,⟨Z1396,Z4957,Z1396,Z1396⟩,⟨(R (R u103 Z2024 103) u111 111),Z6374,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u56 Z2852 56),(R (R Z7303 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4231,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1490 93),Z5213,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2237 u111 111),Z6638,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3206 u125 125),(R (R Z7462 u16 16) u80 80),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4254,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5224,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2247,(R Z6651 u64 64),Z2247,Z2247⟩⟩,⟨⟨(R u65 Z129 65),Z3500,Z7592,(R u65 Z129 65)⟩,⟨(R u24 Z1008 24),Z4567,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u106 Z1752 106),Z5519,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6839,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z344 103),Z3765,Z7770,(R u103 Z344 103)⟩,⟨(R u24 Z1203 24),(R (R Z4802 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1861,Z6090,Z1861,Z1861⟩,⟨(R u113 Z2616 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z559,(R (R Z4041 u8 8) u72 72),Z559,Z559⟩,⟨Z1404,Z4979,Z1404,Z1404⟩,⟨Z2030,Z6394,Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z7311,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3327,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨Z926,Z4324,Z926,Z926⟩,⟨(R u93 Z1531 93),Z5279,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u106 Z2281 106),Z6741,(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z183,Z3589,Z7616,Z183⟩,⟨(R Z1041 u88 88),(R (R Z4734 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 Z1798 103),Z5588,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2508 113),Z6856,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z482 u42 42),Z3862,Z7797,(R Z482 u42 42)⟩,⟨(R u93 Z1292 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6162,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2681,(R Z7127 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z585,Z4087,Z585,Z585⟩,⟨Z1421,Z5067,Z1421,Z1421⟩,⟨(R u109 Z2128 109),Z6518,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u106 Z2989 106),(R (R Z7403 u16 16) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3378,Z7516,(R u1 Z44 1)⟩,⟨Z962,Z4386,Z962,Z962⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5343,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2317 109),Z6772,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z244,Z3644,Z7713,Z244⟩,⟨(R u24 Z1107 24),(R (R Z4755 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1827,Z5875,Z1827,Z1827⟩,⟨(R u49 Z2527 49),(R Z6877 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z502,(R (R Z3979 u8 8) u72 72),(R Z7826 u64 64),Z502⟩,⟨Z1344,(R (R Z4859 u8 8) u72 72),Z1344,Z1344⟩,⟨Z1953,Z6262,Z1953,Z1953⟩,⟨Z2768,(R Z7169 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z615,Z4140,Z615,Z615⟩,⟨Z1444,Z5106,Z1444,Z1444⟩,⟨(R u106 Z2184 106),(R Z6565 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z3054 60),(R (R Z7435 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,Z7548,(R u1 Z91 1)⟩,⟨Z992,Z4479,Z992,Z992⟩,⟨(R (R Z1658 u80 80) u88 88),Z5419,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6799,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3722,Z7741,(R Z295 u72 72)⟩,⟨(R u24 Z1154 24),(R (R Z4778 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1845,Z6022,Z1845,Z1845⟩,⟨Z2575,(R Z7000 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z539,(R (R Z4005 u8 8) u72 72),Z539,Z539⟩,⟨Z1382,Z4931,Z1382,Z1382⟩,⟨Z1976,(R (R Z6330 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7267,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4195,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1472 29),Z5194,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2217,(R Z6599 u64 64),Z2217,Z2217⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7451 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7471 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4265,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1503 29),Z5233,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2251,Z6666,Z2251,Z2251⟩⟩,⟨⟨Z161,Z3506,Z7597,Z161⟩,⟨Z1019,Z4584,Z1019,Z1019⟩,⟨Z1757,Z5527,Z1757,Z1757⟩,⟨Z2478,Z6843,Z2478,Z2478⟩⟩,⟨⟨(R u1 Z408 1),Z3803,Z7774,(R u1 Z408 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4808 u8 8) u72 72),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1865,(R (R Z6110 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7086,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z563,Z4052,Z563,Z563⟩,⟨Z1409,Z5000,Z1409,Z1409⟩,⟨(R u56 Z2047 56),Z6414,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2934 113),Z7344,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3335,Z7490,(R u65 Z31 65)⟩,⟨Z931,Z4336,Z931,Z931⟩,⟨(R u93 Z1535 93),Z5314,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2297 45),Z6746,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3615,(R Z7629 u64 64),(R Z190 u72 72)⟩,⟨(R u29 Z1057 29),(R (R Z4738 u8 8) u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z1809 103),Z5608,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2512 113),Z6860,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z486,Z3873,Z7801,Z486⟩,⟨Z1307,(R (R Z4836 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1928,Z6182,Z1928,Z1928⟩,⟨(R u113 Z2714 113),Z7138,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z593,Z4103,Z593,Z593⟩,⟨Z1425,Z5079,Z1425,Z1425⟩,⟨(R u106 Z2170 106),Z6535,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2994 u124 124),(R (R Z7407 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3388,Z7524,(R u65 Z64 65)⟩,⟨Z970,Z4415,Z970,Z970⟩,⟨(R u93 Z1593 93),Z5357,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z6782 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z264,Z3653,Z7720,Z264⟩,⟨Z1127,(R (R Z4759 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1831,(R (R Z5970 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u49 Z2531 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z506,(R (R Z3986 u8 8) u72 72),Z7833,Z506⟩,⟨Z1349,(R (R Z4870 u8 8) u72 72),Z1349,Z1349⟩,⟨Z1961,(R (R Z6294 u16 16) u80 80),Z1961,Z1961⟩,⟨Z2778,(R (R Z7191 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4151,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1451,Z5127,Z1451,Z1451⟩,⟨(R u106 Z2188 106),Z6571,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u60 Z3061 60),(R (R Z7439 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,Z7552,(R u1 Z101 1)⟩,⟨(R u24 Z996 24),Z4508,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5434,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2364 109),(R Z6805 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3735,Z7745,(R Z299 u72 72)⟩,⟨Z1186,(R (R Z4785 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1849,Z6038,Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R Z7030 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z544,(R (R Z4010 u8 8) u72 72),Z544,Z544⟩,⟨Z1388,Z4940,Z1388,Z1388⟩,⟨(R u103 Z2009 103),(R (R Z6342 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u127 Z2831 127),(R (R Z7296 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z745 u16 16),Z4203,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1477 29),Z5202,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2224,Z6610,Z2224,Z2224⟩,⟨(R Z3181 u64 64),(R (R Z7455 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3306,(R (R Z7476 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z906,Z4306,Z906,Z906⟩,⟨(R u29 Z1507 29),Z5249,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2262 60),Z6694,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z165,Z3563,(R Z7604 u64 64),Z165⟩,⟨Z1029,Z4614,Z1029,Z1029⟩,⟨Z1773,Z5540,Z1773,Z1773⟩,⟨(R (R Z2485 u80 80) u111 111),Z6848,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z446 65),Z3829,Z7780,(R u65 Z446 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z4815 u8 8) u72 72),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1869,Z6130,Z1869,Z1869⟩,⟨Z2664,Z7093,Z2664,Z2664⟩⟩,⟨⟨Z568,Z4063,Z568,Z568⟩,⟨Z1413,Z5015,Z1413,Z1413⟩,⟨Z2067,Z6430,Z2067,Z2067⟩,⟨(R u60 Z2947 60),Z7354,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3351,Z7495,(R u1 Z36 1)⟩,⟨Z936,Z4362,Z936,Z936⟩,⟨(R u29 Z1555 29),Z5321,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2302 45),Z6751,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z194,Z3620,Z7690,Z194⟩,⟨(R u93 Z1077 93),(R (R Z4742 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1819,Z5661,Z1819,Z1819⟩,⟨(R u113 Z2516 113),Z6864,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3877,Z7808,(R u106 Z492 106)⟩,⟨Z1323,(R (R Z4843 u8 8) u72 72),Z1323,Z1323⟩,⟨Z1943,Z6202,Z1943,Z1943⟩,⟨Z2734,Z7147,Z2734,Z2734⟩⟩,⟨⟨Z601,Z4123,Z601,Z601⟩,⟨(R u60 Z1429 60),Z5090,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2175 106),Z6546,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u127 Z3037 127),(R (R Z7412 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3422,Z7533,(R u65 Z68 65)⟩,⟨Z983,Z4435,Z983,Z983⟩,⟨(R (R Z1629 u16 16) u64 64),Z5368,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2333 45),(R (R Z6786 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z281,Z3668,Z7730,Z281⟩,⟨Z1140,(R (R Z4768 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1835,Z5990,Z1835,Z1835⟩,⟨(R u113 Z2551 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z519,(R (R Z3991 u8 8) u72 72),(R Z7845 u64 64),Z519⟩,⟨Z1356,(R (R Z4892 u8 8) u72 72),Z1356,Z1356⟩,⟨Z1966,(R (R Z6311 u16 16) u80 80),Z1966,Z1966⟩,⟨(R Z2782 u120 120),(R (R Z7197 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4167,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1461 u124 124),Z5142,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2199,Z6579,Z2199,Z2199⟩,⟨(R u60 Z3068 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,(R Z7565 u64 64),(R u65 Z115 65)⟩,⟨(R u24 Z1000 24),Z4520,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5458,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2395 45),Z6811,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z321 u8 8),Z3756,Z7749,(R Z321 u8 8)⟩,⟨Z1192,(R (R Z4789 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1853,Z6058,Z1853,Z1853⟩,⟨(R u113 Z2602 113),(R Z7067 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z548,(R (R Z4015 u8 8) u72 72),Z548,Z548⟩,⟨Z1392,Z4952,Z1392,Z1392⟩,⟨(R u103 Z2016 103),Z6358,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2846 56),(R (R Z7300 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z771 u80 80),Z4212,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),Z5210,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2231,(R Z6626 u64 64),Z2231,Z2231⟩,⟨Z3198,(R (R Z7459 u16 16) u80 80),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R (R Z7481 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z921,Z4318,Z921,Z921⟩,⟨(R u93 Z1527 93),Z5266,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u106 Z2272 106),Z6731,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z176,Z3574,Z7612,Z176⟩,⟨(R Z1036 u88 88),Z4687,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1789,Z5553,Z1789,Z1789⟩,⟨(R u49 Z2498 49),Z6852,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z460,Z3858,Z7788,Z460⟩,⟨(R u29 Z1267 29),(R (R Z4821 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1894 u39 39),Z6146,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2677 u120 120),Z7099,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z575,Z4071,Z575,Z575⟩,⟨(R u60 Z1417 60),Z5058,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6494,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R Z2971 u42 42),(R (R Z7398 u16 16) u80 80),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3359,(R Z7500 u64 64),(R u1 Z40 1)⟩,⟨Z957,Z4375,Z957,Z957⟩,⟨(R u29 Z1567 29),Z5338,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2310 45),Z6760,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3637,Z7703,(R u65 Z226 65)⟩,⟨Z1091,(R (R Z4751 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1823,Z5723,Z1823,Z1823⟩,⟨(R u113 Z2521 113),Z6869,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z3973 u8 8) u72 72),Z7821,(R u106 Z498 106)⟩,⟨Z1330,(R (R Z4850 u8 8) u72 72),Z1330,Z1330⟩,⟨Z1948,Z6238,Z1948,Z1948⟩,⟨(R u56 Z2748 56),Z7155,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z611,Z4132,Z611,Z611⟩,⟨(R u60 Z1433 60),Z5096,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u106 Z2179 106),Z6558,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3043 127),(R (R Z7419 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨Z87,Z3434,Z7537,Z87⟩,⟨Z988,Z4463,Z988,Z988⟩,⟨(R Z1654 u88 88),Z5380,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6791 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z291,Z3679,Z7736,Z291⟩,⟨(R Z1145 u88 88),(R (R Z4772 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1839,Z6006,Z1839,Z1839⟩,⟨(R u113 Z2555 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z530,(R (R Z3996 u8 8) u72 72),Z530,Z530⟩,⟨Z1360,Z4922,Z1360,Z1360⟩,⟨Z1971,(R (R Z6322 u16 16) u80 80),Z1971,Z1971⟩,⟨(R Z2786 u120 120),Z7206,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z694 u16 16),Z4184,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1465 u124 124),Z5159,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2211,Z6591,Z2211,Z2211⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7447 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,(R Z7587 u64 64),(R u65 Z125 65)⟩,⟨Z1004,Z4545,Z1004,Z1004⟩,⟨(R Z1736 u42 42),Z5479,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2456 u64 64),Z6829,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z340,Z3761,(R Z7762 u64 64),Z340⟩,⟨(R Z1197 u88 88),(R (R Z4797 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1857,Z6074,Z1857,Z1857⟩,⟨(R u113 Z2612 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z555,(R (R Z4028 u8 8) u72 72),Z555,Z555⟩,⟨Z1400,Z4960,Z1400,Z1400⟩,⟨(R (R u103 Z2025 103) u111 111),Z6378,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7305 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R Z776 u111 111),Z4232,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u93 Z1491 93),Z5216,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2238 u111 111),Z6639,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3207 u125 125),(R (R Z7463 u16 16) u80 80),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 (R Z3259 u125 125) 127),(R (R Z7468 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4256,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,Z5225,Z1500,Z1500⟩,⟨(R u60 Z2248 60),Z6654,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u65 Z130 65),Z3501,Z7593,(R u65 Z130 65)⟩,⟨Z1009,Z4568,Z1009,Z1009⟩,⟨(R u106 Z1753 106),Z5521,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2472,Z6840,Z2472,Z2472⟩⟩,⟨⟨(R u103 Z345 103),Z3773,Z7771,(R u103 Z345 103)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4803 u8 8) u72 72),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1862,Z6094,Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z560,(R (R Z4043 u8 8) u72 72),Z560,Z560⟩,⟨Z1406,Z4980,Z1406,Z1406⟩,⟨Z2041,(R Z6398 u64 64),Z2041,Z2041⟩,⟨(R u113 Z2927 113),Z7314,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3328,(R (R Z7486 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z927,Z4328,Z927,Z927⟩,⟨(R u93 Z1532 93),Z5283,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u106 Z2283 106),Z6743,(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z187,Z3591,Z7618,Z187⟩,⟨Z1042,(R (R Z4735 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1799,Z5589,Z1799,Z1799⟩,⟨(R u113 Z2509 113),Z6857,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3864,Z7798,(R Z483 u42 42)⟩,⟨(R u93 Z1293 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6170,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2705,Z7129,Z2705,Z2705⟩⟩,⟨⟨(R Z588 u16 16),Z4088,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1422 60),Z5071,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2164 106),Z6522,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2990,(R (R Z7404 u16 16) u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3382,Z7520,(R u1 Z45 1)⟩,⟨Z967,Z4388,Z967,Z967⟩,⟨(R u93 Z1590 93),Z5347,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2322 109),Z6775,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z247,Z3645,Z7714,Z247⟩,⟨(R u24 Z1108 24),(R (R Z4756 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1828,Z5954,Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z6878,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z3980 u8 8) u72 72),Z7828,(R u106 Z503 106)⟩,⟨Z1345,(R (R Z4862 u8 8) u72 72),Z1345,Z1345⟩,⟨Z1954,Z6266,Z1954,Z1954⟩,⟨Z2769,(R Z7172 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z616 u80 80),Z4144,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1445,Z5109,Z1445,Z1445⟩,⟨(R u106 Z2185 106),(R Z6566 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u60 Z3055 60),(R (R Z7436 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3454,Z7549,(R u1 Z92 1)⟩,⟨Z993,Z4491,Z993,Z993⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5420,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6801,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3724,Z7742,(R Z296 u72 72)⟩,⟨(R u24 Z1155 24),(R (R Z4779 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1846,(R Z6026 u64 64),Z1846,Z1846⟩,⟨(R u49 Z2578 49),Z7001,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z541,(R (R Z4006 u8 8) u72 72),Z541,Z541⟩,⟨Z1383,Z4935,Z1383,Z1383⟩,⟨(R u103 Z2004 103),(R (R Z6334 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u127 Z2828 127),Z7278,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z721 u80 80),Z4196,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1473 29),Z5197,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2218,Z6602,Z2218,Z2218⟩,⟨Z3158,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3293 127),(R (R Z7472 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z883,Z4267,Z883,Z883⟩,⟨(R u29 Z1504 29),Z5236,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u60 Z2252 60),(R Z6670 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R Z162 u8 8),Z3517,Z7598,(R Z162 u8 8)⟩,⟨Z1023,Z4599,Z1023,Z1023⟩,⟨(R u106 Z1758 106),Z5530,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2482 u111 111),Z6844,(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨(R u65 Z434 65),Z3821,Z7776,(R u65 Z434 65)⟩,⟨(R u24 Z1212 24),(R (R Z4811 u8 8) u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1866,Z6114,Z1866,Z1866⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7088,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z564,Z4055,Z564,Z564⟩,⟨Z1410,Z5003,Z1410,Z1410⟩,⟨(R u103 Z2057 103),Z6418,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2939 113),Z7346,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3337,Z7491,(R u65 Z32 65)⟩,⟨Z932,Z4347,Z932,Z932⟩,⟨(R u93 Z1536 93),Z5315,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2298 45),(R Z6747 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z191,Z3616,(R Z7631 u64 64),Z191⟩,⟨Z1065,(R (R Z4739 u8 8) u72 72),Z1065,Z1065⟩,⟨(R u103 Z1810 103),Z5619,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2513 113),Z6861,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z488,Z3874,(R Z7802 u64 64),Z488⟩,⟨Z1317,(R (R Z4838 u8 8) u72 72),Z1317,Z1317⟩,⟨Z1936,Z6190,Z1936,Z1936⟩,⟨(R u113 Z2719 113),Z7140,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z594,Z4114,Z594,Z594⟩,⟨(R u60 Z1426 60),Z5086,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2171 106),Z6538,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2999,(R (R Z7408 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3412,Z7525,(R u65 Z65 65)⟩,⟨Z971,Z4416,Z971,Z971⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5361,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2329,(R (R Z6783 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z267,Z3654,Z7721,Z267⟩,⟨Z1128,(R (R Z4762 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1832,Z5974,Z1832,Z1832⟩,⟨(R u49 Z2532 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z512,(R (R Z3988 u8 8) u72 72),Z7834,Z512⟩,⟨Z1353,(R (R Z4871 u8 8) u72 72),Z1353,Z1353⟩,⟨Z1962,(R (R Z6298 u16 16) u80 80),Z1962,Z1962⟩,⟨Z2779,(R (R Z7194 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4152,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1453,Z5129,Z1453,Z1453⟩,⟨Z2189,Z6574,Z2189,Z2189⟩,⟨(R u60 Z3062 60),(R (R Z7440 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3462,Z7553,(R u1 Z102 1)⟩,⟨Z997,Z4515,Z997,Z997⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5441,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2365 109),Z6808,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z300,Z3738,Z7746,Z300⟩,⟨Z1187,(R (R Z4786 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1850,(R (R Z6042 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u49 Z2589 49),(R Z7033 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z545,(R (R Z4011 u8 8) u72 72),Z545,Z545⟩,⟨Z1389,Z4941,Z1389,Z1389⟩,⟨(R u103 Z2010 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u127 (R u103 Z2833 103) 127),(R (R Z7297 u16 16) u80 80),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R Z746 u16 16),Z4207,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1483 29),Z5206,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2225,Z6614,Z2225,Z2225⟩,⟨(R Z3182 u64 64),(R (R Z7456 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3316 u120 120) u124 124),(R (R Z7477 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z907,Z4314,Z907,Z907⟩,⟨(R u29 Z1508 29),Z5258,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2264 u42 42),(R Z6698 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨(R Z166 u8 8),Z3564,Z7605,(R Z166 u8 8)⟩,⟨Z1030,Z4615,Z1030,Z1030⟩,⟨(R Z1786 u39 39),Z5542,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6849,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z447 65),Z3830,(R Z7781 u64 64),(R u65 Z447 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z4816 u8 8) u72 72),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z1870,Z6134,Z1870,Z1870⟩,⟨Z2670,(R Z7094 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z569,Z4067,Z569,Z569⟩,⟨Z1414,Z5023,Z1414,Z1414⟩,⟨(R (R Z2082 u72 72) u120 120),Z6434,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u60 Z2950 60),Z7362,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3352,Z7496,(R u1 Z37 1)⟩,⟨Z941,Z4363,Z941,Z941⟩,⟨(R u29 Z1556 29),Z5325,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2303 45),Z6755,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3632,(R Z7696 u64 64),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),(R (R Z4745 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1820,Z5666,Z1820,Z1820⟩,⟨(R u113 Z2517 113),Z6865,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3878,Z7809,(R u106 Z495 106)⟩,⟨Z1327,(R (R Z4844 u8 8) u72 72),Z1327,Z1327⟩,⟨Z1945,Z6210,Z1945,Z1945⟩,⟨(R u56 Z2736 56),Z7148,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z605,Z4124,Z605,Z605⟩,⟨Z1430,Z5091,Z1430,Z1430⟩,⟨(R u106 Z2176 106),Z6547,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3038 127),(R (R Z7415 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3424,Z7534,(R u65 Z69 65)⟩,⟨Z984,Z4447,Z984,Z984⟩,⟨Z1639,Z5373,Z1639,Z1639⟩,⟨(R u45 Z2337 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z282,Z3672,Z7733,Z282⟩,⟨(R Z1142 u88 88),(R (R Z4769 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1836,Z5994,Z1836,Z1836⟩,⟨(R u113 Z2552 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z522,(R (R Z3992 u8 8) u72 72),(R Z7847 u64 64),Z522⟩,⟨Z1357,(R (R Z4896 u8 8) u72 72),Z1357,Z1357⟩,⟨Z1967,(R (R Z6314 u16 16) u80 80),Z1967,Z1967⟩,⟨(R Z2783 u120 120),(R (R Z7199 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4168,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1462 u124 124),Z5146,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2205,Z6582,Z2205,Z2205⟩,⟨(R u60 Z3072 60),(R (R Z7444 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,Z7580,(R u65 Z116 65)⟩,⟨(R u24 Z1001 24),Z4529,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨Z2435,Z6813,Z2435,Z2435⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3758,Z7750,(R (R Z322 u8 8) u39 39)⟩,⟨Z1193,(R (R Z4790 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1854,Z6062,Z1854,Z1854⟩,⟨(R u113 Z2603 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z550,(R (R Z4016 u8 8) u72 72),Z550,Z550⟩,⟨Z1394,Z4954,Z1394,Z1394⟩,⟨(R u103 Z2019 103),Z6362,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7301 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4215,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1487 93),Z5211,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2235,Z6630,Z2235,Z2235⟩,⟨Z3199,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3320,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨Z922,Z4319,Z922,Z922⟩,⟨(R u93 Z1528 93),Z5268,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2275,Z6732,Z2275,Z2275⟩⟩,⟨⟨Z177,Z3575,Z7613,Z177⟩,⟨(R Z1037 u88 88),Z4688,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1791 u39 39),Z5557,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2505 49),Z6853,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z465,Z3859,(R Z7790 u64 64),Z465⟩,⟨(R u93 Z1281 93),(R (R Z4824 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6150,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2678 u124 124),Z7100,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z579,Z4075,Z579,Z579⟩,⟨Z1418,Z5059,Z1418,Z1418⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6498,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2978 106),(R (R Z7400 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,Z7512,(R u1 Z41 1)⟩,⟨Z958,Z4376,Z958,Z958⟩,⟨(R u93 Z1580 93),Z5340,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2312 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R Z7704 u64 64),(R u65 Z227 65)⟩,⟨Z1095,(R (R Z4752 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1824,Z5741,Z1824,Z1824⟩,⟨Z2522,Z6872,Z2522,Z2522⟩⟩,⟨⟨Z499,(R (R Z3975 u8 8) u72 72),(R Z7822 u64 64),Z499⟩,⟨Z1333,(R (R Z4853 u8 8) u72 72),Z1333,Z1333⟩,⟨Z1949,Z6242,Z1949,Z1949⟩,⟨(R u56 Z2749 56),Z7156,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z612 u80 80),Z4134,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1440,Z5100,Z1440,Z1440⟩,⟨(R u106 Z2180 106),Z6559,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3044 127),(R (R Z7421 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨Z88,Z3437,(R Z7538 u64 64),Z88⟩,⟨Z989,Z4469,Z989,Z989⟩,⟨(R Z1655 u80 80),Z5384,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2357 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z292,Z3716,Z7737,Z292⟩,⟨Z1146,(R (R Z4773 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1840,Z6010,Z1840,Z1840⟩,⟨(R u113 Z2556 113),Z6951,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z531,(R (R Z3999 u8 8) u72 72),Z531,Z531⟩,⟨Z1368,Z4926,Z1368,Z1368⟩,⟨Z1972,(R (R Z6323 u16 16) u80 80),Z1972,Z1972⟩,⟨Z2787,Z7249,Z2787,Z2787⟩⟩,⟨⟨(R Z695 u16 16),Z4192,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1468 29),Z5163,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2212,Z6594,Z2212,Z2212⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7448 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,Z7588,(R u65 Z126 65)⟩,⟨Z1005,Z4547,Z1005,Z1005⟩,⟨(R Z1737 u42 42),Z5497,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6830,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z341 103),Z3762,(R Z7765 u64 64),(R u103 Z341 103)⟩,⟨(R Z1198 u88 88),(R (R Z4799 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1858,Z6078,Z1858,Z1858⟩,⟨(R u113 Z2613 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z556,(R (R Z4029 u8 8) u72 72),Z556,Z556⟩,⟨Z1401,Z4964,Z1401,Z1401⟩,⟨(R (R u103 Z2027 103) u111 111),Z6382,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4235,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),Z5220,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2240 u111 111),Z6643,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3208 u125 125),(R (R Z7464 u16 16) u80 80),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38559 ok38559)
