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
private def s36115 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 8560118002699601379364) (lf 57349)) (node (lf 119309428007049) (lf 7895981161854204739600) (lf 119309428007049) (lf 119309428007049)) (node (lf 94298575369917379513745432) (lf 8264952087519248678956) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1810635) (lf 1071975468972752984) (lf 1810635) (lf 1810635))) (node (node (lf 22541666230281) (lf 3449251) (lf 9076843020541638803512) (lf 22541666230281)) (node (lf 88859811120685952419553314) (lf 774702706307989528) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 141300197728441) (lf 864790092018352180) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 7305793433487435923464) (lf 15638241477) (lf 15638241477))) (node (node (lf 7526974222789667537028) (lf 900827139132686376) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304812884133) (lf 783712102706954268) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012101) (lf 123159664394326) (lf 15638012101) (lf 15638012101)) (node (lf 1648379043718709350) (lf 7305649321597894688782) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 99516071190661) (lf 117660831105108) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 112160789856286) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762089264516544363790356) (lf 882790749182656534) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3219847) (lf 130852890460196) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3375433) (lf 1153040262869221412) (lf 1335443)) (node (lf 10478164998020038606868) (lf 810727103401459728) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499763) (lf 7896125292435443646508) (lf 499763) (lf 499763)) (node (lf 123160135041180) (lf 6051171642093026263048) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 92918464454789) (lf 878297594512916496) (lf 8707836088069808390212) (lf 92918464454789)) (node (lf 31338833174565) (lf 100065759117336) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 8265006136212335362102) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 8781623031379431981064) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731956875) (lf 918841537910636588) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971407) (lf 900805694897848348) (lf 131403384971407) (lf 131403384971407)) (node (lf 42336231399437) (lf 1098963530357309448) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662515) (lf 9002983963562884136974) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836371463) (lf 6420151563962208682000) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857884217955877012) (lf 94569274638376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 15570526312) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293453) (lf 129754720993336) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 9076680881059448520742) (lf 11074084997)) (node (lf 855771350710796430) (lf 7896107262643771342864) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 819750795330633774) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 82472499068936) (lf 876645) (lf 876645))) (node (node (lf 1006739467) (lf 900827138058944536) (lf 1153040265150922822) (lf 1006739467)) (node (lf 7046897705) (lf 8265105198911463276568) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 963875879145603136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161833) (lf 91268860657676) (lf 7584161833) (lf 7584161833))) (node (node (lf 9346855575561) (lf 95665028186147) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362461201) (lf 756691606333358110) (lf 4362461201) (lf 4362461201)) (node (lf 8707854107422429315212) (lf 1071941932861472780) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880247) (lf 130851816718356) (lf 16577880247) (lf 16577880247))) (node (node (lf 118208171532423) (lf 702640712344371216) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968418983) (lf 7896071247040891846696) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106603545) (lf 1098968479434702884) (lf 48934106603545) (lf 48934106603545)) (node (lf 3359007) (lf 134153707094086) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3342697) (lf 1153051258119880742) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 85772107743256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 963865983540953134) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 6125057697579801018376) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720907) (lf 878294296917508126) (lf 9076897081329353392216) (lf 86321394720907)) (node (lf 8560118005452542083208) (lf 7527028272577902870556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 8265105225299742343240) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 82472901722126) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 900827140743299136) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 8264952079822667284510) (lf 1466419) (lf 1466419)) (node (lf 15101173961) (lf 1107970730014720014) (lf 15101173961) (lf 15101173961)) (node (lf 1693418338862694456) (lf 127553416003606) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 31337759285257) (lf 6420223621556246741008) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558569) (lf 963862686750916648) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973286937) (lf 140749837656120) (lf 5973286937) (lf 5973286937)) (node (lf 3326247) (lf 135255768875116) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 8781532974780047196196) (lf 1106053)) (node (lf 7969822186296669536392) (lf 6641611572038928285712) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719529) (lf 7527091331768779194412) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 1099005862830047336) (lf 1663131) (lf 1663131))) (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 1153052358839484472) (lf 79791760533807327459983364)) (node (lf 96218610196615) (lf 7379481339386699038744) (lf 96218610196615) (lf 96218610196615)) (node (lf 140750441922748) (lf 109963242962996) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676901) (lf 8781532959386884407304) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582788) (lf 1008913530189774888) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1062944631225090188) (lf 7379508363183486566428) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595131529) (lf 698136016694919176) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943791) (lf 7969741115451901263886) (lf 16040943791) (lf 16040943791))) (node (node (lf 810733705035423890) (lf 1597524) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 103916265447589) (lf 963857189192777758) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1071941933532561430) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 107763280150566) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3440973) (lf 9003074047650059616292) (lf 872488965)) (node (lf 121506572181645) (lf 7084369458605781860368) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564861) (lf 1008900880974118956) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 8559928836122088685576) (lf 1843297) (lf 1843297))) (node (node (lf 110512261111941) (lf 79170474893328) (lf 9003056050843736145988) (lf 110512261111941)) (node (lf 2751782921) (lf 864774698855563288) (lf 2751782921) (lf 2751782921)) (node (lf 97926681115943859833552900) (lf 7896125297933001785398) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 1153049057083326472) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938927759) (lf 11544059948) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664260774) (lf 1008892084881096732) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12249124504285601153092) (lf 698139315498287116) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1108019665060905138) (lf 1153051256509267982) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 100615582834835) (lf 7379382255796850196496) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508519) (lf 8264925063722461151272) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 15973179502) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277077) (lf 17181376568) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 8781541983078813581350) (lf 13221601413)) (node (lf 303139) (lf 918813496337596432) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 864786791604420654) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 90169080578056) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 10201096216) (lf 1153051260267364422) (lf 11476787339)) (node (lf 92919941079177) (lf 123155503644696) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503909063) (lf 8265105220901695832128) (lf 15503909063) (lf 15503909063)) (node (lf 128108608430249) (lf 129751768203276) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 79724190736521) (lf 11677491246) (lf 79724190736521) (lf 79724190736521)) (node (lf 3020234769) (lf 6715389548831227346974) (lf 3020234769) (lf 3020234769)) (node (lf 1958087) (lf 698140415144149006) (lf 1958087) (lf 1958087)) (node (lf 1112522164304265398) (lf 9002839851673342902292) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7895918115861830975622) (lf 6346391609265000529936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 900812290088566824) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 891803996086911014) (lf 5973401673) (lf 5973401673)) (node (lf 3522847) (lf 129756868477016) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3309933) (lf 7969876246530466807864) (lf 9597689991)) (node (lf 99517145063557) (lf 86871619387416) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575599) (lf 1008901981559586862) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 8781388844198808289288) (lf 1876069) (lf 1876069))) (node (node (lf 112710479093899) (lf 900827138461597726) (lf 1153051262549065832) (lf 112710479093899)) (node (lf 11611234443) (lf 6420241642551826022428) (lf 11611234443) (lf 11611234443)) (node (lf 12101532535098123517960) (lf 112157702914124) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 62129722662989) (lf 90169483231246) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 29139004497941) (lf 13087801408) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308936883) (lf 8264961087021922041886) (lf 16308936883) (lf 16308936883)) (node (lf 123158994157712) (lf 747682760227078164) (lf 123158994157712) (lf 123158994157712)) (node (lf 17249001663) (lf 1153030366324899862) (lf 17249001663) (lf 17249001663))) (node (node (lf 10330573028832560988180) (lf 7379454313390888255504) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655849) (lf 11275206696) (lf 3825655849) (lf 3825655849)) (node (lf 123709622395033) (lf 1062957274601717828) (lf 123709622395033) (lf 123709622395033)) (node (lf 3309873) (lf 135256305746036) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 8781541981979301953572) (lf 1597573)) (node (lf 253979) (lf 7527055287578597376016) (lf 253979) (lf 253979)) (node (lf 106115288703129) (lf 864785692092792876) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321741) (lf 1099009161364930670) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605869320014209028) (lf 878285499884830736) (lf 7969885260326791331908) (lf 79791760605869320014209028)) (node (lf 100617059360903) (lf 95667712540696) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 12080283700) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 8560181037701221892104) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603750411) (lf 783720904101576748) (lf 25840603750411) (lf 25840603750411)) (node (lf 1433647) (lf 7084369465202851627036) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 747682759421771784) (lf 128107668906121) (lf 128107668906121)) (node (lf 1958063) (lf 1153022669206519822) (lf 1958063) (lf 1958063))) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 6420241649148895789096) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 11141341222) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178761) (lf 130853024677926) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 7969822193439333613606) (lf 1409392645)) (node (lf 990895282651873420) (lf 819734304535265296) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564851) (lf 1008900882047959084) (lf 1564851) (lf 1564851)) (node (lf 193520556818524) (lf 9076437670186895654920) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 110512261243017) (lf 9663963152) (lf 9003083072441500418116) (lf 110512261243017)) (node (lf 57727112241161) (lf 900803495874592792) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 963870383332311094) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 9076870015751124008968) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480971) (lf 810743601377476654) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959233624260750) (lf 123155772080156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832738501) (lf 738675560435449868) (lf 14832738501) (lf 14832738501)) (node (lf 134706416615604) (lf 82473304375316) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118208171548823) (lf 83572547584016) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104703966975552176150) (lf 8264952085320225423400) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 972895731106496662) (lf 747687708499165220) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3408153) (lf 129755526299716) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 8781623047872106397734) (lf 7231862348606289805445)) (node (lf 1400995) (lf 9664364560) (lf 1400995) (lf 1400995)) (node (lf 12953559197) (lf 105564793733166) (lf 12953559197) (lf 12953559197)) (node (lf 1876163) (lf 108860778528776) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932939) (lf 774708756574732316) (lf 9003056061838852423768) (lf 42333143932939)) (node (lf 128104447402121) (lf 7084261378811794538524) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964805) (lf 123158187999296) (lf 48933166964805) (lf 48933166964805)) (node (lf 1049465172316979368) (lf 9002749775282748817420) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79724123619464) (lf 12080930868) (lf 79724123619464) (lf 79724123619464)) (node (lf 7583670289) (lf 774706004842872862) (lf 7583670289) (lf 7583670289)) (node (lf 16040648847) (lf 828747553117241358) (lf 16040648847) (lf 16040648847)) (node (lf 7986815065) (lf 9003056024455457079316) (lf 7986815065) (lf 7986815065))) (node (node (lf 7896026205551422750854) (lf 7084261372214724771856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 109962437656616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 1071947981182058534) (lf 6510288981) (lf 6510288981)) (node (lf 3260709) (lf 17181638744) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 8560262128882793775160) (lf 10134610055)) (node (lf 6641602578041397330052) (lf 8264898033328603856920) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292319) (lf 7379517383576880857140) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 7305658325498614562824) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293082253) (lf 10603749406) (lf 1153052362329145452) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 7527046286976412385308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 123158993305676) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900154029) (lf 118756785979406) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46731190509573) (lf 13422362691) (lf 46731190509573) (lf 46731190509573)) (node (lf 8929043885775664726162) (lf 7527136360068471586846) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 972862741596012564) (lf 16309215443) (lf 16309215443)) (node (lf 17181884606) (lf 1153040261929697302) (lf 17181884606) (lf 17181884606))) (node (node (lf 101715094462613) (lf 92368640737296) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543157) (lf 7527055302971760164908) (lf 4362543157) (lf 4362543157)) (node (lf 1008925627905540248) (lf 972886381565771846) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3522869) (lf 7231871364596804927524) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 8560262117887677497380) (lf 1597575)) (node (lf 1269899) (lf 783705507516235792) (lf 1269899) (lf 1269899)) (node (lf 864792845495992472) (lf 105564659515436) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241755165) (lf 8707493781512778776584) (lf 6241755165) (lf 6241755165))) (node (node (lf 92919001325703) (lf 878294295977984016) (lf 9002902928456405270596) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 8264952076524132401176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 123157382692916) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 9076689871766028861448) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961448974183116652550) (lf 864785690750451747) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7449468943) (lf 8265006121918684200988) (lf 7449468943) (lf 7449468943)) (node (lf 13758980235) (lf 972862740790706184) (lf 13758980235) (lf 13758980235)) (node (lf 7584194665) (lf 8707754993589701623822) (lf 7584194665) (lf 7584194665))) (node (node (lf 47832447000599) (lf 1597552) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 7527046293573482151976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215052822) (lf 13288824902) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3326217) (lf 107764488110136) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 7305793449980110340134) (lf 4630683653)) (node (lf 10551960965571011592206) (lf 8265006115321614434320) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1466523) (lf 810743596075876398) (lf 1466523) (lf 1466523)) (node (lf 17248821469) (lf 6124985639985762959368) (lf 17248821469) (lf 17248821469))) (node (node (lf 7379454317793297612932) (lf 702645109250031640) (lf 8707836089169320017990) (lf 7379454317793297612932)) (node (lf 31338833158153) (lf 963853888913047576) (lf 31338833158153) (lf 31338833158153)) (node (lf 47833655336967) (lf 900825484228100160) (lf 47833655336967) (lf 47833655336967)) (node (lf 15503777959) (lf 81373255860236) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222791) (lf 900815587817930787) (lf 11745222791) (lf 11745222791)) (node (lf 7583686701) (lf 6641584558137745408030) (lf 7583686701) (lf 7583686701)) (node (lf 14832738445) (lf 891797947766325260) (lf 14832738445) (lf 14832738445)) (node (lf 16443539636) (lf 108861583835156) (lf 16443539636) (lf 16443539636))) (node (node (lf 100615985488019) (lf 6420169578360718196752) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107859607) (lf 7896026211044618059816) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 972867689868099620) (lf 1777753) (lf 1777753)) (node (lf 3391773) (lf 17181474884) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3195235) (lf 8707908129171172032550) (lf 2617319431)) (node (lf 88253503491431971867082756) (lf 9664593936) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 918829987132964910) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 130851011411976) (lf 1892547) (lf 1892547))) (node (node (lf 42333143932933) (lf 810737553593761820) (lf 9003074076237361938520) (lf 42333143932933)) (node (lf 128105521160329) (lf 711654510547943452) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964745) (lf 963880277192114248) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 1153040261258608652) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 100061195821110) (lf 14161191059) (lf 14161191059)) (node (lf 7583834129) (lf 783713202218582046) (lf 7583834129) (lf 7583834129)) (node (lf 1679505) (lf 1044920335231418382) (lf 1679505) (lf 1679505)) (node (lf 7852597305) (lf 101165136543766) (lf 7852597305) (lf 7852597305))) (node (node (lf 48929945346069) (lf 8264852992934283558928) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558581) (lf 1008898681950863400) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385241) (lf 891813891691561016) (lf 5973385241) (lf 5973385241)) (node (lf 3211559) (lf 135255500439656) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 9076770962947600744504) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 6641602569237720039448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564831) (lf 7527136372163099492404) (lf 1564831) (lf 1564831)) (node (lf 7852564517) (lf 1153012773199069192) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093893) (lf 783718705078321192) (lf 1153056760912593012) (lf 112710479093893)) (node (lf 7315234829) (lf 94568469331996) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906183) (lf 14362001492) (lf 128107668906183) (lf 128107668906183)) (node (lf 1067481769849749676) (lf 134149948997646) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516071190675) (lf 112157702848579) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864341) (lf 105563719991326) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 1107970730417373204) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248813248) (lf 107763145932836) (lf 17248813248) (lf 17248813248))) (node (node (lf 119309428007063) (lf 7084324422609508073488) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953443865) (lf 95669054717996) (lf 35737953443865) (lf 35737953443865)) (node (lf 778323) (lf 1098987171132375110) (lf 778323) (lf 778323)) (node (lf 3506487) (lf 8707610890496253411364) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 8707691955289546227748) (lf 90117)) (node (lf 828746454143238280) (lf 8264916043329066860560) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719541) (lf 810742498443296812) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 1108004265991782488) (lf 1810587) (lf 1810587))) (node (node (lf 40133852274697) (lf 3506553) (lf 1153049060304551992) (lf 40133852274697)) (node (lf 88859811084653856798556166) (lf 94568200896536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115624304824) (lf 105565196386356) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241445) (lf 7969876220142187741192) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046280383705464964) (lf 918826693899681832) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 783712104586002460) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490495625) (lf 14362214486) (lf 13490495625) (lf 13490495625)) (node (lf 13503521126143666995246) (lf 1153011674090078222) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516339626117) (lf 123158389325908) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740197) (lf 86868935475230) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 891797948437413910) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227907) (lf 135250937036836) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3424585) (lf 8707908128071660404772) (lf 1597587)) (node (lf 10478164998020038606860) (lf 8264952072126085890064) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1007677) (lf 918828889500385324) (lf 1007677) (lf 1007677)) (node (lf 6510338135) (lf 6124958618387998687240) (lf 6510338135) (lf 6510338135))) (node (node (lf 110510650499205) (lf 878307490117713936) (lf 8781623064364780814404) (lf 110510650499205)) (node (lf 22542605918217) (lf 864774696976515096) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336097181701) (lf 864791191529979958) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986798631) (lf 9002983960264349253640) (lf 7986798631) (lf 7986798631))) (node (node (lf 87420906365063) (lf 94563637493795) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458746023) (lf 109961632350236) (lf 131404458746023) (lf 131404458746023)) (node (lf 59929625468997) (lf 1107970729612066824) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880275) (lf 9076770939857856561166) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 6641512492847125954576) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 6715398561528040243240) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 15570264168) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162383) (lf 130854232637496) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 1153029267886997542) (lf 13221568645)) (node (lf 87421510402190) (lf 900799097828081680) (lf 87421510402190) (lf 87421510402190)) (node (lf 4362575917) (lf 819750797209681966) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 6124994647185017716744) (lf 876647) (lf 876647))) (node (node (lf 9597722763) (lf 83568521404440) (lf 9003056051943247773766) (lf 9597722763)) (node (lf 7046766601) (lf 963853890657894424) (lf 7046766601) (lf 7046766601)) (node (lf 12027736550504384708614) (lf 1008911876090396736) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129453998121) (lf 107761535320076) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1140973581) (lf 95668451278894) (lf 1140973581) (lf 1140973581)) (node (lf 7583834159) (lf 92369580261406) (lf 7583834159) (lf 7583834159)) (node (lf 1663175) (lf 1098963530625744908) (lf 1663175) (lf 1663175)) (node (lf 16577781975) (lf 134150351650836) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782210711) (lf 702640714223419408) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418967) (lf 8265006128515753967656) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348809) (lf 1107975678689460260) (lf 53332287348809) (lf 53332287348809)) (node (lf 3408159) (lf 135253218738246) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3178861) (lf 1153052357631524902) (lf 2617434119)) (node (lf 99517413531813) (lf 7379409281792660979736) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309023) (lf 95665028497454) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 7305649318299359805448) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743115) (lf 878297595452440606) (lf 1153055659521900632) (lf 95117487743115)) (node (lf 1044936279962468488) (lf 8264898035527627112476) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745161) (lf 1008916275210747976) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 7231799294908138962958) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944596496403) (lf 12885426211) (lf 15944596496403) (lf 15944596496403)) (node (lf 3691421747) (lf 810734801861902366) (lf 3691421747) (lf 3691421747)) (node (lf 13758963857) (lf 698140415546802196) (lf 13758963857) (lf 13758963857)) (node (lf 1693418338057388088) (lf 135249997512726) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48929945329673) (lf 6641584550441164013584) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953558553) (lf 117659019165736) (lf 35737953558553) (lf 35737953558553)) (node (lf 103971162662587912732344344) (lf 891820488761327684) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178801) (lf 134156391448686) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1153029267752779812) (lf 1138821)) (node (lf 972878684850667656) (lf 6715398548333900709904) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719513) (lf 8264961094718503436332) (lf 106115288719513) (lf 106115288719513)) (node (lf 120960373571738) (lf 1108013062084804712) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 9076897063737167347768) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 783709903683698712) (lf 127005338443943) (lf 127005338443943)) (node (lf 140750441922744) (lf 112162266251316) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547845) (lf 9002893888271801679880) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 107213658914856) (lf 1171471) (lf 1171471)) (node (lf 1062952877763674252) (lf 8264952078723155656732) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15638143177) (lf 698139315229851656) (lf 15638143177) (lf 15638143177)) (node (lf 1958119) (lf 8560036925811680657422) (lf 1958119) (lf 1958119))) (node (node (lf 810731505810817156) (lf 14362001475) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 117658348077086) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 1098963531296833558) (lf 65426915254343) (lf 65426915254343)) (node (lf 3449251) (lf 118758396592166) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1153051257985663012) (lf 1409359877)) (node (lf 846763051944411276) (lf 7379517363785671557136) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548467) (lf 94565516869676) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348696) (lf 8707502788712033533960) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92919001391241) (lf 963877532305375248) (lf 1153049061109858372) (lf 92919001391241)) (node (lf 7046766631) (lf 105563317338136) (lf 7046766631) (lf 7046766631)) (node (lf 125907571875973) (lf 112162400469046) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257863) (lf 9003074032256896827400) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671497359) (lf 11543273516) (lf 10671497359) (lf 10671497359)) (node (lf 1071952929991475342) (lf 85769423847452) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12249052438445024641036) (lf 698140415009931276) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2007157) (lf 1153052356020912142) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879251) (lf 684626313834856464) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 783718701655769128) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 16375832692) (lf 135804116164759) (lf 135804116164759)) (node (lf 3162391) (lf 108864805060676) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 1153030367398641702) (lf 11074183301)) (node (lf 319523) (lf 112159850332176) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 7896071250339426730030) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 91268592222216) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 13087473688) (lf 1153052359779008582) (lf 7453250302387237781643)) (node (lf 128104447402149) (lf 10201464856) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430036103) (lf 963875880890449984) (lf 14430036103) (lf 14430036103)) (node (lf 128108474212521) (lf 134149814779916) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731956877) (lf 13087653934) (lf 9731956877) (lf 9731956877)) (node (lf 7583670313) (lf 7084324430306089467934) (lf 7583670313) (lf 7583670313)) (node (lf 1630351) (lf 10403037198) (lf 1630351) (lf 1630351)) (node (lf 7986913385) (lf 7969885233938512265236) (lf 7986913385) (lf 7986913385))) (node (node (lf 7896026205551489900690) (lf 6420178585559972954128) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 7896107275837910876200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106505241) (lf 972868789379727398) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178789) (lf 130856380121176) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3342701) (lf 1153029269094957112) (lf 10134560903)) (node (lf 125906229469349) (lf 6715371531134182948888) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 123156980039726) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 9002749773083725561864) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552835723) (lf 86867056287774) (lf 9076897090125446414440) (lf 112711552835723)) (node (lf 15772000427) (lf 6641602571436743295004) (lf 15772000427) (lf 15772000427)) (node (lf 13490512069) (lf 13690896460) (lf 13490512069) (lf 13490512069)) (node (lf 62129722466349) (lf 91268994875406) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46731190542357) (lf 918844280247222339) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 819742001116659742) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 828747553519894548) (lf 1728595) (lf 1728595)) (node (lf 17248936127) (lf 8707836062781040951318) (lf 17248936127) (lf 17248936127))) (node (node (lf 10330573028832560988168) (lf 7895963147455695224848) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825655833) (lf 6715398563727063498796) (lf 3825655833) (lf 3825655833)) (node (lf 123159866687688) (lf 1071964473856475204) (lf 123159866687688) (lf 123159866687688)) (node (lf 3391797) (lf 17181868148) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 9002902910864219226148) (lf 1138823)) (node (lf 1286299) (lf 783705505637187600) (lf 1286299) (lf 1286299)) (node (lf 101716973658265) (lf 7896071249239915102252) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510321693) (lf 1108016360619688046) (lf 6510321693) (lf 6510321693))) (node (node (lf 84122371432583) (lf 878287698908119056) (lf 8560181070686570725444) (lf 84122371432583)) (node (lf 6715398561535624495238) (lf 6715425574329711493144) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 614467) (lf 963869283820683316) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 8707754990291166740488) (lf 1892455) (lf 1892455))) (node (node (lf 25840603750407) (lf 878297596391964716) (lf 25840603750407) (lf 25840603750407)) (node (lf 3154436111) (lf 100066027552796) (lf 3154436111) (lf 3154436111)) (node (lf 8560262138234951729288) (lf 828747552714588168) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856946281) (lf 9002893891570336563214) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 17044108140563) (lf 15033983072) (lf 17044108140563) (lf 17044108140563)) (node (lf 103915996881045) (lf 6641602578033813061672) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151174) (lf 12349300792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 134151559610406) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 8560118003799113007142) (lf 2483134469)) (node (lf 8117414155484147122316) (lf 100065222246416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564843) (lf 123156845821996) (lf 1564843) (lf 1564843)) (node (lf 193520556818520) (lf 1152999579059339272) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 6198790635083801870468) (lf 10939924496) (lf 1153052359644790852) (lf 6198790635083801870468)) (node (lf 3825541157) (lf 109961363914776) (lf 3825541157) (lf 3825541157)) (node (lf 1026930679425286276) (lf 117659958689846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 1153052355618258952) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222795) (lf 878301994572759086) (lf 11745222795) (lf 11745222795)) (node (lf 3154485289) (lf 10469900316) (lf 3154485289) (lf 3154485289)) (node (lf 15906480325) (lf 747682759690207244) (lf 15906480325) (lf 15906480325)) (node (lf 16443654324) (lf 91269397528596) (lf 16443654324) (lf 16443654324))) (node (node (lf 100615582834823) (lf 5829873768000938803216) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407757334) (lf 810740299420041256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108004270019068054) (lf 828752501791981604) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3424537) (lf 130855037943876) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3514795) (lf 9002983976757023670310) (lf 1105927)) (node (lf 1466531) (lf 117657408552976) (lf 1466531) (lf 1466531)) (node (lf 12685058221) (lf 900815588623450158) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 118756383326216) (lf 1876131) (lf 1876131))) (node (node (lf 24740957921293) (lf 878296495806578716) (lf 9076843038133824847960) (lf 24740957921293)) (node (lf 101716168319113) (lf 7526983236581629083676) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259987013) (lf 12885819456) (lf 57729259987013) (lf 57729259987013)) (node (lf 1049465172316979368) (lf 1153011673955860492) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1543675923) (lf 12080144436) (lf 1543675923) (lf 1543675923)) (node (lf 4362412049) (lf 94568603549726) (lf 4362412049) (lf 4362412049)) (node (lf 130855441318030) (lf 882790748645785614) (lf 130855441318030) (lf 130855441318030)) (node (lf 7986815033) (lf 1153055654958497812) (lf 7986815033) (lf 7986815033))) (node (node (lf 1253401) (lf 7379409277394614468624) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 7896125290236420390952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 1098969578946330662) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309861) (lf 129757942218856) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3309935) (lf 8707836081472738623544) (lf 11208351879)) (node (lf 8412526040113757855906) (lf 756688307798474776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564855) (lf 8264961099116549947444) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 7969741112153366380552) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479126669) (lf 13087522846) (lf 1153055660864077932) (lf 112710479126669)) (node (lf 1417261) (lf 774704903452196892) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 13691125836) (lf 14564270279) (lf 14564270279)) (node (lf 130307497500845) (lf 127552879132686) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801187861) (lf 13423370312) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 864777995511398430) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1044920335634071572) (lf 14430134419) (lf 14430134419)) (node (lf 17181819070) (lf 1153052356557783062) (lf 17181819070) (lf 17181819070))) (node (node (lf 119307280507029) (lf 6420241635954756255760) (lf 119307280507029) (lf 119307280507029)) (node (lf 31339638497305) (lf 783720898799976492) (lf 31339638497305) (lf 31339638497305)) (node (lf 123159866572952) (lf 1044943975603830854) (lf 123159866572952) (lf 123159866572952)) (node (lf 3359031) (lf 7305658340891777351716) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 8707836070477622345764) (lf 1204363)) (node (lf 1286173) (lf 95667175669776) (lf 1286173) (lf 1286173)) (node (lf 833265998702641304) (lf 7527172396562072010796) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101305037) (lf 5460875831733246869512) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187370119) (lf 774708755769425936) (lf 9076689904751377694788) (lf 110511187370119)) (node (lf 8486322024707295297670) (lf 98966247473176) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 12080513076) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 1153030365385375752) (lf 7986864231) (lf 7986864231))) (node (node (lf 9961448981879765196806) (lf 900827139401121836) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 61026049777679) (lf 864776897878818844) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925323) (lf 1044920334828765192) (lf 1925323) (lf 1925323)) (node (lf 1990771) (lf 9076689875064563744782) (lf 1990771) (lf 1990771))) (node (node (lf 30238650327059) (lf 5756068777307456864272) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759972) (lf 7895981175048344272936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 13288562758) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178765) (lf 108863999754296) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 7969876236634862157862) (lf 4630814725)) (node (lf 10551960982613777399830) (lf 864770300809052176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1400987) (lf 8264952088618760306734) (lf 1400987) (lf 1400987)) (node (lf 17248821465) (lf 7305577260705321746440) (lf 17248821465) (lf 17248821465))) (node (node (lf 7379454317793767399558) (lf 878294296514854936) (lf 8781623065464292442182) (lf 7379454317793767399558)) (node (lf 57728185999397) (lf 1008889885857841176) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736550504451858498) (lf 109964048269376) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1908841) (lf 82472767504396) (lf 1908841) (lf 1908841))) (node (node (lf 11745353871) (lf 900827139535339566) (lf 11745353871) (lf 11745353871)) (node (lf 4362461225) (lf 7379454321087469649950) (lf 4362461225) (lf 4362461225)) (node (lf 15906480269) (lf 972862741059141644) (lf 15906480269) (lf 15906480269)) (node (lf 2023543) (lf 118757188632596) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 6641530507245635469328) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669479) (lf 8264961092519480180776) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 1044925283906158628) (lf 53332287348821) (lf 53332287348821)) (node (lf 3440925) (lf 118760544075846) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 9003056034351061729318) (lf 4764803079)) (node (lf 88255274414894044227608610) (lf 5829873772398985314328) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592311) (lf 8265060175009817395246) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 134149546344456) (lf 1892515) (lf 1892515))) (node (node (lf 42334217805837) (lf 10940022812) (lf 1153051261475323992) (lf 42334217805837)) (node (lf 828755251310133384) (lf 86871887822876) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259986953) (lf 1008916274136907848) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 9003074034455920082956) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 100063074762787) (lf 12013723795) (lf 12013723795)) (node (lf 11215908652483279650832) (lf 783713204097630238) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1843401) (lf 1062934733740933134) (lf 1843401) (lf 1843401)) (node (lf 7852466233) (lf 107762206408726) (lf 7852466233) (lf 7852466233))) (node (node (lf 31337759301641) (lf 711647913478176784) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813353) (lf 92366493614120) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288969) (lf 1044936279022436408) (lf 6510288969) (lf 6510288969)) (node (lf 3227943) (lf 17181769832) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 1153040264211398712) (lf 13356032135)) (node (lf 1368103) (lf 7084324427007554584600) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 864790090139303988) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 8707691939896383438856) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 878297596123529256) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403915789) (lf 6641611578635998052380) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125705) (lf 123152819290196) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307833036972) (lf 135249460641806) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 99516339626131) (lf 13690830915) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987297813) (lf 900806792530427934) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 10403102742) (lf 64327403610133) (lf 64327403610133)) (node (lf 3162371) (lf 118758262374436) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 7379472327789397770256) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543145) (lf 7084360466799689891884) (lf 4362543145) (lf 4362543145)) (node (lf 680011) (lf 1107994370387132486) (lf 680011) (lf 680011)) (node (lf 3522871) (lf 9002758795676143108132) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90119) (lf 3440961) (lf 9002839860469435924516) (lf 90119)) (node (lf 972861642219094152) (lf 774698308261478416) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101717107974313) (lf 98967589650476) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728715) (lf 1062977065811017832) (lf 1728715) (lf 1728715))) (node (node (lf 40134926016521) (lf 3539321) (lf 9003074058645175894072) (lf 40134926016521)) (node (lf 88859811120682653817520134) (lf 6641611576436974796824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231151800) (lf 900818887158333492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 8560172030501967134728) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046286980976582794) (lf 918841537642201128) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 846771849111306380) (lf 95667980976156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906181) (lf 15033303136) (lf 128107668906181) (lf 128107668906181)) (node (lf 13503521126143666995246) (lf 7231871352502177021966) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6641530511650192507012) (lf 1335380) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973740181) (lf 10603888670) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974708232082422267924) (lf 972862741730230294) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3260675) (lf 17181212708) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 9003056033251550101540) (lf 7158066364012550996100)) (node (lf 85837127663780156267462668) (lf 810727105280507920) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516147) (lf 112161729380396) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 7305550239107557474312) (lf 6510338079) (lf 6510338079))) (node (node (lf 92919001325701) (lf 900809545336029200) (lf 9002983993249698086980) (lf 92919001325701)) (node (lf 57727112241189) (lf 7896071238244798824472) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 105565330604086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 1153040260990173192) (lf 6912794663) (lf 6912794663))) (node (node (lf 96216999387271) (lf 94568939651116) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384938639) (lf 918820093407363100) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 140747891343368) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 1153040261392826382) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517546404981246148614) (lf 6715299469142098378768) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 7084333443002902364200) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 15838961772) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211535) (lf 134152767569976) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 7969885243834116915238) (lf 10000375941)) (node (lf 104464276209814) (lf 109960827043856) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362575901) (lf 100067235512366) (lf 4362575901) (lf 4362575901)) (node (lf 843843) (lf 8707538817509052563464) (lf 843843) (lf 843843))) (node (node (lf 11476770955) (lf 107212584943640) (lf 1153049061244076102) (lf 11476770955)) (node (lf 57728185999369) (lf 117657945423896) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430052551) (lf 105560633147456) (lf 14430052551) (lf 14430052551)) (node (lf 7047028777) (lf 118756651761676) (lf 7047028777) (lf 7047028777))) (node (node (lf 1140973577) (lf 95665028358190) (lf 1140973577) (lf 1140973577)) (node (lf 7583686673) (lf 6420241643651337650206) (lf 7583686673) (lf 7583686673)) (node (lf 1958091) (lf 1107970729880502284) (lf 1958091) (lf 1958091)) (node (lf 16577781943) (lf 135249863294996) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145159) (lf 85771570872336) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015642742935) (lf 864783494948585512) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 828753601303609382) (lf 6510288983) (lf 6510288983)) (node (lf 3440927) (lf 17181491270) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3195245) (lf 1153055656166457382) (lf 4764917767)) (node (lf 95119098552453) (lf 711652309645639704) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 11677630510) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 7969732104954111623176) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787531) (lf 878301993499017246) (lf 1153056759033544792) (lf 112709673787531)) (node (lf 1044936279962452104) (lf 756690506821730332) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12101532535098123534404) (lf 123158724870216) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1071986469458493610) (lf 7305586271203111387150) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 29139004465171) (lf 12886237248) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 98966650126366) (lf 12282405043) (lf 12282405043)) (node (lf 15101173905) (lf 10403086356) (lf 15101173905) (lf 15101173905)) (node (lf 1693417238545760312) (lf 17181098006) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 48932092846101) (lf 6715371526736136437776) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543159) (lf 1008898683024703528) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509721) (lf 972885282054144068) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211569) (lf 135255903092846) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 7969885242734605287460) (lf 1204357)) (node (lf 972878684850651272) (lf 7084333429808762830864) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107875993) (lf 100067101294636) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810525) (lf 1071986464089030764) (lf 1810525) (lf 1810525))) (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 1153055657374416952) (lf 79791760605869319544422404)) (node (lf 100616656707719) (lf 7895990173451506008088) (lf 100616656707719) (lf 100616656707719)) (node (lf 140750441906360) (lf 1008905279020630068) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547813) (lf 1153029265873731592) (lf 16443547813) (lf 16443547813))) (node (node (lf 25839664226315) (lf 11275624488) (lf 25839664226315) (lf 25839664226315)) (node (lf 8707709974640019669132) (lf 810733702350274588) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564270217) (lf 10402988040) (lf 14564270217) (lf 14564270217)) (node (lf 16040911023) (lf 1153012773601722382) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733704834072708) (lf 14362894422) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973625493) (lf 123155906297886) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 11007123492) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 1153052357497307172) (lf 2483101701)) (node (lf 990878240020267148) (lf 819734302656217104) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548459) (lf 11543412780) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348696) (lf 8781289765007005958152) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110511187435657) (lf 89619862257680) (lf 9003074065242245660740) (lf 110511187435657)) (node (lf 31338833174537) (lf 900803493995544600) (lf 31338833174537) (lf 31338833174537)) (node (lf 1026932878649893058) (lf 12214501430) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257831) (lf 1153051256106614792) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745239183) (lf 13087637548) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260750) (lf 10469670940) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13758980293) (lf 10403020812) (lf 13758980293) (lf 13758980293)) (node (lf 7852433461) (lf 1153055654555844622) (lf 7852433461) (lf 7852433461))) (node (node (lf 87421443301511) (lf 8264825971336519286800) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407855654) (lf 95668786282536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 16510050422) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211543) (lf 118760409858116) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 8560262118987189125158) (lf 13221666949)) (node (lf 1351843) (lf 1008885487811330064) (lf 1351843) (lf 1351843)) (node (lf 12953559221) (lf 8265006131814288850990) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 101164197019656) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 756694358065217564) (lf 1153055658313941062) (lf 1155085)) (node (lf 101716168335497) (lf 6346391615862070296604) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 117660629778496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 135249326424076) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9731956873) (lf 900827139937992756) (lf 9731956873) (lf 9731956873)) (node (lf 4362444817) (lf 7527046288075924013086) (lf 4362444817) (lf 4362444817)) (node (lf 1958031) (lf 738675560569667598) (lf 1958031) (lf 1958031)) (node (lf 7986913369) (lf 8707754996888236507156) (lf 7986913369) (lf 7986913369))) (node (node (lf 7896026202252887867526) (lf 6641539514444890226704) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 8265042157312772997160) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401625) (lf 1044926383417786406) (lf 5973401625) (lf 5973401625)) (node (lf 3195173) (lf 134154915053656) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3162479) (lf 7969885253729721565240) (lf 11208302727)) (node (lf 99517413499013) (lf 7379454317788934766616) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581247) (lf 11677859886) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 1153011673687425032) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720901) (lf 107212987596830) (lf 1153055660595642472) (lf 86321394720901)) (node (lf 11745452171) (lf 6715389547731715719196) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125765) (lf 963882477960216652) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429734148749317144620) (lf 101164599672846) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 46732801155093) (lf 963880284506996808) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308953267) (lf 100066161770526) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 882790749048438804) (lf 5839167571) (lf 5839167571)) (node (lf 16577847487) (lf 8781623039076013375510) (lf 16577847487) (lf 16577847487))) (node (node (lf 10330573028832560971784) (lf 8264898028930557345808) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953542185) (lf 7084333445201925619756) (lf 35737953542185) (lf 35737953542185)) (node (lf 123159866687640) (lf 1098986071620747332) (lf 123159866687640) (lf 123159866687640)) (node (lf 3424565) (lf 17181884534) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 9076689887159191650340) (lf 1204359)) (node (lf 1302683) (lf 7895990169053459496976) (lf 1302683) (lf 1302683)) (node (lf 106115288604825) (lf 8265006130714777223212) (lf 106115288604825) (lf 106115288604825)) (node (lf 6241820749) (lf 140753461534830) (lf 6241820749) (lf 6241820749))) (node (node (lf 92918464454791) (lf 878288798419763216) (lf 8707755023276515573828) (lf 92918464454791)) (node (lf 8486322024707362447522) (lf 7084360455804573614104) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 680003) (lf 117659824472116) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 8781541966586139164680) (lf 7449944167) (lf 7449944167))) (node (node (lf 81604190059559036492267526) (lf 810742501865848876) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7449468967) (lf 7527136358968959959068) (lf 7449468967) (lf 7449468967)) (node (lf 1679563) (lf 882790748243132424) (lf 1679563) (lf 1679563)) (node (lf 7584211053) (lf 1153029266276384782) (lf 7584211053) (lf 7584211053))) (node (node (lf 30238650343447) (lf 1335408) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859460757) (lf 7084324435803647606824) (lf 134702859460757) (lf 134702859460757)) (node (lf 103366625961301253300994070) (lf 13154607172) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3227913) (lf 135251071254566) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 8707691956389057855526) (lf 4630618117)) (node (lf 1302559) (lf 7379562399781945344016) (lf 1302559) (lf 1302559)) (node (lf 1564827) (lf 11543642156) (lf 1564827) (lf 1564827)) (node (lf 193520556802136) (lf 81372987424776) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 7379382255801213173892) (lf 9664225296) (lf 1153055658179723332) (lf 7379382255801213173892)) (node (lf 2751766537) (lf 7896125281440327368728) (lf 2751766537) (lf 2751766537)) (node (lf 1026932878448541828) (lf 123157516910646) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 1153055654153191432) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911367) (lf 864786796906020910) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362461229) (lf 6346436652957855711262) (lf 4362461229) (lf 4362461229)) (node (lf 13758931085) (lf 828747552983023628) (lf 13758931085) (lf 13758931085)) (node (lf 134706416615604) (lf 101165002326036) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118207768879239) (lf 6198808649475800924176) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107957911) (lf 98967321215016) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108004270018969750) (lf 882795697320525860) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3490073) (lf 134153572876356) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 9076770953051996094502) (lf 1006706695)) (node (lf 1351717) (lf 1008885488885170192) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 8265042160611307880494) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 127552476479496) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 783712100156727324) (lf 1153049062452035672) (lf 42333143965709)) (node (lf 128105521160357) (lf 711654508668895260) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 918844280784126024) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541313192) (lf 1153012773467504652) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10134659219) (lf 13087703092) (lf 10134659219) (lf 10134659219)) (node (lf 7583834153) (lf 6715398556030482104350) (lf 7583834153) (lf 7583834153)) (node (lf 1679561) (lf 891797947900542990) (lf 1679561) (lf 1679561)) (node (lf 7986683961) (lf 90170020102166) (lf 7986683961) (lf 7986683961))) (node (node (lf 13745439023113) (lf 7526983229984559317008) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 112161460944936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 140748629696550) (lf 5973385289) (lf 5973385289)) (node (lf 3326245) (lf 130857453863016) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3342703) (lf 8781623057767711047736) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 92369177608216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 100067638165556) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 8707610875103090622472) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552868493) (lf 774711505823563816) (lf 1153055660998295662) (lf 112711552868493)) (node (lf 3020201997) (lf 7895981168451274506268) (lf 3020201997) (lf 3020201997)) (node (lf 15638012103) (lf 1008923970718318676) (lf 15638012103) (lf 15638012103)) (node (lf 130307833233612) (lf 129751902421006) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 83418980840614172431630340) (lf 112155823800387) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 7896071241543333707806) (lf 31339638464533) (lf 31339638464533)) (node (lf 1089988771729391762) (lf 1062934734143586324) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16510730430) (lf 91270471270436) (lf 16510730430) (lf 16510730430))) (node (node (lf 101715094462601) (lf 6641602564839673528336) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639465) (lf 8264925065921484406828) (lf 3825639465) (lf 3825639465)) (node (lf 778333) (lf 1062958374113345606) (lf 778333) (lf 778333)) (node (lf 3408183) (lf 7969741127546529169444) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 9002983975657512042532) (lf 1335435)) (node (lf 10478020865789331144716) (lf 6715425569931664982032) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864792845495894168) (lf 900814490990870572) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101304989) (lf 5534662808028219293704) (lf 15101304989) (lf 15101304989))) (node (node (lf 110512261111943) (lf 878296495001272336) (lf 1153030369411907652) (lf 110512261111943)) (node (lf 1384489) (lf 7084369463003828371480) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 7379562420672666271798) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 8560262102494514708488) (lf 7449927751) (lf 7449927751))) (node (node (lf 87420906365067) (lf 918828887084204067) (lf 87420906365067) (lf 87420906365067)) (node (lf 96218744414351) (lf 105563585773596) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663115) (lf 1062934733338279944) (lf 1663115) (lf 1663115)) (node (lf 16577896691) (lf 1153030365788028942) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836371475) (lf 6198790635077291409424) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759956) (lf 8264916056523206393896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415315) (lf 14496784472) (lf 135804250415315) (lf 135804250415315)) (node (lf 3195149) (lf 118759604551736) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3539287) (lf 8707745999584586399782) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 105562780467216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 855787295240175770) (lf 810743597954924590) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 140752589652184) (lf 8707529810309797806088) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 7379454317793767399556) (lf 878297595049787416) (lf 9002983994349209714758) (lf 7379454317793767399556)) (node (lf 57727112224777) (lf 83570400591896) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027664485213765386246) (lf 918839882737614912) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7584161895) (lf 8707538819708075819020) (lf 7584161895) (lf 7584161895))) (node (node (lf 6420178585566483398790) (lf 918841538044854318) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3154452497) (lf 756691604454309918) (lf 3154452497) (lf 3154452497)) (node (lf 130305886822541) (lf 1044920335097200652) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986667575) (lf 127553281785876) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 6715317483540607893520) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802102669463) (lf 100066832859176) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 1062939682415673380) (lf 48934106603593) (lf 48934106603593)) (node (lf 3473693) (lf 127556637229126) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543626759) (lf 3211625) (lf 1153049059096592422) (lf 1543626759)) (node (lf 88255274378863047984037892) (lf 7379400274593406222360) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 918829989012013102) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 135249057988616) (lf 1990891) (lf 1990891))) (node (node (lf 80999653353768227677749252) (lf 10469531676) (lf 9076870059731589120088) (lf 80999653353768227677749252)) (node (lf 1044936279962468516) (lf 6346436651858344083484) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745221) (lf 109958679658568) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960235) (lf 1153052355886694412) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 12214362166) (lf 14161207443) (lf 14161207443)) (node (lf 11216124825265393434640) (lf 95668115193886) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1646737) (lf 1071941932995690510) (lf 1646737) (lf 1646737)) (node (lf 7047159865) (lf 108861718052886) (lf 7047159865) (lf 7047159865))) (node (node (lf 48929945346057) (lf 86871082516496) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813337) (lf 11274977320) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287234073) (lf 1071957876786708536) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260711) (lf 130857722298476) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 8707908139066776682552) (lf 7305658333200028598407)) (node (lf 30239724216359) (lf 7527046284777389129752) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702584) (lf 7896071253637961613364) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 9002839845076273135624) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552966797) (lf 819747494782369827) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 7084333436405832597532) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147913) (lf 15033172052) (lf 128106595147913) (lf 128106595147913)) (node (lf 1067481769849749676) (lf 17181032462) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 86321931657349) (lf 13691805772) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 109961766567966) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 738675561106538518) (lf 64327135043605) (lf 64327135043605)) (node (lf 3187075) (lf 127554355527716) (lf 3187075) (lf 3187075))) (node (node (lf 119307280490633) (lf 7527046280379342618640) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543129) (lf 7527082324569524437036) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608356753915930) (lf 140750777180230) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211577) (lf 1153012775078117412) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 1153022670682914852) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 94567664025616) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107974297) (lf 7084369473998944649260) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728667) (lf 1071984265065775208) (lf 1728667) (lf 1728667))) (node (node (lf 79790579942186610048679940) (lf 3187075) (lf 1153051259327840312) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 6715398552731947221016) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231151800) (lf 900818889037381684) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 8707745983091911983112) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980775231620) (lf 107213658685480) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763674276) (lf 7084360458003596869660) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502109321) (lf 698134917183275016) (lf 119310502109321) (lf 119310502109321)) (node (lf 1958123) (lf 7305658328797149446158) (lf 1958123) (lf 1958123))) (node (node (lf 702645114753925252) (lf 688195) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 99517816152213) (lf 8265105202209998159902) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400518164) (lf 1044920335768289302) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3293443) (lf 101166210285606) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3391821) (lf 1153049058962374692) (lf 1089541)) (node (lf 103914386137229) (lf 98965710602256) (lf 103914386137229) (lf 103914386137229)) (node (lf 1007679) (lf 963864884029325356) (lf 1007679) (lf 1007679)) (node (lf 6376054815) (lf 7969633025762309292040) (lf 6376054815) (lf 6376054815))) (node (node (lf 110511187370117) (lf 900827137522073616) (lf 1153040265016705092) (lf 110511187370117)) (node (lf 3825541159) (lf 8265006119719660945432) (lf 3825541159) (lf 3825541159)) (node (lf 97926681115941660810297348) (lf 109963377180726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 9003056017858387312648) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956871) (lf 107213927350316) (lf 9731956871) (lf 9731956871)) (node (lf 855780147877691534) (lf 112160655638556) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59929625468941) (lf 698136016963354636) (lf 59929625468941) (lf 59929625468941)) (node (lf 16309182643) (lf 9003074035555431710734) (lf 16309182643) (lf 16309182643))) (node (node (lf 87421443301523) (lf 7084234350616960499728) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772698647) (lf 7379481348182792060968) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 15838699628) (lf 135804116164807) (lf 135804116164807)) (node (lf 3244303) (lf 135252279214136) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 8707755006783841157158) (lf 11074117765)) (node (lf 104464276209806) (lf 918813494458548240) (lf 104464276209806) (lf 104464276209806)) (node (lf 4094074925) (lf 7379562416274619760686) (lf 4094074925) (lf 4094074925)) (node (lf 843811) (lf 8781325793804024987656) (lf 843811) (lf 843811))) (node (node (lf 13624254603) (lf 10939990040) (lf 9003074066341757288518) (lf 13624254603)) (node (lf 101716168335525) (lf 1008889886931681304) (lf 101716168335525) (lf 101716168335525)) (node (lf 118210990497927) (lf 12885590080) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807456308923179341512744) (lf 127552744914956) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140957193) (lf 107214061568046) (lf 1140957193) (lf 1140957193)) (node (lf 4362444841) (lf 6641602572536254922782) (lf 4362444841) (lf 4362444841)) (node (lf 1663119) (lf 698139315632504846) (lf 1663119) (lf 1663119)) (node (lf 16577650871) (lf 17181081620) (lf 16577650871) (lf 16577650871))) (node (node (lf 6715326495144419672198) (lf 6198817656675055681552) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 105564391079976) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348761) (lf 882796796832153638) (lf 53332287348761) (lf 53332287348761)) (node (lf 3490079) (lf 127557845188696) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 7305793459875714990136) (lf 4765048839)) (node (lf 125905692598437) (lf 8264852997332330070040) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 117659421818926) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 8707601867903835865096) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049483) (lf 878307491057238046) (lf 9003074085033454960744) (lf 95118293049483)) (node (lf 11745468587) (lf 92369446043676) (lf 11745468587) (lf 11745468587)) (node (lf 12101460469257547055112) (lf 13422690376) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1941613) (lf 1153003977508569102) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509587) (lf 12885450816) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148170899) (lf 7527091324072197799966) (lf 12148170899) (lf 12148170899)) (node (lf 15101141137) (lf 738675560972320788) (lf 15101141137) (lf 15101141137)) (node (lf 17249001711) (lf 7969822184643240591382) (lf 17249001711) (lf 17249001711))) (node (node (lf 48932092846089) (lf 7084306408210998558736) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772715033) (lf 123156577386536) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441666201) (lf 1044942876092203076) (lf 119311441666201) (lf 119311441666201)) (node (lf 3244337) (lf 17181818990) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 8707755005684329529380) (lf 1335429)) (node (lf 237595) (lf 7379481334988652527632) (lf 237595) (lf 237595)) (node (lf 106115288703145) (lf 7527136367765052981292) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321749) (lf 1099008061853302892) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605869320014209030) (lf 107214463729699) (lf 1153056756886061112) (lf 79791760605869320014209030)) (node (lf 127004935774343) (lf 783709905562746904) (lf 127004935774343) (lf 127004935774343)) (node (lf 565315) (lf 98963563380788) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 7969885227341442498568) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603766799) (lf 13087604776) (lf 25840603766799) (lf 25840603766799)) (node (lf 1062952877763625100) (lf 98966515908636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15638012041) (lf 738675560167014408) (lf 15638012041) (lf 15638012041)) (node (lf 16040911023) (lf 7969822180245194080270) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733705035423876) (lf 15033720928) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 134702591025317) (lf 10604118046) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 11006861348) (lf 65426915254295) (lf 65426915254295)) (node (lf 3383707) (lf 129753513033766) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 1153055656032239652) (lf 4630585349)) (node (lf 990895282651873428) (lf 8264961079325340647440) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548443) (lf 117659287601196) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348696) (lf 9002650693891923230728) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261177481) (lf 107212048302096) (lf 1153051260133146692) (lf 110512261177481)) (node (lf 57728185999399) (lf 8265042148516679974936) (lf 57728185999399) (lf 57728185999399)) (node (lf 918844288368394372) (lf 8265105215404137693238) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577847527) (lf 9003083039456151584776) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911371) (lf 810743593928343587) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664227982) (lf 117658213859356) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906480331) (lf 9396248588) (lf 15906480331) (lf 15906480331)) (node (lf 16443654372) (lf 1153056754067488782) (lf 16443654372) (lf 16443654372))) (node (node (lf 100615985504407) (lf 684626315713904656) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855638) (lf 7379508369780556333096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270019068102) (lf 2097307) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3277079) (lf 127556503011396) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 8707836071577133973542) (lf 13221798021)) (node (lf 1368227) (lf 79172354080784) (lf 1368227) (lf 1368227)) (node (lf 12953559213) (lf 864786793483468846) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 107761266884616) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888523) (lf 878294296783290396) (lf 1153056757825585222) (lf 24740957888523)) (node (lf 128105521160359) (lf 6420178592157042720796) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 1008911877164236864) (lf 1646665) (lf 1646665)) (node (lf 128108541542568) (lf 17181016076) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9731940489) (lf 12080021539) (lf 9731940489) (lf 9731940489)) (node (lf 7583834157) (lf 774706002963824670) (lf 7583834157) (lf 7583834157)) (node (lf 13624729743) (lf 747682759824424974) (lf 13624729743) (lf 13624729743)) (node (lf 7986913337) (lf 9002983966861419020308) (lf 7986913337) (lf 7986913337))) (node (node (lf 7896026205551489900678) (lf 6715326490739862650896) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 900812291967615016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 1062940781927301158) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227941) (lf 135254426697816) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3244399) (lf 1153030368606601272) (lf 13355786375)) (node (lf 125906229502117) (lf 756688305919426584) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 7084369478396991160372) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 7231871349203642138632) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743109) (lf 107212987826206) (lf 1153056760107286632) (lf 95117487743109)) (node (lf 15772016811) (lf 7084324429206577840156) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 117661435084876) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016382146554406048989228) (lf 107761669537806) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 29139004465157) (lf 109964249923656) (lf 29139004465157) (lf 29139004465157)) (node (lf 16308920467) (lf 7379562407478526738462) (lf 16308920467) (lf 16308920467)) (node (lf 7718232147) (lf 891797948303196180) (lf 7718232147) (lf 7718232147)) (node (lf 17181884654) (lf 9002983967960930648086) (lf 17181884654) (lf 17181884654))) (node (node (lf 84122774184073) (lf 756683909751963664) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 7379481350381815316524) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311374549144) (lf 1107993270875504708) (lf 119311374549144) (lf 119311374549144)) (node (lf 3506485) (lf 6789149506826970382372) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1153030367264423972) (lf 1335431)) (node (lf 1269907) (lf 8264925050528321617936) (lf 1269907) (lf 1269907)) (node (lf 864792845495992488) (lf 864785693971841068) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6241820701) (lf 76974940848136) (lf 6241820701) (lf 6241820701))) (node (node (lf 110510650499207) (lf 756694357259911184) (lf 8781541999571487998020) (lf 110510650499207)) (node (lf 8486285992611741450374) (lf 7379508360984463310872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 1008905280094470196) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 9002902895471056437256) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961376916589078724614) (lf 810742495423397932) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7449600047) (lf 864776895999770652) (lf 7449600047) (lf 7449600047)) (node (lf 15772262603) (lf 891797947497889800) (lf 15772262603) (lf 15772262603)) (node (lf 7584211049) (lf 7969885230639977381902) (lf 7584211049) (lf 7584211049))) (node (node (lf 47830836387863) (lf 917571) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 7379472340983537303592) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 13154345028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293449) (lf 17181229094) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 1153022670817132582) (lf 2483200005)) (node (lf 10551816850382935736334) (lf 864770298930003984) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1466539) (lf 7084360467899201519662) (lf 1466539) (lf 1466539)) (node (lf 15101305049) (lf 6051198663690790535176) (lf 15101305049) (lf 15101305049))) (node (node (lf 7379454313395251101828) (lf 13087408144) (lf 8560262136579375169606) (lf 7379454313395251101828)) (node (lf 7046766629) (lf 112160387203096) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 12214730806) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 78074720927756) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480967) (lf 878307492130979886) (lf 10671480967) (lf 10671480967)) (node (lf 3154485265) (lf 6420223629252828135454) (lf 3154485265) (lf 3154485265)) (node (lf 15906611405) (lf 882790748511567884) (lf 15906611405) (lf 15906611405)) (node (lf 134706416615604) (lf 107762072190996) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118209782161559) (lf 6346382602065745772560) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669491) (lf 7527091329569755938856) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108003719927611542) (lf 891802896575283236) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3375389) (lf 135253084520516) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1153040263003439142) (lf 1543577607)) (node (lf 29140078370853) (lf 123154966773776) (lf 29140078370853) (lf 29140078370853)) (node (lf 12684992669) (lf 900815590502498350) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 129751499767816) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 878297595318222876) (lf 8781713147352444665944) (lf 42334217707533)) (node (lf 128104447385737) (lf 7895918118056491204636) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745223) (lf 918844282663174216) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108407095464) (lf 8707691942095406694412) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 12013707411) (lf 878307492667850806) (lf 12013707411) (lf 12013707411)) (node (lf 7583637521) (lf 7379481342685233922078) (lf 7583637521) (lf 7583637521)) (node (lf 1843405) (lf 972862741193359374) (lf 1843405) (lf 1843405)) (node (lf 7852597337) (lf 91269531746326) (lf 7852597337) (lf 7852597337))) (node (node (lf 31337759301653) (lf 711647911599128592) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 963862685006069800) (lf 1515577) (lf 1515577)) (node (lf 48933972287513) (lf 882806692436803640) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162407) (lf 134155988795496) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 9002983986652628320312) (lf 11208417415)) (node (lf 8412526037914533249156) (lf 6420241640352802766872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564847) (lf 7379562419573154644020) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 9002758780282980319240) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049477) (lf 878296496611885096) (lf 1153056760509939822) (lf 95118293049477)) (node (lf 7315234853) (lf 774704905331245084) (lf 7315234853) (lf 7315234853)) (node (lf 13490512009) (lf 117655261069396) (lf 13490512009) (lf 13490512009)) (node (lf 130307833233580) (lf 130851414065166) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 86321931657363) (lf 112163272949836) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864357) (lf 864777997390446622) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 1071941933398343700) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248821441) (lf 101166076067876) (lf 17248821441) (lf 17248821441))) (node (node (lf 119307280507017) (lf 6715389541134645952528) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825639449) (lf 783720900679024684) (lf 3825639449) (lf 3825639449)) (node (lf 761939) (lf 1071965573368102982) (lf 761939) (lf 761939)) (node (lf 3424567) (lf 8560036937906308562980) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597579) (lf 3342663) (lf 9076770951952484466724) (lf 1597579)) (node (lf 10478164980977407000588) (lf 7084360451406527102992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516157) (lf 918828887621337132) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 78074452492296) (lf 14832738461) (lf 14832738461))) (node (node (lf 84122371432581) (lf 783715955024183312) (lf 8560262135479863541828) (lf 84122371432581)) (node (lf 2751782949) (lf 8264961083723387158552) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 7896071254737473241142) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 8707836055084459556872) (lf 7449927719) (lf 7449927719))) (node (node (lf 96216999387275) (lf 918828892922937388) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971431) (lf 900805693018800156) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 1071941932593037320) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 8781623034677966864398) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650327047) (lf 6346364587667236257808) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002839869819446395028) (lf 774711502401011752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 14496522328) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244301) (lf 127555697705016) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3211609) (lf 8781532975879558823974) (lf 10000343173)) (node (lf 86441664369572064459407374) (lf 900799095949033488) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 98967723868206) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 8781316786604770230280) (lf 843877) (lf 843877))) (node (node (lf 1138699) (lf 878307490654584856) (lf 9076770970644182138950) (lf 1138699)) (node (lf 3825541129) (lf 10201235480) (lf 3825541129) (lf 3825541129)) (node (lf 12027736542807803314182) (lf 112163071557696) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584161865) (lf 90169349013516) (lf 7584161865) (lf 7584161865))) (node (node (lf 1187857) (lf 963877534318641198) (lf 1187857) (lf 1187857)) (node (lf 7583686697) (lf 8264898036627138740254) (lf 7583686697) (lf 7583686697)) (node (lf 130306960629901) (lf 1062934733606715404) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577880279) (lf 129752305074196) (lf 16577880279) (lf 16577880279))) (node (node (lf 100615985488007) (lf 7084252365015470014480) (lf 100615985488007) (lf 100615985488007)) (node (lf 100617327796375) (lf 864783493069537320) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 1071946881670430756) (lf 5973401685) (lf 5973401685)) (node (lf 3522845) (lf 130855172161606) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3309929) (lf 8781713119864653971494) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 8264843990133075312664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592287) (lf 112161863598126) (lf 4362592287) (lf 4362592287)) (node (lf 1925315) (lf 17180983304) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017446539126980612) (lf 13087506460) (lf 1153052360986968152) (lf 81000834017446539126980612)) (node (lf 1044928033423917192) (lf 7084306414808068325404) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933166948361) (lf 13422461000) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726091) (lf 81373390077966) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161132302352) (lf 7084360459103108497438) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 1843345) (lf 1098963530759962638) (lf 1843345) (lf 1843345)) (node (lf 1693418338862825528) (lf 118757322850326) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 48932092846103) (lf 6346436645261274316816) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655861) (lf 8265105207707556298792) (lf 3825655861) (lf 3825655861)) (node (lf 6510288921) (lf 1098979474550980664) (lf 6510288921) (lf 6510288921)) (node (lf 3309863) (lf 134156257230956) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3424633) (lf 9003056044246666379320) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 8264916047727113371672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 141300197744825) (lf 8265006135112823734324) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 1153022668803866632) (lf 16443580645) (lf 16443580645))) (node (node (lf 6346382602072256233604) (lf 878307491728326696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 7379481341585722294300) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564270277) (lf 917588) (lf 14564270277) (lf 14564270277)) (node (lf 130307430383788) (lf 7231862345302922264590) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 99516339658901) (lf 117653516222531) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 7896125284738862252062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 747682760361295894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3195139) (lf 129753378816036) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007061) (lf 774698306382430224) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825541145) (lf 810742496564248620) (lf 3825541145) (lf 3825541145)) (node (lf 1810643) (lf 1044953871208480856) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 7969822192339821985828) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p36115 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49e60179250a4ef092c35183ab050949ce0269272a4eb092c3528284a3331ab48cc52738a0a12ca8f9c24b03b60e9c8f9808ea4e30c4c141526f8922092c3528285098249b61d2926b8b121d22934c79924cf1ffc40f908aa4cb01148d9526389221a842c584c0a4c311e48d5525fa2ba2062927d24f0fc149763a486af234d496e42387dea4b3471c42d5257862a0a0a92ac6f724a719743975251891e19dc2bb84a6a49f1ffc40f84bea3b7126427891daa49b1c743458666a49715e425352498be613142f652478d16477288bc497222d491635085910981490e0468797908e1e5a1e9c6b500de13321e8c3d108620f4a920c03d0292486a91fc67f0da546de12491b6a47b11b489f523b839a072c006812b016948e63ed87a790f21e9a91bc6630cae48d62d184cc90e3003400481c68fbb00240e447af834a1f7443887ae87470b6428880ba873f0e8c215839ea46713142d7515b80f6456a8b2c47722c948c628086810d993cd622084431809073e0e78f3503c63e720e7c1e103ce3cea0e5c1cf002a072a917cfeb1f0a0dec7a34739849a011c13847338e72193c39946ff803603a488f46fb8dfe193437d522d8a1a18f2915c72d198d48a606180fea44f04c4012429b88e211d414d522588de0f2a911c665004948860aa81c890c31ffc430477d8efa216a12ec24900660bec12e521f82aa062a90ec0c30279486e0618102a4331c7439a5131842a44c43055217849e485635b829aa42711a48b45211885a10cc24447f791021fda907c4970d1612d2906c307061e0ba4080424788ea091a118c2130461482e0618100a41308641098100a40f09441748024a3c7016c8f15205a21210540c2520387520a12900c4690905205e3c8877d8efa205c25f50e1802e199a845c6a5097f124425f44ad892e12b283cd08b0eb21d5c83c508ba1161d7487051ff8922019c26051fd80b2019c74b51fb86ca10f28fcc74f0e9a41c28fbc42f08760c128fac24f0d66199a8f9c28523e3444c3c8459f82ba167c2ba51ef859a1acc0368296a3db01a48da51eb944e1cb452851e981161f363e691e791121e4a3f3c8790fcd479636382832226216a3f1c8870fc5478e24884bf0116478640b88870f21477e1738326905f220441751dd892e141c8edc0430965476633387230c15475e3148778a3ab0924019867104c1474e28286cca3a31a9c36751cf9b5a36743aa8d92a39b0ff41f58ca290ff111423e478b8f1621fa8e5c33f15cd129624784a48977124425d51c98f96471e4438816a38b47147c6829f1ef9471615b82ab1ee9470e124825ca38301ac05a51bf8d4e1b328decdad1b3a1d446d051bb8f3e1f3a8dcc71f0c1546de1ba8671006e097a8dac2e7019204f28d9c155030d042623c8772820b04140058108a23311c488c51b18e8e1dc28d7c21108c6065411d51ad90a2214c40351ab842a09128d4c60f0b9e18aa8d3c777234b11b43b951a38c4e08440cb8239091b165c0c7c83b0f8906260c4800d031d122e12680410d1a0e3c1698276817b1234214848a817702f400480baa343013425747818ae6152c2d8477f800e1e043bf519f8b56182a3d9c8810f65467623b8774a3371a042565199849e0ee41678298a32f19c412e517d893245f28cac5491ded464e2d084cc863b032418e813ca3230db421e518f86ca0f328c6c04d0315462e0aa81cca313125c126804f004921b6443886ca30f150c2d4860aa30b35743055183a2fe21728c0c68f009e12c2409c847102545fe44487cca2fb168c27984cca2f7055c21e517980960e5c0c547d58b421d223c4c7890fa9032e10c80caa2ef0994012516b8a961524196478d8f9218c43c688548f8345ac3e0517585361acc35b8774a2e7093c14d517182b6071a8b7c155038d440630e9100a2db1c4409d832ca2d72234424516985ce0cb28b3c4152285091e10a813b048d455e1099156a2cb1c443b95163849e1ae414d516188a21222408c8110f3f21e43cf5155842645523d4c8710f51219e43c8866a2bf1c7439747f18f1a1fc28aec889101d456e35c8298906f223441b51598f72212a41dc78b1075455e30f915588a208c28a9c813108e1f4a8a8c44f224520fe4078889107d440e30f9102a29f1fb444087baa29b1b7437b514b85ce0ca28a4c6a90d99451e17386f304ce0c1a36bc6d70eae1d647ce46d79f3e1d6c7e346d58daa192c36b51459f4a3f343ae8fd6a287113c2415141882a120a89fc411220d0cc621b8330a27b03e4118513b84a2094c21e512385ce0c2a521d12314860d3460e51398e9a1d2c7e35137840a0e14105513590061ee644587b8a267098c2298304a263057412247eb91161faa897c49b093a182a452c8a7114a0092896c5bf0ada160a895c56d0b2d44a61b2912785ce114c21e512582c207a2891c34f06b227ea890c45502fe08ba3c7c78f106e165a88fc231045a11540c5511d86c60eba88dc40d0415446610a81af0489445e34584b2a22b1f2c889c8870fad20263c6880890af1df442b8648a2230554012510f842a091a886c801221722343e047c790a61f1a884c40f220f1134241510588a60c1a881c21301fa440622b8230a1ff197432a8215048a06c40d78748845f084c11750fd841e184c22282208c6b0844312845f047518ce31a85f50c6543ee372843b0c15) (ReplayFast.packedGroup 6 0x4cd618f843ca667195437a53318dc64cbe06282f0a65b0a9c429532b88d61222408c673018200d417c80df10221292994c46b221d4c9e35393258cfa1b3a991c61f26114c86239843ca63f1ee487e531d8d0e12d21dac3b503994c6e8e3908a910f1b7444353198cee129a98bca6d1796065c59d53158cde465a989c3130505190614187db222621bc42d86410e094c4616880b88f071e0c08c530f80861a04258530d86ca0e6a946c31325194c2e35486d2a61311441175307874e499a515ca2b03462902800c36702bd3fde168806d016d3fbe7fb900105563fba3c1c7a70f05497e92f84c0a60b01bc91d530380864c0634092a4a5ff146406552fd9b6e182a97dd2390cde00e442e915d094d4bbe02f83130d320a0a91cc66f0d8d1ac635884cc8237017c18982832472046a96ac06125451f863f0908aa5931a1c25852bf83ee17ba959c0e100494a8e84586a506261f8294cc61d04594a3608c923905051f8640f87e105053fde16082a71fed49c63598296a4df11e488740078f52001a926c1c9039a11c488752458d72133291dc6ab099947e6033926ea3e7076494c51e580e248ea8e9c2ad23e5447e109911ea32f1a648f251758cd64b228a2c5e1254544f612791748daf1b5c8a2488d80aa4b52445c715257d222602c9270910f125c926488180ce4a3243bc4912489214e03392b290a31d2c8fc48478492465a422c68123a508861078220846f084411b423d842208f2421c61f2279096e124825a84c3092413042598492096212fc24904bd088e1078222844b083c112421d841e087210fc20f043d12a624784a8847f084411f423b842208ea11cc211047109fe125827e89831244260428384960a0a140c24b0501130e24884c29017137497747fb90161fea3e4c80b0f911efe40587be9067214c42847ff90a620ca3dac8530f691e663ff87988f0f211c3c3481d908e20723d0c8470f4120ae43b882a904b21dc41248239102208a3f6c8810fd91e164458784904f222c4134841911a21023f9c88d0fe51e76444879c8ef7221c3bd45fd908a17f2420c8410bf91e1642185fc800f1e1400347838f06001a3bdc77b000d1e1e3c38006a4ab1a1492a485980c2216291bc079246d0e8e10083a2a4eb019c93a43d389320f4a14dc24f053547be12791ee84bb19d412e459f893a167a845c067211546de15d91b6a343125c8d052f988d2450a8cdc497233545f603c917c863b01cc18e5101842644020afc21702bd0bc612882f0852f093c14b4295849e0a52115c213045508b6109822c8467084c1194279849a09e213bc24d04ed09ce126827284eb093413a4293849e0a4a257c497095d12d624b84b4899b1264266437184a60dc22bac49d0ae909c61268270848708541214241842a0902258c49709614b0e35a92c2a33301dc8cc51b188e646c28b1c07b22c5460624b9180a5ef10dc21983cca5eb009432c8296a5e7069c012430f823a0092184c309085a0c3a978c68b23b5492e26e924aa5df00e492551e585564792976c4fb093216841e9438b8d0e0e2a894c46f22514bae1b9818aa5d301b416692808fc31ffc3f052c985824b228f2c24b062a1c5c8f25259a4b21b1a973c6050b6d4b9612783bb0d6e0a5237fc61f0dfd4a061279280a5c7212c416c88b1059492e247866f24954b5e24892d6a5c3092c18d8282894f123c253428584960a1290ac14101150f2603b824f0792485296fc68522bd4b7634b84be8c831904363515b849e456a96dc02b03c6023296cc13300494b5e2c684c0a4af092c92b515b8772456a96ac69924e14b4e33786950e2e1b1a968c1470115480e38e868b24054a0635b9280a59f1b7437a48618f32218436352cd90c21e62965c71123394b2638c86c6a58f203c04652b983f64ae2962d1f1010d48d603c9234a587126403c85ad09994b0636d87150e092196444886490f3145430547a3910e1e8a437c87910dd4afe17c86730a4a4a523d7c05b03aa054c3d752bd8fae0d723d7c3ab0b221ebc93a435f84960d7a95dc1fd257300fc05c48758e0a1f843ff8874a4e71a0493944b3892e012425952838d564a0a95bc15303b215e401c8174a4e3092c1549270a56b1e643ff881f097b124425e52b3874e49d2958c1fd255f00fc05a52ad88da4422933c06724ce49d2955c24f22b54aa60f780b8a52f019c94b5267a4ce1f82953c67f23a14a9624b84b2a5471a94033849107d6173493a925b09814a8625f929f82321e9c40d529d8cfe1f8e35486ce86bf0a0c1af87d78fc61f5a927c6a500ce493a94dc467079610ac24152858d5a0b442849284a53300e42bc8153094e069440687ab910e1eaa945c6050b5d0e2e24b804925150e161c5838508794a5e931925b012149a6934808c8123092c04852958db61bba949c39103110916122921ca523054c0d252358d56126427c9234a51f196432d8024a51b12441d5924524ea496e92d881ca51714f425852838d024a0a944c5a70c15464e24c86a909f2464a943c69d0e09216634e84be878f016c25f43c187820f1c21e4649911221643244299849e0a62942c6810da5480e1c8873481231a8c901408f8dba1be2000c08f00020242941c4ef0d994a061dd8298a31707c48c55273892e49ca93fc6a523c549f692986f4a3cf1ee43e1480fa3ce203a93dc2270319)) (q (ReplayFast.packedGroup 6 0x53be143840d05c520163fb8804a9db09441278326a9d7184ca2354e98376070401254e78be616d2a72c2ed0659070e23881c3235506be23881af0481538e0d891aaa9c311c40df8240a9bf184ca6654dd8c265334a6dd1590c5d536630994cd29af456431854d581f208caa69c23d29a31f0431754cf8216154a973d2e70aa5533622580d30445532e2ce860aa99315b42e08582a98f05fc1cf54c58996154a197c71106570cbc219832aa9471154a5154c381560b92a60c28707a152a63a394a898e30fc41f28c70a97f0a1c97bd2f7065152f63418278a977187489054b981e608b2a57c46d0eee52ba11fc363047d52de35b8294a96b15cc0af54b388d24502a58c03f016d51be30e8451045e11b43bb946f090d52be2268411090d52b60398292a9574b0c92283cca95306dc1e754a78fe21d921c0c44704ae0fd41c054a58a3a032aa51c17f04555286234913e8e6b1a1439a86f8a93f055c0c5549d8e4615d2a4dc5d1155952661dc807722dd525e2268486a92b01dc14954938e761d8aa48c2870651523e216842908560a1c19487670799523630785d10c55522e0799156a91317442c154878ada16fc2cb47f18fe22212090c51d024152161489224a68f119c9a354838812120aa40c62b110720cc441546188ae03c4115817702fa024c055920728c151ee077947aa8ff0b9c096871108ee0cb2838c6c120e151f635686cca8f7038c01241218242032aa3cc26305b551de34392a4a8eb1fc441a5473851a0f2aa38c61d220208bc02280e702ee0092a37c1ff0c7951b613d83ac847f118c31381a30e7a08fc1d7946b8fee1f12a34c6b30529519e30e822ea8c7115ca3154658f7e20d2a31c61d28495186078822b06160c140be945ca8bf0c14a2ec68904ed516e20a8099041551660bf839ca8af098c1cd543b889e50eaa2ac72d0ec1514e2f2863ca8a31cb466f544f8bca132c0da85b4a89b20cc315544b87221ccaa18c475286151262e28632a88f05a411054458742510e21b8306a883120c2198306a87f11b43bb8488a87b318c2508c56a87711a4244543988d20cb2a1bc61d261150d60cc83aea85350a42955433888e185406d822582e60892a18c129221d50be20a80bca85b1ddca15c46d22c150a641587bca84f1e2c3b2542581e208c2a11c7b90f615086343941f860a507617586f4a837197437a541988ce100c8835417809609c2a0ac287064d504e3418272a2ab18748aa54118c3a08c2a07c4670816121a8f0c05909b21a9404691e10981503633d938aa60b13f498250ad8cfe1a04856540b80aa0514043540983c24e243e68000845301140c682130452182a888c0712221501e3528282a80b4e2c0a391e8a807055c1b85401805a051c8f493d8a7ff051c00053fd8d4e1a0c36853fb805e079c963d2c724a14fe634186cea63315f498c53f7827e478a9fac68f09fe12ca9a5c073269549ee022927b031a44ec95947358cba1cd29f9c791222622329f8c02b09be4da29f7c04704e94fb61ba8258a6a713fc9a953eb856a19e41bd808727d31f3412f53ad80964eb2975c67b25d54f9e33f82cf23a14f9626786cca4f7011493d53e38d1e013c9ae53e180ee0ee414c53df80961a341cb8276a7bb012425753db828a478a99ac4ed095d0c8e1919334a7b319c49c553d78d1e013c25a53d58d2e136c01693d38ce24f0a9e8c02923c51b8e37182f0a79f00bc04653cd8ce21a5438b937327154856014805524294f2e0aa838d03154f2627f92a4a78f0b1c8ad53c58b4613b492253c390c2022a9e0c68f009e4a929dfc543277b166c305535580924d520bac17504bd4eee27584b2a7731a0428084b2a76f013c9af53b5809a445a9d9c02f23c54ec628f919aa75f13bc952535f85964d7a2a7c54f0c15495e34f9256a75b0b5434193ab871a09da9d4c69f11114e8e1bb93a2a74f19fc36653a58cf612929d1c67904bd2ebe1ba8baea743145c37247a986ca0f3a0bac7a902e94d862bc9360a73f1a7c141539da3e20a0a9cdc50b0da913e635584f90da54e6635686d2a72f1ae414b539580aa21648f08088a72701b405c53918f36037a92cd259097d4e3e02f9384a71b16242f5538b80660bd48e1538980720dd412f538780c60e9c14253858182050c9465383905e17f29c0c68d04ed4dfe1b2846f079d4df60d5815ea6f70aac1898ba6a6f301ac0fa80b8a6ef0b5c020806d26bd4dd63418274a6e745fc42e86c6a3b71a048ed5371807619ec9b4837526df20543c4825ea6db15e417a9360a6d7019c3529256a6d315e42535367a6361f2a9b2c2b709ba4d821afc05f06261a641af536380820c229b0c67b2386454c253535f8d5a1a0c9aec299052e09dc894827494831a3c13b49d3948226a40cb89d2a6b7113c241843306154d6602184aea56f010413840078072123c0a98007256d1f468bf83df04bd1ea63d487d097730f5c1e883a717714d5e0bf84550c3e08ba9aac535095d4d4e29a8568a5d700ec975825ea6a31a641588282a69f1de423f87748fc31a9403383150fc14d3619286b322e50c3e0aa830f24414d2e1929270a69300940dc813ca5af019496b53478816120a9a2c2ff0dc24cba9a1c51f0de94d062338484a67f18bc3c2884aa67b018442c8319253d4cee0aa918ca6730d941cc46d98db21c1299bc6b7052d) (q (ReplayFast.packedGroup 6 0x34ec02693c5248a458c6948d2b0b120e9402b81d525213476217843b06162e7a050c0a11a59249e10c82151c1d0286301860911a2010c2a0842f08760c2c43a8da90e2a4dd410c8215124e028412e87cf10ce1f9c445893d1c1e354a49ec31902860d72050c043043208546da852517e22e6418c80a1027a3532493c0430e2a249c4928db4924f0a7402182b7053e249c2928de71222371a493c7151845244e0528d7702d629f243ac8751b512446356829690eb180c3048219042e46242a088d1008210bc21d830b0db61c5448889131a6e341c33988751a660a5c34986ad1a7a0b0ca7d4875855221d2489c71505f2244c492c5251845244e17c87151a2a244c6e382970d5a379c1618b9e92270c541548b9092231c5402580410432085c8c48027053a09a448882f9122634546b68147124a371c18a869f00b20d743eb8282924b0a7410c821723120b1c1658dd71bce078434a892522ea4b349ff4925886a10e426784db09c6378c6f29163248a1ae48be891f8b420f3a489c2f904261494339888b17e22bc45fe8869062a204c25284a902e635a468582cb09c235ca488c29d0e2a1b6c0208219042e462469b8d070ce621d469982cb1a7a1a54a7d4875862a1a7c02c887505052346217843b0616182410b84350c0608644688911049a09548c49511004a150448f892505f2244c6a08d3306521c5418a8946924b126430186090a8210ec10984351a7e38346f48df5124a0ca46e78315127a036c46b49258d3a00d414e82c905963474702814709aa016c0458717259a48e248fcda5085e10ec18586030c12086410b891123121504126802504aa234421a891306522494a7f491191a210bc21d830b042e10d410c950326ea247c488832d0652093c0128d5b1b7a350438a89269b7b125c2928d949ab74dd410988d31a7e36f406a80d9113a5424702814d2a020ad468e4911a6ea085c10c8215122253fc4928e0d1b7a0c5418c80331b9e356c127813d004a04fc32c9509052e381414e9500924b244448f8525124a182410b82192546093c01295158932154a492c2170432085409e855d2a2e0094329892509625452a8bc497124e545638a8deaa9ff244410b82191a7e350438a83151a66093c4938024a6eb4dd4a7f8d3eaa072344217843b0616182410b84350c0608642a08497004a093c1948d75254624449ba95151a7d4dd617a82f91b794a8e951831906263742951c6090c06181c6a78315230935d610c82150ab204f2468c42f08760c2c3048217086a180c10c95031aea1534193937511a209348c49511004a150424c95171a66349c69b8d3900be4a8c26984d51a7a0b5c683551785f2545c48848d1886a10bc21d830b2a0615341938d750c12085c30182192a2a0be44688911004a125c2a09517923e14946e383131aa554566998d271a620c4c17b891091a310d4217843b0616540c2a683271aea0be4488951511a2156444d83451249234610982f911a2194c48f852501aa226c2ae84b1124a1c646f3551585f2244432d8653124a0d1444d95138aba1b329bad503042e08649ba82f912220cfc49389250049544610b82192a214dd614e8d33053e0aac69893751a79544613a824d0ca20092490c45f08f9247e10b8219123e2484012550faa1e0a7c15a8d10aa1f36c41548d0eaa17542c15b82ab1b61542e6dd829f1b9935d6217843b0616540c10b82191b9e35d4012824d1b7a0a7ca858de90a9237d43528d3f049a36f417a88f50426234401986532a1e247c25880d5099e226c8f180af1a39543e69f824d1b7a0bd42ac854d1136050c6ad550b9b9e09346de829f1a7e50343e591132a1615246fa550b8d4a019ca854d75885e10ec18595031b9e34fc24b84991bd237d401a86a500ce35d46de82f50cf60a7c8e187cb2226542e989854d1ab535d66e784991bea1a9424b8de9006a194413a8279053a35d470282d71a3a051c26a91e29aeb0a746e784991bea019c35284971bd2134c6ba950b103a12faa85c0670d4a086410a87df25de0a0c6ad83111c1f053409e4d75892e37a424c8df509a61aec14e8dcf00ce00d468e82e3028e0e341c7808b1aea383c3c9915d2631540e30482170c0608641278025092e126432885412a0634fc6f48df5006a542c6de8275053a0b241658d1d1c0a051c270950d8d2e478aa85c4971bd200d432886b304260bd449088d301aa54247029501053a0ad4368850f1a39540624b8de90cf60bd401a84991bea23dc1688d1d09aa5402a84c89d093237d424b8de909a60adc423891b11ee1f4c05787971a3a016c04555038c06182424b85412a06244aa83c2b72a0b4dcc423550385ee24b2a80c05b2809244e3288499092e244c17c89210a4a36d413a82cb1bce1c644934913842e084c69b8d391a6219cc13a829d058e0b241658d351a0e34f401784e100b61c6434b86c710be1e5c04681d303c2061c6944911842e08644898911004953fe17b8d30a9fb093c10b821929fa0a741618d07008200943288274a9fb086410b91891a6e1a5412794fb004a12643288d3904ea134c16483c71a0d53ee10c8217231234dc01380410096341c69484e125f61b1c2be885f1a861e5c34694f903c234d416394f2a9f30234a05805b1a4e53de2a58d38a9eb065c11c53e38d7201ec9f154f3871e09caa78c0db0445) (ReplayFast.packedGroup 6 0x182430188450a82378c2928c2486eb37e412a842f087237c426f8de3009a0e846b7837b0af62ffa002c2b50cea4e2c3e7879f0d4e051c17c80270cfe0dd406f800527ca50121bac02706ea14049d845278d4e48c21bac5250cfe19d435386cd056a133c27a940500b6378a18bc0a1028e0be44688027085e10ec1858609042e180c10c831706ea0a74293918900961a0c13482d50a820de440885251bae371c6b681e100b2021c3c89113012248646f7481184262bc45fe881110af05cc60f481197fa10d421c8d6b0e620f7c38e83cd18110de630186090a8230942928dd71bda35b41bc8c048a4f0be4217843b0616149c35386090c06309491885408a4f1a9c4084375862e0be403f842f08760c2c1ba950f17410dd642b80a0862f0284468842f08760c2c1ba83170a4e215e34191d08a4f1a9c14b8311057e0f5c0a382f9085e10e42938795254e1f9c1cd835b07e22e4a18bc37501421a9c0a382f911a2009c165854d1a9a030418b87930f3a037c408c525246236d218bc055057e009c045831728150dd61ba82cb059e36ca1bac0a10d4e4fe41ba471b8a4a20421bacdb32502370c9cd93e71b721d346e040a191a2003c008842f08760c2c30484350c0610e430390fb01420ca41ba829d10d60ad416182bf10c61c6c6df8e0710ae3772431c4390c0e34c469e8d3510af1a0c35692811a7d1c6e301860911a2181c87d843b086a02841948375053a21ac15a82c3057e28042a0832d004e003c008842f0616051c38d88570a4a347242bc2f9025a27f238dc71b1bce19cc445852509aa21a440984a48e371a7424882f90db61ab46108db31bae1a0c339888b0a4a199c431891d0e36215a610c6ad0872181c8cc928118421a0c69fc66729e61ca2610c4b70c0e16dc6da8d7d1b8614942c88c209403003c00884390c0e013c6dd8d3f1b6521ae1ba829d087610d405083290c06182430390fb11a2003c008843910d6280424f87e9056e0acc68d8d131a7f1ab434092810cce1ca4280923e940321ac68380a11b521c5436d83111a2a222c431886d250e34fa435c43b086a0284196812d11a201049ba86030c12010c2a0842f08760c2c21a80a106520dd46d482130c0e21ac3f48d37056e0acc6f38dd725d246641d18def1b0237942d9858f15ea308406a8a0090d710ec21a80a111a201049ba86030c12010c2a0803f0e2a1b6c1ba83290622009c217830b0c0e21ac698888b10c621b4382869d22d64bf2435c715053a10bc21c82b7056621ac2928d3d1a52143c356923f1227350c1d0857d06f62ffa435c6730db6084c57886ef10c621a4435886d10261e2438284a904c21a4c34d8173053235ac1dd8d7886eb0284468802706ea244c3f482f70cea470c3e5886d1ace347c0218dea9acf0c4421d84350db61c54382869d1a7e010c8b58de29a7f10ec21a916b1a2d244e217843b06160c4421a832d0c12180c24f8541122634fc36d87151ab6341c445886322d621b49438d169ab701046c64d3f9a3e01046df49138ce6009c10982f723861f2c3e787d310da219c4098d3f1a82347c292803f15e22e6448984a89a7f1b6c38a870511161a74a7b4873a2fe1f923f4c7e9009e010c68747e99a2a01046da4375887610d40508329065a0c4446880270fd24dd41ba867523861f2c3e7886d0fce21cc1ae87190e2a381c6a086ad0a9637dc02d940509b2135470088451bd521ce21d84350622051c6a0916b0db61c54382869d1a711fa621d843501420ca4196831111a210bc1858609042e180c10c91890a821fa40a38d411b7a45ac36d87151a721a7402d8705097e207443947e98096086410b91890622009c10a8d3f1ab61c546b38dbd05f20d743f287e910ca1e5c44580871ada074c0ea81e11b02375c6e7c3b910e136f669b84d529ed359e38a8219042e462404587930f221e548ae91c70fce0d7417c8d371a5219cc9f893191a76350ca7e8d3d05961ab4285923e9ab735046f582f90a4a2e641348287058e2ff460483df1bb934fe10c82172312016ca7b8d3f0a9637da69fc71505f20d743f28865111634762a58de286eb009c30486030c0e4dd46988dbf028e1c541ae87e50fd221943cb888b1b6a01346b3887506ea021a43ac217042a074c0f081d51b6635f41dc81c6814321d40508d8c8a4f051c01386090c06181c293808b27fe016c02b81e725fa35f491a8db88a4f051c01386090c06181c18b940b010e35341bac05b0a964bf218bc1e103ce076c6b38db91afa013491a8db509aa36da050c0a110ea0c5c14e950f056a0adc14b86ad1a350c5e0508d0d06ea21d46d486db26ea1c5433a825d0f9e219c37785270fce24f4050814706ba0c5c0a39375085e10ec1858a0502a208545a8855d0a96157c6cc8c1d1862136448bc62529a50dd6050842f08760c2c46888751b521c549ba86030c12181c87d80271a62341c33a82b523861f2c8898d1d06ea34cc02c925686eb1b6c38a8d310cea009c15a91c322fe21743e987970f961eac124800f002210bc21c8d3f1a7a1ab416791731a6a0dd469b848f122e215c38d86670cfe350c1cd83771805245e34d869d1a8a34e48c9854b1a76349c0f3940a86eb34d46988249001e00442178439009a1a0469483990cce0dd438d891710ae1a6c3a08d449a7f1a5436384cf09c2136c2718d371a72)))) (q (q (ReplayFast.packedGroup 6 0x58e10c8217231234ec69b8cd702c6350266bc219042e462469b802f0cde0b0c38b869525a637bc42d8d39238e0f1a0b1c02f02c52c866868b210e2e335c6988d41005a058e2a48d391b72058a6e9cd371ac31a1c6b04db98a9a370a66bcb210e2e34341618029028e383c2a48da8964334341618d21000a384c0148147232638345908dfb1b712c86217843b060a084c2a484f31ba62c8460e80db0ab2335a8c9c69700b6377c0458db90f2e217c36392390cd236d48adc4ff1a39384e1618d3b1a6219c40168def1a721a5c02d92589bdf0b0c2a48d411ba61a5409f86c7259a37ba708cc211b01383ea868e0d85861aec30486030c0e4bf4a0093cd00b2015402b8df71b9235546c1934b269a0ee41724dfd9bc6377c6da4dfb858650049e680551c0215446ab4defa9f2022c0e98057184234aa6f4c02902c5377e02d93d49ba7152c279843b085e10d421c832d1b8627a450792a30d7245cc922917d0b420f3c1638409060a28d419a89fa9b8705140a38d269b83019c8cb4dbd8182050c99e4d8b80c24a826afc2b727b13486002843b042e10bc10c8d211abe341c68a868723120c1468782b7279a453468f4d798a92378a6b0c533011d357e1618005042e08643ae87570ea235e48c48d6125be350c6ef8dc128024f3402c80551c22374c6af83bb269935861618d451b8650049e6805b00aa384c6fd85511ac135e66f692df1bdd348600287570ea234841618d789a43348496f8d229af300143a8875d005e36f46c5880d22ba471c42e92d31af237a46fe805b1c0a17340464d79800a1d746de8d8b22ba217496987510eae1a5c6bc4dfd9bee37ec3b38dfc9af300146f48d789b7b00bc3a8866f0f261e5c8ae885f094e4b4c2df8e0d0d2e36f2706c791238e38143cb885f25a61e4c8ae8dbd8cde36f2702c05b098137a62a4854b1a8248546ae4d8b858600bc24f880b24a2364c706814727fe022c0e98d8b00b2084c6e992931ad1362e70681470116016c9ff81dd03a6085c10c824f1c0a0b1c6c58d6f00a237a26c5c213042a362a706c2131a52350c1c8818903a607c404680571a5538161098215028e4ffc04581d303ba016c7028d8ba93206241c88d8a9c0b35bc8ad8d629beb085c109804b030d37a624c80249b7b00bc93c84a50a3e35e46de85491c2136f634292df259e384a6d9c6dd23e935e66fd92df1bf1359e24b84990a2534fe10b8213030d347629984ac9843085c10a85a30391306e136830494fb085c10c86632445280634384ff124b14cc258491d899e4a92468c05b05722342489c2ad11a3079c0464863842e086494748618cfa142c3664857a4ea1f7c40e84c28fd31a04282939886f31f340434317862e09721bac3cf22e5058e161950c800b00146d240a180ae0754043400591a210bc21d830b0c12180c050800502c60dd41bc80430a82218405180a910c61fa46f2850f09ee379c42b8de290c70be429289fd17320d5c61148618c06010c01f86090a82058c17c88610a4a307c4898d7110c615246b749138af23672430c0431b29215e33a8719056e1a5c26b886086f30dd4217843b06162344050800502c6009c68c88570a92345c48985250fd2345433a804d1a160de48bf885d0a4e346c38c82b70d2e135c3634913800a0284468842f08760c2c0b1837510ae152468b8d1905f2009c43187e91a2a013468583790f9e1e7c435854d1a1121ae060814301bd218e3048603093e13442a08c1a90af23440508005085e10ec18581630c12180c431849f0a4a150442b4863899e1fa468a86750a0213ac68d8d170e320adc34b8861a6e6097242bc8d101420014217843b0616058c17c854d1a12050c0a889fc86eb10bc21d830b11a2028400283751a190de633a825505f20974130829d2a1e0adc1bd86b31a3648fc690437582c6010c6ca86030c12010c2a0803f00820be429283750a4a180c3048541085e10e42868549183635bc2698d730d4e4e9c1d0837910230b649cd43758a1a152460d83750fcb36642698da086eb010401f87e50d4e0dd491f47e584262bc421784390742215c5fe437584262bc401f8041085e10e405282d914fa0e640b48bfc82c7009c6838043008200fc69b93751a62058c69e83750d4e143c9d343759a5234c469b842f0872244a0b1c6730e320adc423917f10ba152469c84d30d2e1b1a002cd2d01422344013842f08760c2c0a3800506ea058c38d854d1ab11c6e02d87190cd60b0c26d86972785058e02d8491028e0be401380c10fca1c6c6f3804f009a36ec6b98249056a09743e587cf0fa61dec3cf879701ba058c043471b828e135438d47e58e3219ac16184db0d2e218490a4375804e15240a382f91be61c6416183750f261f643f2835d062220440268d6f0a9a3554977940b1b9207540f086b322e6360c422c3b91bb1204630486030a8224946f143758cd6182410b86030c0e08648ae917f04ba4bf48c48de30a4a138425243178fa61e5c9ff4005862e0ad433a938b0fa61e5c05088d1004e15240029405242a016c2a68d54800b10bc00282b50cea4e2c3e591130d4e0be421d830b06ea135426c881124623792408c6a7102221146f6481180b60ad4353881127360b3c4228dc70d4a4c4c2a68d52902310bc12a8439073620441bb8c04902321146eb4375885e0be421d830b06ea) (ReplayFast.packedGroup 6 0x120c4b048cd800a10ec217824d0cc235c244bc6870086140c4924567a4a2023c21d842f086a159c126824f060a542c47a889705ea2334493854d065123361278d33086a53b4693831311f1225e10988cd049a34c406d80d31206156444b4567919e10bc21d808f0ace0104182803f004e49649288d5b1a5a36546b282f51abe1f3c3e987e71026492c6ce850d172e1f942a4854b1b52352c38b893c919f023c2b3804124b20adc6c64567a4b2023c10b8219004a159c16082b7055623fc0598651119d23fe92c8219042e00942b382c10ca2023c002843b085e23fc2869287060a364c2458d9d0eae36aa47fc2ab056e0b0405c88cf90c636346c88d9304ee101c14c45678ca21264928808f119e09dc47f88990ace240445dc7e51b29159e2868567015a242445d8d9d0ba6241a47fc08f086a04fc059890b06b223fa467c213119e126492c843b085e0c146ed8d37239e134c48089051a594a1e32f86510ac61be2482c0db01a624142b18898a4ff13446ff52599b42494604780050c1210ec21a867d0a1e1b4435386ad0d5648e619489270aa548c68a984a4a4470104a884e139a7a0bd46dd4d379c2634da90ccd8d0566364a8c4d1891a59473e30486030c0e34e417a92fca37735641898dcca32736c41898d4ca3130bd46c64e1385ea36d2706c43b086a086410a813d0aa20ca247fd13f11fd376e10b821911ea23dc0124d71860a1be26b5c37927d93586154927e9a47104c16d4d1f8cfa46fa68cc6ad0d9d345e18286fa9a2b35c40f38d6a9a1f4c2c2d94d0b811647c492b4d0980b24b1492b4d0782a227821e3c2170426012c1c681ff0309058e15f8dda811f058c6d0808f000a10ec10b842f086a086433e8d61060a09341e38d071a3e342c7068d170d9e099416580251a220ca418a93e51b7a24ec6898d089a17347c10c8217231210ec21a86ad0d561aa44318d110652099402583152736342c6918d171a2a181c68c85af0af2162c63043c7878e023c3048d0f0d56154a687c3c70876023c2178d61060a001433e8e0d1a1d383e6998dd11b9236f46a74e0d849a085c10c849909ea009413286d0878f10bc21d8d61060a001433e83c7099e1b541328e0390c61b326bac029005e34da1e3c54b0432085c217843b1ac20c148c480050cfa023c6ca8d991a5a00bc02d8147078e207c3cc808b05520afc6c88d931a3b1ab468e43c79b52152c6cc869d078d358604780051ac2155433e843b086a35d4a3e83289c03365426a8d989bf710bc21a84829aeb023c0028d610aaa19f46ba8d0f0d561b326fac2d52735315e62b8def9b8627e64fc83391475370e19a83431409315e4f98a19069e28325f7cbef18ae0d3c6234d798a1615a26b0c6fb0009348634e91e29a3b0b3c3674d13843208542ae813c9a1f18242a94cd78caa1b32451d1bb01bd223e88a8282811f0014447808f1145317662e84d909aa379262ecde309be37c2590c02d005234c2047c67d011e1a9c2aa86cc9147058c6d0488f82c636845908163000a10bc21d83050d12223c62e88a30a921a9c002868910c21a9c69d8df11c0600a40a386a123c60a743674c5d800a10bc21d8305114616e435386890d9e0b548e748a38d4e2c84002842f08760c143448219042e093421a86cf0d9a0b541658265004a15342ae8dc3064e22bc4508767068612144514b2182c60014217843b060a1a244478d1b0a921a9c3448b211a2230f616586ce9643345c35386890d9e2c8468c829d05aa344c94b8d230ece3492590c6a710c1223e10c82172312133c2a4888f237e346a447c4cf111e13548df8df2911f133c8df8de682c7001421d8217085e08640b1888f128a46241828d60928b15244a284e109b635e24a2cd1709a63452447c163099e0014447894509c2136c59089411a6d2c865908c3d128237aa61ec54b0586250438b8db51aa60bd49ec887312792c864a08de2928b223c0b184cf000a341c68f8d0f0e2e0bd415b93d90f9e1f9c49e8d090a96345c2698d1512831a1c68e488f82c610ec10b8435043246244478d071a3e345438b84d31a2e152c684832d02860c644a0829d05564e5c68849418432085c1268499004a084c5d58a19160609945fb80db0ab23172447c219042e462412682c309c2136c69b8deb1bc61c5c24c80250a96012c6b68147005237ac21d8213086a0cb46a980c100aa0c644a28bab160625041348c3d02ca05a43bf88458f26021a0b1cd211a1a0b0c59081630052051c4478cd72a1a211266bc88f1a1a348459081630432085c8c4824d093200940258147058610ec21a854b22d6335c3c8879722261eac42f8de909e637bc6ae8055111a374435c924522fa16246c44def8e2e4b4c62b83191aa536266ae8d771b1222340a981d51ba206941d291729bd338049698de49b73015402b8d5722fa352266bc02927fe485404581d31aae015c6108d48908b051c0148219042e462416182151bee378c969885f0f2e4ffc04581d300b2015c6fa8dc91b0635bc0e381e11089223e6868d211642058c0a380290432085c8c480050d12093416182130dba335c6bc848f0cde15342a48d550182015490a87930f2245743ce91130f46129c252888d0232147c6e483110df21acc14b82f304ca098c06e8025031a35bc0b38173111e1dfa66bcd0d1a422c840b181471bd1)) (q (ReplayFast.packedGroup 6 0x5434002807f05be0a3c03b808f00a6058c5908da5078e23fc0458791238e1e4c8bf80171b7634f46ac8d87281a50146de88771bce19e47038e0b110e3822683c4db09b213546ff8a011bcd22466a688591b7d191603f808f02c6341c8fb808f00fe054432246478e8e16da322c9df067227ba1e3c07f000a01ec1e382df086a01d421d832700a600240b18da50a9222343228dcd1b6234cc3238dc6911b13aca3b4645800a014c3228e071b7e35046f5864789c25002322cb2123ee0014029808f24ae1f7c3cb808b11220c6c5c88d3709c2384a1e3c00500ea01ec03c8053011e01fc6d2864705c615243228163078e22346ae8d591a9e4c546a9488d90c61e443cb911310be240c44693a91c0d240e6e68dd125a6371a322c4eb0fc50f1e0b18da5099e1f8c6ba88910c8a138447c8dc71b020f1c4468d6d0fbe1e5c0504645912235d469e8d871b9a46ec6f380c109be1912448cd5909c2354a322c6451bfe1e441e380a11ae5218e90a8d2c8fc714cc8c04647800a01d403d81630c8e15249514647886a001403a843b00f60c9c047807f1a0d058e6d2829d0fc6375444e8dab1a1e001403d829d0fc637546d58d0f000a22740398dd50c12154c36e87e3053a10e4303889d0d66058c9f082c3056a37cc6ac8d871b76124402d81450d12343c0028d3d0032002401480c123ea09dc13a838d071e0bcc6b9872903aa054c972831102321e943d3879d0efe206c3ca886b0c8e29f4044851f1bce133c8c041638586058a3f1c863053a19f43f148639bb61ab4353829d0cfa218c68688910caa240c36a934f0ac21bd2481c8631a1a376c356890291230aa44484ddb853a4c92687c0471a1d34fe0268d3e9bab218c6864dab9b1a0af46d04d938d0e12b26b4c1ef0165343e344830304e9218e6878d9100da218c14e80051bb64862687c863054e364a431c29d10c608046d58d0f250235a48de4d718a7648226b4c67d1a31343e43181f504020a743038d69114a19f427e8d0f260935a64528dab1ad2371414e850f1ae137160a480049ae335c405b4d69853a35a26d5c29d00d201b40378d69914a18246e24863853a18246b4886300d201b4037806b1afe0aac6ea48639ad20a7410b8215000a00f405c88631bb637946bd81c9038e0ef46d54de5853a542c9f08d7d056e361a6edc303244537566c38dc5a64e154a6d5c60709fa14442d74d699ad236160048d71807a00126b4cd69029e001404b806d053a1b544524d69912e064414e8607017602cc286850f09ee01b42d88d3f1ad20aac6f38d731be635c46ff4d698c0e06442d88dcb1b92371c6b48d718b1a15e40ec8ab89ab7203c96d41758cf20dec0ba44f985aa13e268bc2a90626076c1d3940b23e209fa5f7c0490a6a48225cbc43b085e084c10c8101020a011c1834a7d89aa12fa4a6c14f007a02da49ec2170432093c03d8024924f19ec01d8925a3d2470a484c68309f1241e026818c8c8b092c3d19113050609fc08a864503361dea482c66b05621b1a481c2a91ba92406886847c91ff00140048da109c2138c26d8de3140237c247cc4e109c63792460c07b272d172e2e581971b0922966d082ab1b21227615482c31b99226e6af887390e60d72449d2cd22e9224615f8dc48fcb0c5495e92568a43148442047d78cfa1b422b3c1dd0b1a4782047c0051a5a050c0a38d4b00d23432002c005011e225c2b387d7099e143c27b87e511220b246968d951b4236646c881430cde37046a5854d1b51224604787d70a1a001444b8567016202a4267829d1a7e34b46ca8d9d1b1a359401a936c8fcb001404788970ace1f5c05780a90876085c21782190fca009412683052312226a3f2c08f0fae13dc2868005112e159c05880af099e0a7421d842f042622444498d2d1b3236743f2830511f2036c44e47e5853a0b241698d91228a364a3ebc005011e225c2b3843b085e10d43eb87e5060a099c13282630de2093416b82d310c629f4333849911fe120c45d8217043222944a689611b2602ac1f788c091ff001404788970ace10bc21d87e5060a09944318267049a29f43eb86f10cce126416982d7086a120c45d896f06b225823f2c005011e225c2b38217086a08643f2824d0d12010416482d704f2009424c88ff221222ec4b0834d123523fe24c8897042e086447f88bb114923fe21d8435029a352c1939109117636441898bee8fcb001404788971b2a023c00288970ace0a743eb8d2d11fe147c21d8435006a363417a940d0f9e1e7c43587e491ff147c47ccd8d1b2a00ec33d923128191f966a589270a9a152c19482d10fc9233e2418c568faf0014217843b011e1f5c0208d16919b233c46684d309ba37c2467cde31bce135c6f248cda4fe37ca3ebc21704321f5c328865300491f5e002808f112e159c21d8217085e086446680250cbe1f5c16b8d708faf086410b88cd004a197c00286f91a5a086410b88cd004a1264002808f112e159c14e8609087610bc21a82f3060a0b2416988cf0fae378c6e3869700ce48e444b8dc70a9a4e146a948cf893237346f986a500ce233c2a693851ab1233e24c8609087610d491c47d7893210ec21a88cf0652249c951893b09a637246aa8df725de1c5c3eb893c919f126421d84350a9a0c9c46784d31b92355434c938e91eb017c94648cf885e10d44b7893b0686) (q (ReplayFast.packedGroup 6 0x1df633d93888d731ae44d1816b13751ae60b9816d1335127e35583258cfa045627a86cc800301fc0b18da50876084c21a81150002133c1c58da109b6138447c853b1bc60c940048027008a011c4a28d6d1b6a37ac2a5832d0ce21c5c6a98055028a0c64581849f010e34243c987911b8e45fc3d586b9248a458c12f917d0b120e940b281a51b01127e0e981d51c210c9624c81631b4a084c10c893d1ae2041c6e3814b05e60c0c34c8d531b6a22240169115108d045e1268047004900060008da080a71a1c02483c68003045403f8da5022e12640008027005e00b4015893d10c60c92000c1170a92045408b80010932058c029893d009201140238deb0e2e1df40a2854b1aa5014e08a81170002014c0b18da510c6371c3d180591aa6051424f808a90c71a1c9dd449fa54621d2029cda50a76058c004805300f601d4904813f111a022c6e393f31aa5000608b811502c636941098219093e0004431800900a601d429d85491ae2041c09f82f30606022c493919310e9218e08b8549000219bc24f8117022a058c3d192a310c6015443a8877828a022a43ac7910f2e444c42f93511205218e6a7886300b2465a3d1c14b1c19000608b8499022a24f40228001028a1e8c2a58d468f47152424c893d008e1ae403d866f02c6051443188750d2a1c5c42e885f25f645fc3cb85790f4602342a58db8902f05146a34001822a045c24c893d008e01143378163102e000496985491aed00060b18117093224f408a8045008e19bc40b80010f261e448ae91130f56202c2a48499127a011c022807f087610d443b832d1182458c17283b90d7236e403d849f25a637a46c484f30b12491243bc10b10e9000624c893d008a011c33788170d72022c000805503c636e42a88875a5a6218e30486030c0e152c8c248178012085442e885f22ba45fc3cb84a70116000402b81d30f46358c6e78c211a291e8e25f88748efb08546da8d6d0ce237ac34a86c710ba217c8bf8797236e00040508dd703a6373c6c044bf82da097a192cdb51ada1a24687830304f20e341714117822a369408b8325004e00bc01684bf0c8314f46ca44bf842608640838303263a36d2192cda5064a12fc09f8d70897f0c943d181631b4a084c10c853b1ae2052c0838d5505e60c0c02a8db701161f3442343c78a7a12d2192cda50dba0c9429d83c6864b011c004816305e603bc192917f108e3632192c32510324b746cc43258432085402d805900aa37246aa832502790f1e02380450092058c1098215020a04fc1e387930116000402d805900ae074c6f18d6f1b6e37246c1866f2812373c6ec43c782c636948bf83c71ada36d4338825f0df20dec3428dec878f45746d287a31ade4c646fc86850df1045e08a8117027e058c6d28213078e016c34b86410a7635c40828027008e0bcc6df8847239212fa320c69702c6369410987170c8214ec9048105004e012402382f31b6a19c4a8246418d2e016c0b1877d25a50f1e0b18da5042637dc29d8d7117de041401380471bc60bcc6db92d32306211a08bc11502c6085c1098215078e093c08b87a31bee1a5438b864125a6217c3cb808b0002014c02b81d31b06071c1dc8dd903c249946b7464182c6369410b82191bc6125c02480250c82014c9e947a382c6543208bc24f02c6369410b82130432009c001802f005a205c38b8641267a1e8c0398025092e37f418181168c83182410986030c0e086497e86411bc5205e10982191bd619046df47a3842608646a98d4d0c8314f41818106878f0f1c6d4869900b2058c18a87170c810f1e08a81631b4a084c10c8dc91ba21c5c6ef8db10606011c08bc53b020d04560b18da5000a023c0048053078e045403980710f4623fc40b81171a6637246bf80290d2e022c3c88797238e217c96b89031402372a08bc163000a045403987a31b4a0f1c47f881700e2014c047869910c635d4014802b1a7234ac08b8d411a5237048e9866d1a6a480c6a14863800a014c047816301161e448899351062a058c34c808f23c637da40bc00500a6023c69e8dcd1c0e00a468547a38a9a0452322c0291ac1045e69e8d2b1a66351426d8880822b0f1c00280530032023c0b18da5022a1a2440b8df31aaa34e4060802910c648543c987910f3a444c3d192ef1b9201dc6c1811702320c646fb86dd23ea21dc14686dd00a6181c32286f50b6e15642aa8a2a90ef369434480050dba0024047827505e64d0c06f4863899e13843f18de2902f0014029808f02c621dc26d869727a21a5c26d81631a4e205c43148fd8cde129243bc00500a6002404781631b4a34f46ac80291a0e022c3c8911310ee361c03b8dcd110f1a9444448779b4a356469e80050012341c6de8e070dba023c02981630052022c3c887a3238e030408a8689078e006403f819110ee01f470591f50c8b1b7437a85550e821cfc2ac8a2b022d04561e3800500a6023c0b18da5087610d410a91f7164223fc04587930f2245fc8e3888709221914188832705220cb403b8289022a36ec69e8d591b0e0924a0282f501821dfc31f8b35033a130208ac491011e001402981631642022c3c887a3238e47dc34b84c11a5a35346988d7d018204540ce81a311fa1dea696c08f000a014c0b186971b4a50049d98dd2910f37cc8e788471b6d1916322808f02c62c846d283c711fe) (ReplayFast.packedGroup 6 0x7326e8c3451899373e03682929b9b03241784dcb84da0c226e4c3830879371e23c87749b8b0d4c1ac8be49b871d043334dbf85d64e826ddc627047936e6238843c9b6f068c313823a9b6b10dc1864db184c60b926d5c2e7060d36a615a94049b3334c4a304d91806e4faa1d9c4d30765345e02c8d16920b1a64482491380b2244a468c4d911a1362630794889b0f0adca004d8380764d921afc2ab06bd1bfe00586fe9a17188c68543c78cf20f1a6c0c3411b8529f602d8a7c9aff11cca544d7d8c4e53d2050c02b014135de22a94589aeb1124a234d7388a6515a6b8c03727d935be15b93cc9adb0af46ef4d6380724da21dac15b0769357602f93129a7b112c69e499b80de266a6acc03b2749355e0339406984301e46104d558cfa42b26a9c4df24f1354601c93189a9f115ca124d4d80f24f126a5c2ab25dd1c0e38a869d06321c0a6a4d0790e961d4c3a890769087084c42149038d16240a49ec4991279351e284930e9a8b01ec9224d4388d6538a6a0c4770e1a0a2c8a54d3d8c3253c269dc61908fa44d4a784d398c2611242ef862f22b253aa69bc287244928ae30c8a2a9a6b1ad42d384cc9a67115ca384d3181e2528a696c8490c5d34ae3bc91649a53065431a4d278c46184c317448d891a08ea690c43308520c1a68fc627032e08ea68ac12b221d342e2dd912a9a1311bca0a4d0788f21dc2670c4370856098c1834cb988a6510c1cd4c5d88da32ea5f7c073242d2cd630f823096431e3411e4a2b81aa088a507c5d1197127ae308863093d31454298860a884b1a146d943b3805e19bc34b83b3011a1e4c3c8915d238e129c2df8e0487671a5c017866f0bb2173492f84a687630ecc21283b08e071b6c381429b853646aa4e9c05926a1266e27b894c928b45fc9754903809a12d2467c03b0cf6129a45dc681275d2246035815503de073243ac87505860aa478548759c460aac71447ab8bc2177c2e68ce0822f085c10c81168b971a1493e43c786f6097a192c68722b5027633784dd232d0006000809d1a19045620a82da813b027408a816380d2371208acda5064a058c08a806f112e0f1a08acd8502290f1e6ca8d9d09a236620b1c09d1b0a0c940b18da5022a10ec21a8607042a01bc04b806d00d6025404983270b622e9c98b88ba813b36146d2809d022b1eac002409d822a361419281631b4a181c037806d013a026c034806b0b620f1c21a843b064e08544f0899d138e27ac0cb88ba822b058c1928875000a023c21a806d087601a419385cb022a01bc303806b0b62369410a8891117627a404c89d2917735fc1898d489123225c46645cb80de181c03585b1042a283c4f08a15139602642e589a0822b21d40028da51a3e01bc08a48759b0a2242431c67b10c5190633d803b10e90c96320832500de361400288918f563692446c0f50de9205e05a80b704020b72192c0011a1a36144468817064a369421d8435112e1eac1e3800500da01a4193889100d2352a448c06d117636449bd8313012a283a446c3251b41218e01d886290eb4c641bd936e902f1434320432580020c942888d0c864b369433e947d1b4a347c0b1843b086a0ca4192864100d24a8c40b8875111a025436a488d811e10ec21789f313c20b5c1824875811e10bc21a82f30daa025416c88ce902f369419280090c821eae0a78d708c830004686463f807619ec8e143259b4a21d46d2867d1c05045630480690aa500066d287ab022a0c9400088171c010f1e09f8d71011d04566d280010cfa0f1c3558114878f36643d58001042e084c31f802900560f1c6ba8b211a5249cc9d68d3b1a6a06341cb875b1a850f1e6d280010f5618fc016802f0cfa19041e38db48c8336943d5863f005e084c10c83030c82041a31fc05b0f5600040b18da50426086431f888d102e14ec6b8814b020e04fc179830301161e448e38891124e354c42c8dea91f30b2c687488d8c7e3694000867d0dba14ec37a48818032438231fcda5000223e431f867d0dba155437a463f80b6058c047808b0f22471c8898da5000219f4440888d0d5a478c31f869d1a82501461e889091f336940008d1f00b6058c047808b0f22444c33e888128fa223625b8e0f2546501a440c05b011e022c3c89113000a01cc6d492571b21218e25291532385205e28094768f5700240028047008a0124013800102c6369421d8435064a1eac3568863110222341968297059e23e402d8903102e07844a2808d11fe1e448e38890928b37ac6a981452729205e0048005008a009c6bb88171a41240e6ee8d510d3a4f6a47fc77d03c2490c3e948f99bc635bc6db8d551bb219ec0a29408911b084c0048005009201141928da500021eac440888d029614ec08282f3008e009c0b18d9d1aca36349b08d94911b369400087ab0d5a2182440c6ad00120014024886118b9218e6d2888d00011eae4408325001200146d2800102c61eac00480050092371c6e484d5004e3744431869d27b6353a440c32500120014024800102c6369413d8059110231744468863254623e43c8911324ae0a0c3528df691f300240028045004e022c0468145102e078c6ab488d80121eac002488184f60c946d2800110eb002430488610d4e154c431c43b086a0ca40028219042a052c09e47ab8cfa1b7437a80fb0ded0c9600086ab064a36923d1c67b2811))))) (q (q (q (ReplayFast.packedGroup 6 0x53dc236844f0892087465a8cf1171a0d8c1ef8a2b08c61edc3f992cb0e221ceca36914a843b35048a3821d07be32d210ec21d02e633f210ec993131e0b9c10e808f224610f437886670e4a4b2a10eccb506c61124066821d0f761fb4a8e54f788da53daa91d4991bee547aa90c3dd075d1fd63fa87b91ae9547e63583451a0937f62e68dfca29f453c6ba551d86fe546e3968cfcaa3303ec18247278e4e15cc1b8551787b25162a54d517295231faa8bc3f107be3282a8ac36306f95446143846f2295543627b80b4aa17051c72f550986de10f2a82c01b001a0402a81c01b020153ee06394faa907119ca414b2982da2ca2a80c24d049e0b72a7fc54d048150960b99424a9fb099407d8308a9f7099408054f9807a04028a0c46b228153de2279482a9eb113c24454f38e8e4b2aa78c19703d147a623991e8a9db119c2048484a9ab05cca60c72d06fd52a61f28c72a7cf0a1c684832b086e4f9a703d4a91a1134de11c8191298234dc3b38e06a95310dc69b53a9a7521eeaa52c3f108f91b8e1b58d3686430c84371549998660d446825489881202f2a38c3050d1251c2a42c291064d51ce3418276a8e3010413b546b8d060c22a30c4490c2e05cc110545988b611f26dbc4631b6d515e3dc82209483013c52054478346189c1d7946b0475510e33f8730a86b11a42425425a29e0dfaa11c00d002a02caa0ac04727014c6698c8f9ea813011c0228398a2db11d48b65227a376489c08154078aa613142b446df8dbe154a9f9c009030d4e861ce804b073546ee0098009020509a613491baa6db11549d051f7a3ee30cc9b6834d19a14fae9f5804107314db68fb936d081e4fca9d0c17f2742528a66dd4070bc2176466d540795761754557540590e247029b6d36d220f11dc8834b87833206545c354018cba19543a453ff8f661f129f9cc3306922f9a3fdc7fb11094fbe35b8748a7cf1d9c9f353ed85da52929f5c399225609d29f3c31f07994f9632a86f6a7b306fc0dc8024a7ab0414a5253d38e1e4f4603b83268e1f1c3c19653cd9caa392c1528e488dc7032437153c58bb233d2709c61f08aa384a9e1c7b92999332655385cd19914eee39e9434a76715cc30551cf88aa060c8e74deda25e37b29d8c7c527531ecc0f4464d8c9a1cba9d2c72b02c253229d0d12b27de0e62895c3990d1a0e72238c471225536e61b28db8a7330b74172806d22e5145e28b843ca6db47dc9b691f717ea0d4463451bd830246f29cbc071038d4e561ff808103d94e263569172a70b0ffc0f5537b88da120a9b9c73d0ada16fc0d18596a6df0d946bf536d868a0cdc618525f88d644fa819d25f20663932949c6a7252544d689a847ca6d31cf42b6848d8c4e12329b2d42303d94cf630b933ca6c34874004920a9b8b37145e18357199d4d460d68242a69b13142d853438c2e111499ec16b04414c661528f86a62f01a403683268e1f1c3c14c8326a62b06cca42531382d65322987c46b090d4c2e3b987710e0e370a97ec0d5043d4bee27a8552a5e7039c065503385860aa481952ef8e224b2c35b8de8a5d715442da52df9cf20aac75452d986ca0f2a966d1ab00e2443a962c453030603dc11552a781664a9c01f822aa57b20648bf8260a54f00f405952a38c02154a946c45325194a8628a8552a52f474436792938d521dd2948c43706094a3e01e80b4a51b09bc33f839aa50f51a4a5b8774a50301a405b927f801604f293ec50f0da949e6438806b016549962ba860aa4bf497c15782ad1ca9497e7c682c51c951c4e7e48fcb0e263f1a92cc6a90e92193c3674387870e10f2928c7f30f6d37ce8d58df3221d492e229826d03060e62911c06b039947de8fb8cd12446103c5f383571a09491601e8304a48710f4918c0712369488e91191f719a24be4918523984de32e2918cbe7067a31aa913c00d039948960368298a44747dc9568cd0a25706fca394cd78cfa335c37a45c18b8244aa90cc195075d485603b92e6a40752dc8b1829300ee16d28fbc3591a09380e23c8e02a3eb10dc1d051e98e8e1dd26f9c1a721590bbe1778df28dcb146c38386e4a3c311e42a6910ea3a74b2c6f486b70651473e1348398a37b09a41cf51bb83020e628c9c4451455223e031888ea31307e48d55185836a131c2da517d8bfe18142a0517584a637c26fbc7111bed456e3069120a2a70bac21e5145835a4bca893c069016d37b6856910e81fb03f46f650e1848642b609b9226a0f3098c16e4f9388ca08f2785c13925b138a610b8367224d37462f3820a826b3744667412f826a04ba709c18329a936ee08784651b753846136920a9c1f4874004921a9aef35dc1cc826304de1cbc32b8741079a0f3c706c077052d382e397839c9c1305ec0c180249c0f10dc1944e0582f615d2701d13d00e6443a6ffc34106b231a26fec19903d1299e56081a314cd32be21b842d073504be097802496d3126ca8a4a9f953e32bc0cb8b689bf30da439447b58f6a201a6fbc477027645a26f9c51b0dc937c61b380249bdb187c1194dc38e8a370a6f4c3291bd20cb228bc5170a320bc26f3c22f1bce08c26f5c073250137a603982989bcf01140814de5846208bc022921a9bc73e347ca874b1f25377e23b91689bbb0da421e4ddb834608da6ecc64f0c961d226dacdb50741375e03b913c9bab09bc1844dd38036) (ReplayFast.packedGroup 6 0x1d92ae5c44f268d572623e95c7a35a18caa52c441294953ae31185c50c5d09ce13882730012192c14c53738c4e4dca97ec61925f90ece02d83b291a300b446846ff84261bfa6edc4631bb51b8e20686e2a37b104c8de43c7806e0f1a68ec67f1a394fb622494ea8e1304cc9f642ef8e120bbaa55c43b00021b9c217830a977306445dc430f80e20c3a9a4c071269147ce24791f280f301e4a55550988aa38248ba83a0a4731114ae35051842e542278fc67f24713c268288f09062a3c7a0c3c01b030d55fe136957ea5eb093c97a4c079a7a301aae3d13504454df60bc937caaa7043caa955c588be347a50ac077244121fe22f887e939728544e54f93821e3e4aae1c07909995706009800901fd5346a688630ab6731942dd8c669d6f1894a6b4e179c2e387c0a38eb69d3b279c1fe899c9b6b36d42574e83a13e3a0cad98e9cab4b569474e82ab1ce556fe2258220ab7b10c4214839aa5174a2c2a955bb8036003408155b982b2061aadac24d2b69384622983071c220c2a4d4c5db0bbe26a26dcc2151b7134ee2258d3aab6f382411755b1888a088a84fd5b1213e135485b55b584a20c1aad9c4d31d1d56c626d84e121213166308860f18b156be3078988ab5b486c11555ab8dce00029bec57326f956a6ad48aef06822ba2ad4c34d066e2bf2929d181095a4684345839e8dfb1a1492986fcab4f19fc341839aab4b0aa4161904cab3f567c2574cc18c1e331a551d5a51546171c66055a58ba616ec55255a382d607a26dac04f1b6956863c5876292ef18443078976ab3f11540c1804904554996309860f13810d9e1b3836924c9567622a9175073a0e6c1268e08ab37566c739829f1cc9566e15a82a91fe90f261e485aeab330644569559788ca2b4aa9dc4792a7646aa14dc6b707920a6aac2c24d2b09562e06a8acc847318943c68238aa7711e46e394e32232562ca9d4107a812041aacac36508e60f2a9bec36726f928565058db71429564e3098611164d56463088a4aab1f002c004813cab1b371c23c92c32355562e332865b0e915626416857eab0f184c3078b2cab0b093c16d55838f7234f2a22c453288956067e386971f7555fe0c080509c2f05140a18e16aafb2e5c002557b888a110c57c4ab98bbe2ae2abcc06f008202daa68c7c104752b4e31294d10475034e06b80d315a537266e187749573171455c438987123722990c365264155de102838d041555d60c08179215955ce2ef85db14d936d62298049009a36d2ab8c5c50ba23302ab7c4cd0cae15d2a69d4d3145155b61a689dca3eb1a0c33f920d06120c1c02291f4aad706c42f385b0a5b301c403992d8aad318445c055678c2232faab2c455042637c689d8df1087941e62099078aa7b0c641898f90a91354f4a444a3f8ba2176c51f55638ba22942828c31906264142ab0c6570c961cba532c5df0ba22992aafc5d11709348e1318d22966b03cc59a555d8b8a2e2aaadc62508be2c82aacc5d113ad555e22a82130cba37346ee43ad88b60eb2aa6c5df2a995556480823caaa7119448b54d38c4a534a507c5db141d55462e889feaa9f18443078ceaa9a7118ca69554d8ba22a8aaa5c62508be534a4f2c6050aa50fe61fc83e313c955261ce871d1c152ae62e88ab8aa7b550ca9e55478bbe1d8aaa2c3e51349550e1a0834d17f1382e8958e0aaa83188c2c9553f87d628a26e9c0131ba554f650d83350676277aa9dc1b11be653d633186590e91522651e8bc706920cf45f6545d802a00240c647c7825649ba199c46d29ea0ccc3e3916528ba52243e3916506660cfca2e548986962fd2a2ecb9d06722ea2199d16518d21f1c5f2846d066653d4618542b8616012ca2e521980ee16c26a0c40b01791f1e2369161193250ac54f942f08da1dc48b294890f8d1fd63968d408f8f1cec5c68b31196a2b24635846124321fd43fc85f50f8e46ba3fac7f5243154e62e681972762347aa15d165026a295450b846d29ea0ce45014a9f88d6345239cd2e528d21dba10ec739282e08aa09ac21d22ca50ac09a4a6794ce2a7a3e2c4630f8954de1f581eaa92f11b4a4b55358d1a1cc2a99c7331fd6546ea8d8c98aa6317ac36b48ff805e23fa18ec31d07812206204840f06e1005e00b88810ccd49fe034927f016954be03b9172970f54ac9cb4a67970e299a16ec67d05b954a607b942382fa08aa6e2c4191f510f0e1e19528843b087414e94231b8952660fa91aaa8471fb4a4c5223a846488a059c041016554b62f3934caa57006c00a813ca3b344bc8ec48819102007c09e51a58a924692a94c15b2a4f1c941b8544788c6511a112c4490c2e0892116c61f02fa08b2371c1a90dc5527ea4f822ea92f103ca4b53ff836a01a410540fd88ae03f211bd3ff046d549623591aa965305a4594552388820dfa116c0f904594d46856935100491ad635a91d8aa3f15b4250857e8fef05b4a6447c58f8a1fdc90c532b88a24caa90cc36307ba48629ccc64b0d124e62a8ec68d273144c61ee837e9bff33c461986eb1a0937b6109913b0c3e210c28a91311bd9087610e87791bfd54663889510900b0d8c22d9459100a0eb2a36c2652a3137fe8b2946c826b37fc09a54f782e63d0aa36cdff043a33426a0c449284a518200bc01d002e04f24c7c73d0b7e1d823f6c46d29e90876a4c951f2a462f9c59891f71932)) (q (ReplayFast.packedGroup 6 0x43e43a990ec85c30b84499898111c2156432f86510dee1884b238895933224b4375897c90eb105445542e188a2084c23688e1112a197c32c865100460064008801f0e221534178926f087a0b8436792f5117a15742868875113323dc44c833711f522f6b19845108da22f2170c21308da114400f865f11c21c44178843d2c66225417088bd927617ca170c21308da114400f865f11c21c44178843d0cc6008c440854d24de2284b19899312ee225432884990032004424e855d0a1a142c49b8767117a179c2db917126420efc13c82e09277008c3319347227e0dc245ec9930b722634311862b1092442c45e4937914258cc4c9897708da16e43b889370bda46c4465895f2ba223ca49bc5e7281e53d245ec8f3117a22da470d1e11302157449989930cb219443668999130222542dc84990032127465c86331092442c388893b0bd617cc3b385b70c8e06440fc81f722e624dc81982e311c132e624c8497089e11b424189730d7e3ebc7de962d2cb924fe49f8000930322dc388896d92960d144cc4955889e19443319141119635d44aa840f04c61cbc65c4961889e50fa49fc7191b4124ceb11889491c70584066821e917b26346dd894a915711442414895919a25cc2aa854d112a58c44c988cd24de22ac47485c50ba22602455c7112c62264c4bb889524de22f4466862508ca238c3188849221608f408785c51155238e388926f117a1194b1889930c4a126424e85b10322534245ed6311326126424e88e30b8a177c49f88bd0c8e16c449981912c71225638884991f7615349378ef11fa21d9cb1f8fcf129658c44c986331092442c466896111de23a42ae834511292586b188993119a1894232810f04761644455c96d0aba22aa49dc9610aba24ea886d5c5221a248249bc6250c6a08ec2328936aad723bc471834311cd258624b956b1f7124ee4b78961068624eab3dd33d02d64d92b3cc82b109d59ae267966aac9717ccb255677a35a11f2b3ac8b729be24b2b39d5831095191e24c849d036e191a4a3c5ed1fa123162ef85d1118922be316915927d92286109861f225d1f063e095d690eb006400f813d10ea251c450833f115d251e1ab8946ace3185c396912cacdf1aec3b2566d8e5a3d0aa32d46128ca160ab35c5f3119959a60c5822aaccf15dc79d566582c24c22b31c61f01e608ca9a0c4032681598623c94e2a973187ca5c565f9f5616447db565d89aa3952a23c36307be1cf4a23565b9ff60aa4735565999c235cab2bc3650806119c1e5556b89323f14ab584d31fb5595669e9653a2b218cab28c3a103fe0e6ab27ce5f05463e5ab26cfcd1f3a0ddc7bd564b919a25cab24c999116e0d4449655f589361274afa5633842658cab23cda5225d58c6466855b12e557d610a860a928f23bc0878946a3bf3cdc7af504d856e0a7c826509fa2e60b7a4c1c46923bd2336afa8499092e55ac4669631213e176c2ea8982abeb427c24c84971f8a13447dc46758cea57d2b22c2f70c7d590e17b95f8a13f427cab58fc6a13f427c26984971f595906ade9108a7cf11cc9f3509f89323eea849d09f09b2138c26f90929d0b134426b8e84931326243968954ac7f126424e85ae9d231374748563d9f5a3eec26a8e52ac77153475056398c4a118ca685307a60e3e9ab1bc6510cc61cbab1ac475221d58ce30e912eac63126c24e962f8c72182ab16c0190022080405a80b9029e053416982cd1d8e3bcc7be8f8d05ea57e2b12d115274555ae26786590ca21b324c0c499093a23b44c0956b2c4950a606a9428ac5702c428956298c7642d2244c44d0911589e2e885c5130158962ef88c4ac4718ec6d78637225d58862be84a8ac3f1b74370832cac3b192c32a86f8ac370ea418a8280ac33133cb0bc67d2291585603692b8ac270504043560f80ae583a492c05b005a2492b08c6710d8d583e01681db05720232407c05925a2203c252560d9ef60ad4729560b9ca6051477856098086445a252c67309493cde79b8f5d0b1e3f0a79bc58d0b163d8a2bbd6091e6e15dc7a156098af615e47da56058cea5812b03d60717ca1afc5e656078d821b1467144a78076129ab02c2f70566470a49ec04f127a4f8ab01c5052781580602c82a90fc957fe10080b89ad301ac6b4539d8552051c02c939d2bb5129601a84a4abfb0e942c48890abf7016c01581e101194eae02593aaa79f1a9c368491fa556247c6a253cb80ae076c8f252b5a56a023264ec04b27951f9638a87e498ef31c464e83df18ed1ad624c86b4894b149425251e589c24f3a27dc4fb0b4607dc8f255f98d4a0a7c6ae91150c7d57de03682cd016d57d617b91c2abe701b402082c9016d57c631b93bcabdf29643758a4aabdb114411555eb8d4e1acc16f55e9a79a0af41588f74abcf05ac9d4933c9b9311bc6e455e587ca5162af1c195235e0f749d855e1806e19e413055df8a1a2532a0ac38f28294aa6035803f25511e7e6ae886b0f3e1f6aaeec06901694b4601482a925a1576e02c82a9011547fe35291fe9cf700ec1304e759a8a0f2a242c44d2b7a1212733d5db1cce39ec1508e74abb7576c15c82ad1ff1576e80182a320692ac655e8ac70b9e2ac29f9c01527e529ce5e78a73010627baaecc6eb1741575e2ef8632abab183c31194c92ba74b8c31655d1832a118c56955cf8c3a08caae6c6c107d2) (q (ReplayFast.packedGroup 6 0x45d6053809b00494516154925681bf0be406f512f818601140085127a21e10a411844bf80be495a253c03722ba45fc25f84a690ef015443b51119a9647c4a05402980aa00a4b09510d8c1e18ba34dc69b054e586a870c14b243542b699087488a5f14bc3054011802244426e4c0111b91423e00895b6a1070044ace4fef802254227eac01122e93c2e00895749be300446f84eb780225592704c0111c1137ce00893d89bd700449a84de9802245126e1c01121c136ce0088df29b3300449854d8b80223c2a6adc011215904be008812e9a6700446e14cc9802236ca212c011084926660088d3293270044a74498d802249ea4bbc01128f525ce0088d98861f0044187496f80224d224b6c011240d199e0088666804b004401247d18d32016415c802d12da0a143e883eb01191f4633887d10f2525b602c8671057200b43ec87df22fe1e5c12f83f7011925a60a6912692bf012c9af49579ab64fc24aac9551ca21344727495589be13647d541f383e64cea4a5d337079e0a4a4a2c15503de00fc4a2493fa30646da49dc2fb172524b633e86f6924f01b416892ba92371ab41689224921f02d401f823291ff18ec2f948f3881e1cca477c2cd2bfd23b634b961091d31c64339803b05ee541a42bc6a500ce215a473c14505ee249a472c14f251d12760a1849c91bf00fc03581ef0169234ea288c88919b11143098eb704450fbe1f7910c916f05ac10f489b80220c2c18380c322ed1f7608b83068ca3004423782e706ca44a471482192956502401292d92909191e21b842d0731127615b82f51135126e00880ed256512665518cc885c300443448db2822f004408b80048007362c00191e2804700343ee4019803239541548f8c80330b0c1558e4a8023006449d801105c21de40114019919a24ec4c9865105c2126424d88df0032533caa54019803212742f38647119a24ec4c988b70ca2004417088e911de239435f83e50c6621343c587630e764674ab5449d8032191c466893b132622dc3288499093a16bc2d8873b0322237c46988e508b60f94319884910aa1fcc40483af084211f2469c8cd1276264c469865091bf24ecad7899291a7117c56948cd9276264c45b88cd0ba223b2466c93b1326589c49d89930c4a16e43288499093a16c40c886352216212449d89932b5e18c2465c40726fd23162c88fba917f1114af248b791a60062453c129035d196641788288033006432c4651802225a200cc8c5002219443198849221618a400c88e70c4a22fc8d7895708e60b843bc87728ca319441ac89988ca3194445b4663a63e212a32fc44107de11f2328c6510cb324ec4c946518c5259ac2ae897280330b8400c810884ef0ae447f40238ee61dbc23994f4803f11cc3b940198ef2004600c80110045006600c801f1276264c30686131a9e237a008c46d003e113c32c86510022120c4bb913f082a1b3c13b91c5121d008e49d89930046233401188f31276264c3188849221611b417088cb0bbe574448d810b0cbe1dd43a3895e8cbf232c6be898c80472a7c00cc8b70032091c4b64019914e24b4170801f12160b9c90984690426113c32c80230032198c965843d225e0c741b8865f19c20a62453c93b13260b8449f846d042a371cafa8de9129625bc46585df0c1a18cc42587b90cbe229c46f8955003d197e32f86510a6e1bd26f4c01f089e0b8432c802300320044331921305ce242c21e83c106e20a648998ce10a7e482a49fc01f05c224b4909890b25f24b2c4cc893f1bd50ace23382b29acf100c8c74b698bbe23da49fc469003e113c24182e112160b9c011866311020b3c49f843c931311b43ba496f92de25de00f844f05c219644bb846905ce52cc49b8de892ef007c32c80192b9645ca4b7c8d305c2007c485892d8cbe19643288663002e246e1708b68921711a48a548d79f2a3f9418d8efa914f0d1419e890a914303c41824899832a58e200fc01f2c9122563dc884b2bad007e2ae801f1276592a24bc44b26790ace20187a884f3593c7c24275a786212a09dcfef05664c6200fc0110ca204ec13a82791276264c32f88d30dee125cb1b801f298e228444a89891fbd007e49d899304f2234c24b88990cb2194409d86cf0022007c20592cb29ea228408185692bda179c0fd8d66892f23cc312849711bd226632c865102761b3c008827504f2008c00c801f25ea471444c413b84f2197c32c86510cc604ec453845111a6005c45082e10932007c9518de691a70b84008953a914f04ec13c893b132622dc4698d43114e125c311898c91a722dc4798625092e229e46b833711a5125e30994d72ce904ee24b8279082a11a4455893b1326196432886cd05c2126c2aa92fb12ee229c09d884b0c62233631288f2914f1ee4b3a88de892f09e449688cd092e229c48d835112dd125e24c84972c5524b620a84691156237c2dc82791276264c12388f3125a22dc31294dc84f33f5420a80ab0cb21944008846d221209e4a8982e4a04f04b41954fd58aba25cc32886590da2197c37b82e11332243c3618fd50e2a3f4a65cc20103ea16d24c0c5df0c5d25f622893469277588cb18493788164be2499c44d268123ee81382ab1ff923deb2993ec90c70bdc43148e18e7a342a170c2e111c225a44cc834f125922f645e88f721de1d3c84148f78e961d6484748bda11a) (ReplayFast.packedGroup 6 0xa162a68fe48507233c3528067053e09546b08e5d23fe143c1428fb7112e4ee47f083091d9a231c12e89fb0f96444c141834518390a164678d611cba143c8ff84b7053e48bc1428fa705b207d405d4d61805a470c76681471ac1470e01688cf053e4ee47db867b26361f2c4068675238635647f082f30a3e1bea467cfd9258e233c9b38d5ea58f3f64352829f04aa09ec26784db09a6135c72e8fb71f9e47fc4678043102e357c03487cb1df6444c6ae48cf9fb23b3446784cf09a64d547db48cf8d4a019c14f88cf1cba4c6c95fc02d0ce21e443e5885b0116470c1a886c6919f19c4352829f26361f2c406885b0d8e1c647f088971f6e00ec31f88cf04be0bcc3969255a4aa3fa28ffc6a5053e053c0a68ecd1df60bd40198d5d0f3e57e43ec851f1f6e45fc6a388471fb10a161428f450efa4dc43e58fcf238e47fc2c492be850b1a9403389450fb2206414295fd23fd48be7e1829f245e0b641d18fcf179716d479b8bcaa45f3d8c14f9306a44f152c19551f1a3e236fa902c75d1f9d46463ae8fa6871f0e3c9c05159805e137c963514589be4fea89dc00d00120732847c0412725416e31d850b0be1406610b897729553fee425933a9feb4fb48ac933a9eff0fc449a4f53a3224b6278fc3f104a53bde22288011006442c3dc863503b20882402c4411009196e231865a87df11041f748b78c2e22da768c1732ce13afe01c96209d0b13647424e7b858a4f2a6fec05925a136fe02c91449ad300fc6b44d6788ce359a493c511124d36d61669614993b07c464e4da98cf639ea1bdc37b2bc136663788dbe900b0f644024d8d9ba6489a6c1c47725dd2ee613d8bb8930b364c6da494388aa423a1b3c43906cd24a633e939891b70fac9dd48b387d637f2456c0331b511e8e15c87a2914319f478f4269882609a244fc4731b3122369a087708e6f183c5ee4653a3564d449374253acee18ba128c4291a29003e4948251001d045608a8f2b0626418a128c44f2b6a1b9c000825104a611b421e400f8ca624a44b2800f111a250c39b889e911b0d041a188ac801f0934128800e8ca7194c49488db12c9194e494824d04a222cc007c6610ca6114c007466188ae2282329c6610ca609441268305111a56d2451c0331146470a4a8d53d1dee0c5477549358c3248e2498c29f056e4172496c3d906c6548a3c6c6250f1a4c62486c4770879236e234959c8e6f0d641a289348ccb1124515459f8b3e182a2e1c4450c320882010c5c31a4d003e4a88021001e063446d95090ca6199439b94f7130922ce4ca83591165240614f82b720b5231e17c82f71d7d1cc617a8d828def18948d746d38b9a1cf43b0465b83462402240c807106618c20c2c5cd2ad504ee2e9910c822b0c6418a8f0c803b11b43298665125a04ec6c6844d08a2120400e8731030a54244638f5312a205a446d401d925a04ec6c68451089a24a408a84152a12194c33287310cb6003c126801d126203fc05686d312a2243412b86f69b1b24a408a825104a610f412682f71b190616007802103f6061209dced1049a093c09d829d0cb6194c3674ed1925a2434a80865b0ca6143c366493185f20bdc768492d822a24b4126892905ee3e12496c11504a2094c496843d049a363417b8928925b1204226824f0cca0934496813b288609341279509122924b62409585121924569e6965a822b000408a913a91b33fd415590188def093c1268149a04a0aac7fd4115822a0a7432d8653049e093436791c4822b04544868451089a1bdc330824f001e0944332824d003a540448a9443125a03fc0a48fa11efe3e3c7ef83271dea0ddc18989308def1144226800f0042120490289510ca61994398824d245d0456228844d0ca6093c00780210cca093448682db022a120490287310dee093491788d88def231c4a886610ca605a437b8f3e822b093c1268114922b19844968665049a3b247d08f7f2a76510c48a83771fbd56761288253089e56d4ad5843ca79b0ad414f8e7692ab2554b1e4f7dabd24f347c682a31ef94a2e8c3928aaaeb15242da556b8c4e065c8f155658e9e3ea2a9dc2f905ea3dfaa90c18d040554264a8872d13090db61b1952085c311bc173832d0426115c21e836b06da0b8407380f70049541e052826505b54216a8390730e9a4212a83c74f0eaa4362a7ad5ef140d53a641987f899930cb46648326a9af4aac48549eda3ee27b2740ce851d014da60098009020144760d183df0e7a118c88e49018b7e4da2457c9010475177631286130bba22ba7cfc365080e0e72417c61901aa48e23decfa71f3a1d447cf45fb8c3205ac45b84a10f7a1eec415882f0a5617ec2c054d1885a533e388832ca98f065c2e38ad2a90b04ac121424188ea04a4120547b8216377aa32c5d5094218542c352138e22484a9ecc46922114f0e2f98fd0a763171c3175351823a004298fc4510c3a504498f822ea693188c88645838e5a160a9a0c7430e7e199a99dc5c71a4d4c7ea92912f26514c663128f92a61711ac6f652fb8b7615b431692e30b054bd61a08a3085c30b9c17052d985ce45a4170c32722460b8418252b38eee11b43b84ddf8e22377a3daca9f16d511f60f687b508f949ee8858634a40f443c00891aaa3c7117c8f0d3b104754676055820ca26b11141fe91352679460e30b817328c945de38587070ccd)))) (q (q (ReplayFast.packedGroup 6 0x36d417ac09d1f290376014829d01ba3e9c17a8f83057a0a9472e8db51f290bd634793aa81bb0aec050d3c11f0500ae14e82c113a500a606e8f830d1e00ac8ee8028809f3f3c0279190805300a47ec802b1f9e03747c180a1009f122c02740dfa1163e52050c2f91fb1013e3ab8fe88057028477d88cf1cba00a47ec84db01be3e5402c82c31e8a00ac06e8f8301423bec0278fe505ea3f8438c8905093a1c6a17ac68f0a664b3a027c69900b2013c18a9197273a19ac7668fe10a7a0c0c87040df80523f641618f45005603747c180df1fc219ac38c82f51fca1a541c58fc309b61c6c02d86c7093b051c42f8ecd0f2e4fd496d8fce8717028446342f581be3f840148fd901ba3e0c0508efb1e8a4d2c1638fa7093e0b0c26d8697112657ea06fc0291fb203747c1804f14023f3c3ab875d1fd23e9c163838e81bb028477d80291fb23d1401b80dd05ea3f8406f885d22fe357c0298ecc81bf39747ec82b70a963f0c06f871705090bd672e8fd9056e00dc38c867522fe217446780df89b623b206ec09d1f2a3f6415b8671008603743e7917f10ce217444b8fe10e320bdc06f8fc30d2e0e2cb088fa7099e0b344b440df9fc2010c2a884f11fca4a5428f84ae81bb0adc6af88470cea3b341798fe10a7a4902050c0df0142140c72e40a181be133c06e8f8300523f6402a81451b0e02843f28ecc81bf03747c1809d1f2a00a47ec82b71e8a00dc06f831106323f9417a8fe10e3219d48bf885d093a39740a280a0893b00a47ec91ef1f4e0e2c7e192f106490e2e34b961109ae1b62050c0291fb203747c182b71e8a00dc33a87d30f2e1c6404e8f9510ee02846b684e31ec63f0c6a68fce85eb03747c1809d1f2a00a47ec8f45006e037c18c8fe50d660c4415b86710d0e0e2c76681430182357c17a88a30fa6147c3cb84b10012010c14b91731cba0b9405083b91ec5037e06f8e5d00aa05142598fe107163b3424e8d870e2e136c7f285491f8512ce15b871906bb19d417b887281bf010c1ae80df1d990d7615b86710286030424e82f511461c6428f92c91fc1037e021809d1f2a0adc1c58fe10e3219d417b87cf0fce0d7409f84b32bee1a2c37640dd9e8a1a3c06e803100563b3472e850309650376347804f00523f646d680dd1cba037c164806d127a4d747e186b300c23f9427784cf25ba36f440d8ecd10de343c3818fe089df46042ac95f281bf037472e868f00523f647ca8d4b0fb21e742818897230212cc7f0851f1d9a050c06080de81bb1a3c02780291fb23d140a282c301ba07840ea8fa71ec613bc7ca8d4b0fbe1e5c48e95da89df0ee416393c700ee0a4c14c8fc306221a4c26d800281bb0b0c6d691111f2a4f0406e8fc327c613b416382f9a3223f3a06ed3c1099e0b0ca058791238e015496e40299e8a159c77d82f91f8600a47ca809d09de3e0a014d1db1cba05140158055117613bc0248f831d9a0ad417a80c10052046418888c1059e3e9c37c8d710f9a502a014c0c100561e943d3879d22fe1e5406e825902d200a217cc5671df63d149dc85011d9a00c417c8f950f36351c8c08e5d1f061fa440b8fce8f370be47ca93b91d9a03040a185010d02147c2998fe101be1e6c3d0886d0fa61c0c7f293cf053a0b2c12e8f8285f34ee476680c10286140434086a5013a3e0c3f191811fc2147c17c80df0f3e1e6c14e886d279e1c0c7f245679e8a2194038806900ea01cc7b18e5d1f863e5404e8f8300560aa42b38d6090cb21947c188f51ac3580c7e749d3abfe3e9a47ac8651f0613bc47a8fc289df13bc9e048f590ca3e0c47a8e5d1b5a4edc7ca82a91e8a078c015805909b249a247ac509278121967a2809d1f2a4ee42a585011d9a3f0c3f48fcf102e3974168804312d1205e17a8037056a051c0f1805b1b22021c7f4879322fe35c468e8fa68fd30bd401b92851cba0ad40a3805b0fd20b3c7d386f91ad51f960298fe08df3079c0f08fcf24e63d12376c3251f4d1b667e79247064b1d647f4428383de3d1204ec3251cba0a0c7e1809d1f6e476c7ec86710a92225c7f28fe10e2e0bdc36d89d31df6352c3ec88650dd9127e2a88fc2813b02744e98efa813b00ec1418fc3064a3974037829f04aa09ec189805f093e3b3401e87e5027e13dc2a48fe50d3e495c3ec87db22fe21bc33a863f1fc20bcc1a8853b0db23f6440b809d1f9d1b6633e86d90df11f9601d83251cba127c766803d00be0a0c7e1829f0a92053c7f2869f24ae1f648bf86750c7e3f84179853b020602fc47a449f80be0a0c7e1829f0fca5032192c3251f6e00b41418fc3093e231a4fdd19707450c9602c82831f860a7c1928fd90d3227ec92b8d4b1fca154477d49fb805a1f64889917f257e357c33a84cf1d9a0e2c7f049d38506233e2a58fc2918f152c77d449f86260a0c7e1829f118e19d47f088cf093e3f62467c059053e1a6427089d322264afa24fc283093e3f0a463c0590fcb1f2c889925707450c961418fc30a963bec14f93b91d9a0c941d1c5491fc90c9634f938e85070a7c03388cf05060e8c72e84d509b23edc7e793b91d9a0bd40a385271fca1f941928fe087470a0c26788cf0d4a019c14f88c71f6e00ec33d84d11f9e47fc1d18fa713f61f648bf938b0cea18fc9d18ecd1fc20bcc7f4853b2c3a4e9a4fdd2571aba3f942a68efa918f0a0c2679303119d) (ReplayFast.packedGroup 6 0x1a0c16a8dbf23a23f92045cfcf246a3f0c023924f1f29015e0238f9500b200a47db802f055a022c02b87df0f2e2074489808d1f9e076c7b1923503c1022e0148fb7005e011c7ca84d509be3f0c7e792350a963d8c68b8efa80af011c7ca8059055a022c02b8fc30a920372045c0571f86011c7ca85511b7e3f9202bc0891f0609340238f95055a01640148fb7005e214c6ab92751ec60c441d280df103e1e6402b808d01163d140e9813f009605541148d5b170d08a60a28efa81bf011c06f41e1a1163f0a06ecf951fca235c9cf408985ea011e0148fb70d5a011c14e82d105960b3c72e8f831f4e00bc04484cf09aa137c7e18fcf246a152c7b18efb03b6502c3c9917f27464e9c7f4408981123d140148fb7008e0b2c7c1867b05a239741678fa7053a093c06e8fc300b622b476682290f2645fc0f0422980523edc01788772c1e12c20f0c0291f6e011c1658f830cf60b4472e80dd1f86016c4568ecd005e0b3c7d3829d2c0a18fc7f082f30a761bea06ec0291f6e011c1688e5d005e0b3c7d382cb1f060a7406e879322fe581431f93a31fc20bcc92a40dd80523edc02382d11cba00bc14e80a190ee231a044c0291f6e011c1688e5d005e0b3c7d382cb1f060a740f080dd0fa61e5ca058efb119e015e26a95fa808f011c7c18089014239740148fb700ae3d140a282b51df6152c7e184d500b609dc3208fa71a3a3fa2023c089014239746d68147028a3b3477d804700e64d7a06ec2b90ef9022611480a11cba00a47db80571e8a00e412e8efb00aa037440a87992816022415a84d509be3e0c7e189091f9d037612e82290142397402b8f450d5a00a47db82f91fc21f5c06e84cf0a163e9c10687a3057e26747c188f902a10be60508e5d04ba3bec02a822900ae3d1435680291f6e36b433993f11f9e142c91f8fe91d7e35446c8852509aa3e0c7668fc3008e01ec9af425d8452028472e80291f6e015c7a280390a963f0c26a805b01121e4c8ae8d511fd219fc68c42298142397402b8f4503c207547d391991ec5028602b8f450d5a36b49bb8f8301423b341148efb0a1e1f5c7f082fb00523edc292803910d61e843e9923f06f63fa2114c0a11d9a00a47db8dad26ee3e0c33d86ad00ae3d149a58fe50a1e1f5c7f08525111621a4409923f1d7e3fa2050c06d0a1e253202bc0570d5a00a47db80a11cba08a428584f51f9e3f0c79b805b23323e9c15f91451fd219fc367422984524e6c7e74229814239740148fb700ae16246a28fc309aa1ab43eb8fe1049e36b479b919900ee38347d3895f04520afc0f38f831df60c5c17c40a180ae1624493850f260a3f3c9548f3680af02849d68f8300ae39742878db480af00a47db803b23323d8c02b80dd102a1e649cd8fcf09be077415a808c81bb00a47db939b1a3a3f3c6a98fe88143097477d80dd014239747d386ad0fae3f8411488c11f860afc19242298d5a1f5c7f08fa700523edc6d682bf093a3f0c03d8d452556257c2a1846f1f06127c26f8fcf246a247c91f859b26fe10ac21b836b1fd208a41bb8ecd061a24ea24fc7d71fc2015401488e71f6d127635687d71fc20c960148fb709aa00bc43b87930f2245fc8e3964510b23e0c9fe8fe484bb03740508e5d1f4e1ab40148fb71b5a01cc9a5895f1fca0afc7c1854b0fae3f0c7f084d500b61a74b2291c90981037606e84f51f8503760508e5d00b6133c7d380291f6e142c7e784bd1032207c8ae87991aa623447f493df1f050286127806d007e244418880a1255205546b484cf09fa009409f811f1f8602fc77d8061253e12f2050c06d12221ab4912846f26fe0f3c287803f049e01b4356922506d6009421b891108de36b47fb898d024100a606e8e5d01423f6401492851f2900a612e802901423f649398fcf01ba3974284832525523cdc2da8f63013a3e0c9d68fa7054e2ee2192c0a11fb2037472e82b185ae12ca050c0dd1cba140c050425d81ba39748ed84f101423f6206ec0dd1fb209747c185012781097601480dd1fb21a04026825d275e3f0a12ec2b5005203747ec92731f9e136402d84b7005a09747b18f3703ba4ad212ec09d1f2a00a406e8fd924e63f3c8cc8fa704ba3fa428093b484bb19e401688d106ee0ae49f440dd8052028406e89031fd213fc1c540dd8142133c01484ff0a6a14cc7e78ecd1fc203747c182bd062e074c0ee849f1ec5037606e849d1f29037605084cf00521a6415880dd064a1e4c3c8917f238e13bc27f84eb0a6a14cc7e78fc31d9a3f8496b825d1ec632747c144efa7ae12ca192c325096702747c1449f82aa013429a8531223e46ca192c0a1099e37f4766853527ad037605084cf1f4e1aec03f8029093e3b3419280a1099e03747e1805b1b0e12747c143259f2a0b8c3e88f8327be0c92258cf63225e3bea24fc4b11f4d1276014868f093e12747d344b1805214d44818324893b1274902449f858e4eaa24ec4ff01410be68978ecc81bb02842768fcf00521d743ab8fa728963fa2050c029276a3fa43ac80a11f4e037401493b51fd219b402682f9093a02747ca82cd1cba00b48d094770a3e3f8433a871905ee1f3c8bf886710ba1bbc32186c6893b0be417a80291b5a0b3424f8e5c85f300a46d682f91cba02747ca849d093f138c26d8fcf1f8635142cd89e92341127606e8bd087171d5c7e742f98052)) (q (ReplayFast.packedGroup 6 0x125424881970b2914ce22691fa8a5f16142fb85868a13413446c44fb85fa0e2227cd1f714ad13de5e98b9b0dd62f821b6cd7524a20db2277c493092a1e12275c46f297d13061f283eb07be2a52048c2a1012112ce0218509260112c63968c74894f114498544a588ae08c2198c4310661127e24f84a514ba05cc55644a582d205b458f449f96122a5c0b58c84893b1b7436f449b829e00f4034920b049e239213fc31300be09fa007c00f2031122e007888c884b003c32943c5801e44ba1dfc00f22e90e8e00791768717003c9a0437b801e481a170c00f05c10dd6007931e864b003c3284317801e226a188c00f093500460078010861f003c6e4430d801e250a17cc00f1fdd0bd600791d88597003c78542c9801e3822162c00f0d690b060078df2857b003c6f542b9801e37a2158c00f1b850ab60078db28547003c44f4285801e362a141c00f1ab504be007812e84ef003c6994271801e264a12ec00f12ed093e0078998849b003c1874229801e25ba0f0c00f0ccd0096007802481bf018c93b400f801e259406f8994803b1cf4014400f803a0bcc00740df869e003a06ec455166902e621a8772814303cc30f812b224d027688593188117114c990406184ce36aa02bc1df03b6394a023c3c5077e10f2015c05d01821e0a014c0471fb200a47db802b09a63f0c26e8fcf1fda18ec2a4804f93121de2015c0291f6e013c72e802f00ae011c7ec802b10b6217c8e3879710ee3bec2a6854b1fca3f0c34a8a7c8057015c0238fd900523edc9698fe50a9a011c7ec80611f9e00ac2798fc30d2e00a47db804f1cba00bc02b93db1df5018602b80471fb200a47db92d31fca011c014804f005616e42a48512809f00ac0238fd900c23e5404e8f830a1a013a030c02b008e3f64030869709ee3f0a030c02b008e3f646d680610e2e1c647f28fe10dba14347e787571fd21a14212871f0dea14dc297406180ae00a47db80471fb219bc36380291f6e011c7ec866f10ba457442d91c700ae00ac28684f71f9e3f0c3ab8d6325ae3fa47a28f6303de25140aa91791f05015e0238fd905860adc1608e5d1f063e9c2458fe9008e3f64015850d071500ae0308fc3017200a47db80471fb219bc045802b1cba03747f4805722ba037c7f084a51d9a0784363885f0f2e02820f0c0471fb20a7416282bd1f4e50547c140a1805e028206fc0dd1fd2011c7ec80291f6e00ac72e802f00ae457447e851f0b9503760238fd9005639740148fb700ae45746a987591aa23f3c7d38fed1e8a18ec0ff85f28173011c7ec86950745022e0238fd900c23f0c2a487171fc901860238fd90d2e00a47db802b1cba00bc02b915d11fa147c16183b31f9e3fb431d93f70ad1015e42e88190f2600a47db802b1cba00bc0238fd905864b4c43b8fe51df615447e183b300b61a5c7e784c123ca16240e985f10c763fb2015c0291f6e011c7ec80571f2a02e47e186970056022c06e80df103221749698fe526963fb477d863b00c24e3426040df80523edc04580571f2a01b406e92bb1e8a00ac0238fd90cde45748bf8d511fd2037c7d38201091629b42538f8281bf01b40238fd91b5a46dc7c180410d1a55849ae40dd8116015c7ca80b91f8600ac06e81f711fe3fb206ec0471fb21a5c0148fb705923e0c4748fe1059a3e9c03687591fd23fb434280dd10ba4b4c7f2863b0d6610948a6876b0ef21c8497c837481bb45748bf8d590c7e147c17986fc8117011c7ec80571f2a3f3c04582cd2321022e7e7808b0056011c7ec80b917964de48c8402b808e3f6401582b71f0500ae14e80b900ae3e5403680471fb200a402082c100563e9c7e7848b26f236d479b85770b6a336205cc0571f2a01b40238fd90172037415b802b00823e0a06ec0571f2a351405c85a301be4aac46080dd1f060104af9908f28fe232c13840dd8172015c7ca806d01be4aec7a288c1255635142d180dd1d9a00f44778fa726fe2eba06fc0571f2a0b247c180dd1d9a0b347d380b900da011c7ec80291f6e15240a78fe525624b4c49f8f4481bb011c7ec8d6f074502e67e780b900ae3e541668fa7008e1d747ec40b99f9e022c02b8f951a8a1624036824f00523edc0238fd90cde36b495588c1074a11bc05c80b7036e232c0968f630b663bec02e857323e600947a2898d0e11022e0238fd900523edc01e803f00823b347a28f830af21cc2044c36b2969015e0238fd90556015c7e1808925aa3bea044c0471fb200a47db866f00ae3f0c6e0828480af022402b8efa811300a47db80471fb219bc02f89fa80af01bc04e8f830082011c7ec869900523edc33785511fca465c969831500c6217442d8f6322ba444c14083a509f63f3c0a68d63050602d2023c0571cba49f402b8e5d008e0ac47ca4057808e3e540148fb700ae3e9c04484d509be3f0c7e7809d1f061a0c27c4089808e3e5415480571f4e00a47db80471f2a022c06f8f4503c23e0c16a808900b2255c33980dc83c3016433d82a312ad037e02b8fa7008e3e549d684b281bb4c9c7f04089808e3e541548fe50116015c7d380471f2a01640448f83275a3d148f892da8117011c7ca84b301163d8c02b8fa7008e3e5402c80291f6e00bc9d682d51e8a0754154808d0f261e448ae91131aa236fc7f48fe5282a4c9c766880f1fc1022e02b8fa7008e3e5404580891f06) (q (ReplayFast.packedGroup 6 0x1bbe52986ed9a060d1463346df992a1ccc67c85ed0d0d1b761ac8d028d8f23340a1955a8d6b174c63046938216484a339d5490565165614385948cdb0d5c5f14627850e10242cad3e7021634da2c1c7c1263114ae2e98cf689df1b041c083f5294d139e1598a151acd04beb1a91ab034e04ba061d2c52946030c15c44e588ce102445544958f8a46ba249c16d0b0512462279321080609dc1378cae891f0ff412944278eee4592128d67313d506ce188942281e706cc2ca852b01e506ce2ca80f3036611e424740f384a2259c07984450b2a109c31184e504a206cc23c81f313161d1c4ae95c72bc9109e2728251036611e40f9873b01e61654309820f092a1244249933f0c5e109c211884912ce094c41b84e70c4d06ce0d988f0876311cc3a381f284a306cc47883b10b2a350c29583b124c206446a180f30b2a184c107898b04a2188c27743b18b2a23242ef859501e618cc425882d0762261a29ec747056506ce07985950c2614f412881b28a7b14f42ca465981560822320c68b0959189eaa0898a891f538c24743b182d60ec230bc4450346189c45745fd88e61d043ba45a38ae237e2079c4e501e626422bfc779026903ce29e80f281f303a407c80248acf132c2d8453d8ba2261a247c5df091d109623c84248a5717142e8897e89db05fc9be94a3062206d40498204891f174446143b1891e1254307858081e713944c880f30c1e261a079c3b101e5139e1eb83e507e20ff44ae895326de23221d8c48f092209440d988f12cc2498427385a307623eaa273c1b311e212447dd84c50d8d0ec627284ff0be5094624784911b3e365c6cd84ed132e19b435f897081e703cc4c54211a58a0a0a0f9c7790ee106ce24a84930422189499f41238ae606ec0bd900081e72374079812309ca123c24a88b512f626443118611036605844c395d30b0106ce27289910c22188c2478493036618b442588270a56035c4958457045506ce27289910c22188c2478493019a139a0d4c1a903660c42091c3b1024607cc0be817711e2047493741f391e2094407680e103e50946128822a83e70ae4a42412381e60ec42ca853d0c4e0844247849103e624ac22b80f10456261c0b0817d0246159a29ec60f0c2225d20f9c0f30b2a189c696862704221254249884103e6123c2488d971b36367c69793d709da363c6c982fb1b4d07ce247849101da048e6cb8d9b266a367a079c3b109ca187c29e80f3224208c4a5c822d085610a44c881f30afd0476091811d004915fe21288f083e7188c0b08589091e124410889870ace365c6cd8d9f0c2e13b40f981ff1cea257229ec3b10a7a23c445a9103125615fc1a689668aff08b423582ac8a7b1654311848f092a12444c388b50c1e185c4ae85fd0afe1cec4a9954108aa05fc7cf853d1071185e24a84910d6915fe307848f092a12442fe873b2a8220e4416872d0afd17f630786230c5e21248859319259625222cac4e51321159e24784950926183c320453d8e5656221d8c3b1119114a609194e089cf18acb3c852a8763261c27384e5092a12444c888f10c46443442488370b2a0644930427d84fa0ec2273c4e5092a124c1088627032e14f441e883b0f9208ec21385fd0c1e2642272c4e509ce156c294856728de17ba2b3c8dd0ace139c4c545678cb219cc31389870c2e1394247849509224acc39d8593107220b42b388c90b0252bc0b989528ce716fc4c3465991e2139430ad3290a9a469a2b2c54d2651139e2728565153e139a2b2c6150a5217942b286df0cb115962b2865991d614a42f288c309ca12449598777236216942d08959032a3d722b2c6150aca186429485e50b72123c24a8581106a1efc46484e50c2a125c4b0892a89cf139c45a456589ce22d42b2897a8c2b19cc46e84e709ca14a42dc848f092a124c30e9155261203340b0855f1152185429586590b0119ce46e84e509ce25eca4588b489cf1a4c4bd898709ca14a42dc848f092a185427388310b020584a1b86ed11b9139e33984e50a5217942dc848f0926209441584e70a56033406a915511711a4e4c386dd0d261bb630b85290bca16e424784950b021b7e0b588c88dbb2374272861b261205841ba85290bca16e42ad848f092a1a4c2c0852f0bea23c44b888c90e5a139c4a98821221650648d7895c8d2714a42f285b90ab620c4412897109ce2322294c52909cb13944b34529891e156c294851f0ce61ddc7e88fb9233612bc7ed804309c6397a294c6930aae156c4b586bf0a52156c36e896a8a53123c248852889df125424884ee8cdb123c248866c89cb13942ab897a8dbb17544ba46d9a5261b32363d26f0aa2563235ac1a31b6e063c2ca4699845a11e415646938aae25e2347d1a127ba573a346cfad26b2394a343c72d1f99139e24784910106139a272c4e5132d19069c185808a533eb47e392831f7513963398641130e1afc24784910c2a175429484e5104620a2339c55b12e10dee30e84572202039c11780f708f20dea294c48f092614a429586eb019a4404495466d9b2e366c9418da28c832374320855f116919ae30e845722020f1411746678e5a460a329c42111b519461b284071afd190e2ff85b089df13bc41c85948c83123c24991930c3250a22cdc7672465161e3a385b48b0b1ddc31e45678c4e14f441e87c9042213bc2138d1e8a7b) (ReplayFast.packedGroup 6 0x227a465c515118e14e446548f981f6232a46cc1431df9234607d879922f9232e76781430a963bf211cc4590b0e475cac3876d036e06ac0da81b11fa21ccc7f588c9047220f44338133113d08e63998feb1fa203ec76785550322176c63b8fa903ea07c472f8f47028215ec11c8b7a918f085c9d94799808601341024587a3ae46c48eb88f5098a1db422c85890f324d342b98fd11f8a12f420b8586903f042423c94fe8f331314ac98589035606c47e88fc5097a459447588ec897b133c0e9829d0162397c02d84bd103e1e6404692db004e06347a345878416081c053818c897706dc2c340658b1212ec25e86a100ca2362446c5f3031228fc35c8f3a90cf223407580248edb18a448446b98d7227044d581691441116622c84730e8e18a40f9473985ce2432337c45f29491296a528a2688b31294b30866f11a2179c262876d02fe440cac888c7269a17fc433809b0412104c31487791a561ce403e810b0a9a1dcc22c88e913b9231e33784a52cc2440cac8819111965564b1c88c68edb19bc468821308ae1294b3085e711f24d342b984c50b6a549c2aa95910ae218142ff84cf0c520bcc3bc8d2b13ba28f4aad810b280e1db41d1843d0cd20ba41df88fd00fa52dc14e82672ac643047528925204123f622b882312da05f411948f98cde558c46548d18c521294881866f147e2342465c4a52cc219bc3148191115234ac4ee8ad308be119450644a591fa18a448988f90be6133c92484a50cde440cac885890ef227747b288cb1f8a019425e881922fe247439f891f07160e8c28d87730aa6116408588e8923f0dcc179866904de3e141308da9005a3ee42838e5e923b0dcc314877905e61dbc2db87070e1615c40f0826f1f0a4d4c6d48fb8894b19bc47e8629122622d488195910b1212943bc89dd0bfe18048d88f651fa2232c76785f32492133c2db8fc50e7e019425e881922fe2474085954b29a524761b982f30aa60e8c285826f1fb647547c2491391fa4982488d545134d24161fe953e898310642608f9c91fb23e42d2866f116a064448291032b2218a447e81f292131de4465490591f21694314847903e5240e038916e91ff18a4881856891fb116456989dc91f318a433788b50ef23f4247ac6290ad123c622b822e91d3189459048cfa3424f7411548cba36223a4260c4c1119519be3378629119e598469591032a9e23b444fc3590682227a477c7571fb523b642d86250c62212488593190ba23122475c35306b217445ed48cf8cde55342e885df06b22af2466c34116b91a5e424910b26322de2337c6290cde1de48818629119d19be34b866e8983130446646978c521de47e885f3099e1de42c492490a1613fc2868fc51fb63ee472f86970976207c3cc87531cf6236601485a51ec919be46c866e91d346c46e2466f8cde239e3998629119223763bc8fea91b30d643148d2b068231b2337c66f2206235e31488d18ef2233e4238fd08cdf0dcc31482f30ef246c47d48fd1083a17cc924850d0a1613fc1318fc51cbe3f6c7dc8f850d2e29f4016866f257923361fe83f1152512c62588cac915b4d2c45648cb89822a741fb8c6e919348ac64148c78ba228b21f0c3e11349230e39988c290cf115c0bf937d10cd230e8f590e29173192c35484b50a2522d62e885df135522b61b283d48de31bcc37881e0911b223401248a98c1e2942451d4731482144a44fc5d118c5222e073888a9137142c16f4897a31a00fc28948938b9e18ca446c96d25fd222e07b827090ef180406547298ae21ca22a7c54f0b6d21ce4f285b090d71104a8b486990aa2024a52483d836a20f2433c2331047039c411486588ae17fc2b984a5045e03dc0c5485f80de543242ec433259a25b242dc5d116e521662f3918490a751a4a5b8988908f179c2b44841a5264c9241ec1ab004920e61fa86c1284d1c0e0d58177040d0ac64b6843c83830c14184867d2839048e09192c505620a0c0e0827112da1c0a108c123042120d62e88cc690630054004818a8a5714ac561482b95724f1456048298baa1cb43b2477f8efe1f7a413cab9128d208e07b80249043174461344938bb2124a40ec16d03d11c8e44a94de8ddf1cb40b68d888ddb1c8c0ae857487e702041f981ea88e30854202826306ca4c84323847124960ba40bd8024858b3764a0082c48dbb294c36e8c2f06a2340a36ec6ef0dba294c376844f1a060d5ca598be28dbb1b745294817882a204e3bb80bc8feb0d8c1ef87f4901f25f43f4c44f29661e76173879c87830f0439293ee825f11d43d3812e8fcb069c8d547e38892088a3e8d3192216212431289ea8d0f174434347838f721e0a3e6d2591b8d1f26021820c8f8b113c8a047bfac524292156c479055a1e9e22b952881f303e48ab47a38c3e4c240bb87a18a2a4b2c3cfd49d0c151e763888d8312151e6e36083f50ec91e568f394de8f0f05fc103478582fa03dcaf64783a8c233e2377ca530dba19b43bb91650ddd03ce3bd87ca805703cc015477b81e61dea324c0f30c911dfe07987868e6303cc3bf47218d7e1d8a2fdc0fb0509175e06a85d70bf51c6e9ee91a125311c667dc87098c763eb2336ca530cda1b7636e8ccc8e07147497941cd9c5244a40e6466d8cda340237ec7331f991be62078db08dbf3774856466d94a62b1468186ef0bbe1b7c883840f0cd9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26461329244848b0194227824526f52636131898b8c8e44ca4c3d1e90e8e4baa16ec03d0012099489e830905ba251a4c2d1e90e8e55d21f0c4c50b6a0f849a649718f1a58e42ef8a8692af131c03e4089837a0222465c929259d13ce17188cb05b50e8e0a28eee848b0e8c03284150c5217cc28584f30a1a11fc2078409089e15544ab854d0a8e25c400b9361011e4d3c31094ca802f1a24a958b870426219411582450b6e01cca9387430e7e0b7c8a98267002d25c623f91ab0b4a371a4abc065082a18a41d185f30aaa142c279850d0b7211fc2078409089e4ca470b895726d214ec4b892e70b6e181c28282fd05be57ac8b94971a6d2485c3b382df29f6501a4abce170426219407b88ff05fa10f44ab92a3293d255e10985450ece182c2db860d03221ccc4ab89710e5a25de77c81451cb525c661f955316c9255e4ab9553170923fe16f88ff254608bc418921f242e16da47fc7672bd654bc2db472983c21ccc39448b98ece16da29dc87126d225c21d1c06508fe103c2048415089e0e8c29d88ff0a962e1c4bb958f0b6a17fc30286070a0a15545f782eb23da22e417a86cb12ff099c16f48ff8a760e8c47f806508fe46ac31485550a9a151c48ec2151b8e18848cf453b80ca4ca41d184cf082a103c47f8189053a113c2aa84c52b2614ec16680a90a060b4c90685cb0d2e1b1eac98a650aee1e34632453bac16385c53280cd0c4a1e3431888491096442c3dc891d0446087c20f84490476076454243a380ca105420788ff031211fc3148569074615342a5853b12f649fc363849f12aa25049e0853506111b1e3638f3a92f746ac0dd82828a7753f43798909269d0e8e314856900ca103c20a897b05b20b4c39983a30a7614d4472869100d6132c48485b48747113c18483050de610dc4848729074626224bdc6c72c1525e62b9896d0a0925de5c3934c91ff019420a8409081e11fc47f8213089e1ccc4328977269a48cc1e19153087a0e2c365826705be02a4281921f0d220bfc1154977a27a458c90c46c78bbe1b1a4bacfc705563e2a2d9c43d0a0a549c2d94971aa06071a4b7c60708b125ae173844f28be45424b3d05103c1073e0e78e351c9a07947294965a6520192255c0490956251a4afc64b2665257630385048aa31544a6b404185ce4c5c05b804124892566b338fcd0afa3eb24abcb592c7231024a9c46905ce113c8a886712c3e1bd24a4c21722f5251ea0f8308928b098c65791328d8f18a43638345156124ae8b192170b6923b69b4928e91af184455b4867a2c652b4a348293296e4852423c6331092442c5ae8625235e3112393cea5028a3c92363ca8b0b9e2a22153c2a71cf11a5e7c58fbb25aa3bc2344d52b2b1e062a338c30b0d120c12282c727087913fe0128823019511662b8872722a6078212dc36302d244c211cc8d71fb50196466806504b628f2032c25b00ca08e449d869687f3313c98c8b768473155450741b18ba23312032d1d704720dcc22c82f311ea133c2628fc503623f4428684ff00ca397c7dc881922fe36a47c2826d028e0514767920b1df906c68eb84592b26096caa681b111d90f863b389e484b7475c8b2825a84d309a4433425b8c520fe42dc84590d8e4994495825b0216552c4ee425b84b614548eb8daf07f208e41f0859d0b421cfc3a1860b25420e8c37885391ba90f868eb83f904b618a46d7823907c2145422981f30ede10c4219870b0a0a594488286f10a6e46e2282d37d04de09b41d188670ae2132c0da85b687c318a42aa85f284b70fe4314884704721b1c1fc862923ae23d426792491f8a019440c917f04b646c41f0425b86e60bcc14e82631f0a096c31f86711f7214147ed494388b61174505493f90e246ca1fcd1d71fa21b1c2e88a130686293a1f0c41d1f520fe41f08e9c8d1712b43458984927b0e2c3b749098ece2422489c35906820d4c5d546c78d8e23363148d2a8bf317e4a4646c79276244c30986c7119924ee314892ba4de1de42a68108924f1aac2da491f8ba22cb2489c4590c5234ac489491d8ba22b5498c8b0084b30dcc17992610b4a09c47dd826d26363dec3e5825892270d64486c341160524266cc838a91f3174412948ef8c261b1a475c6130c1e2c5a46bc4d31f8923461ef876091971a0c366488d8682318a3d7c62911191a5e319869718a11db60c486b91e8d174e5bd85d314c51a3626984db0d1914c602192c884731db411c85310bce475cab18fd0836306c440f45878c4a18ba298c239147e1164298884b0c6514c63dc89c514a212f6a308a2684731db411c85e7097a14548eb8daf0e663fac46487af1fda16742d0860b1f8a14e429b85310b0e3ee47d488cb09aa134c72f8fdb0daa0b5c18448cba36231c23d7c7331fd6179c4688fc52aca07e40ff820106b23d947a38e5f1196136c0428fdb0f5e1b541678f9691a31ccc7f58daf0a2a4ef4ab285878a72161c76748cb990e1cb466e489f913e232c269965c91973ef42708e50913f3eac7d784db1c9d161e100950a897b1db411c85b911ad08e63b684590b12475c11c8733119616c42b98fd11f8a3fac4648587097a23aa2c3c58723ae1ccc22c8feb1192232c7e882390b6215cc2da876d11a2063444f820501321b5447748d18ae223443a186f09197161c8eb84c509963f4450788f91196227e7e88867050a) (ReplayFast.packedGroup 6 0x1afc25084e884e309c48d5418388aa060c1154459802e154400b84588aa31434627835117d914361a28337182d1416887843310ee449a22cc3591b020d345fb43e19f763f1c3468258879311a417385670b62154438743b98a0a182a108c001042252aa075c40f0f39005e00b82e701d645b46ef94f3021622a44ee88e908c628ca170d16305c216c215fc6ab0b5d02ce0598018854f3524868428b8e6647ac7e64065a0ae0a7c810401780ca0a2c00b844f054e4d1c42942a785160a9c2f3806501d6005c4f8846d062e1744509833f149d0a9e03280eb002e0a2c4f8846d089e1b5451f848312ea080400c428f851e40dc1548e7e851f0afc153428b851e0a2a158c9af146257444ed428f802e0ac446080eb00ca214c8f487470d66383445c82b30e66219414742b180ca11b400b80eb116a27c415880bb14420c5e7c58975053e4a4c9fc8f7a85630194236801701d622d44f8801925261b3c341939b2c19070e0c8853c8153549c1584017802e0194a178065002e02a407594970ed902a60548065002e4caca958213292e113ca7680eb08da1dc43b9870717de549c1c5843d04ce47b416f86cb03850b868b183c88153019400b80bd002e02a40329497098a133c07582f308da1dcc38382e10cd2099c14e873323d640bc79690cd124a4b5475a82cd20c902a600b806501d602f4a17840f015223d20e1c9a90c5217cc4614017802e15540e1428f8d72062442e41c3932e005c03280eb082a103c054d1030f5d005e032844f2906265c0e18065089e005c16980a900d20ee2054c017059a02a40328415038618a414784c5099e0a74075850d116a1a5a147d4051325005e0328415038603ac227828f11ea22d400b8073058e0ee200bc415081e1a2426284cf08fe0a74227854d04b2142c00b93610d7238d479c8eb90c8a3cca147c31711ea133c0548065081e105423f80eb089e18a426283e10a161ca41638999002620c414784590ece167447f81010d723b7c79c8eb91b7a3d0222cc0eb00ca113c2db860710ca116490686b90d0a21768f58f428e530f8428584c512ae0b7c08b826712f216dc3b394070a360e2a18bc06508fe375c03281c3082a103c47a84c50322133c14e80eb116a1a5c28585a52b221ccc8f589dd1bc63f04b1c9266815318a40548065082a070c43882652b1e002447a84c507c2266444d41c383860194235844f062e120a16ec2651c060b7416d431792ca0194235897b00ca113c4b2846b235606ec9668729062e09944c8846b042a380c47a843d05be1b2ca0d88808e53019423591ab0376217421b82eb081e18a47018729015302a42b4472984ca019423582df252623d4365838b0e511fb616182a920b91f8692d8d568de33a940a38ed88d2b357c34a8315111d1b1e7c582a51ef5166e41e952c8aef25b418244b18d0a0e821dcd1b5243a0c121c4c6a509850b86236848a81d703ac145c7ed00c903ee173914728da0a2c4b3828481d703ac1708065126e03ea170c06501d61fa407d429193060a44170407180e245c2122c001011e08463738b9681f70194075846905ce113ca799213259645b4388879d021604e439d873f0e86242c97c93d907ae0b1c6d586e70de2000421e850522e2553c47a934d0b7218cc426878b0ec203ec4748463096103ee5b2872d170903ae1228065089e08449a38d4301f654acac7854d021603ac2aa84c50bce11b44c4913f2a4e0e241dc952d0c0e14148f688a32c1a553c2e8955f0f1a23a42318c40877306d49188d1308790e266a1873681f703ac10885e700ca113c2cd83e10aaa350c2368483227e07d40f8960b045e03ec399857713a50a5e1c48304816702cc8e24211848a0a5c2a6821123d252b2108c2970a9a47a4032844f04224dea12ccf8b1f761f847e54211848a106c032847f07ae0a5c2a3854d01d6155431489890e7609645108211235627a41dc86331f16213415595a08773177c4d34211970e084448e4259852e1534032898901d613142678245141625ec8d58131004e169453a85df04b23e2a14bc0eb0aaa13141228065089e11b424186c710ce4b94a0c83b923d216dc8f7870b10ca385c9b482968d8f0194227824501d615545009329144225c4a0c8747246621940c4873301f6274c363895892e328842aa897107c12886286850b003125c60c8927900324e6cb0589e912e22992507c7471acd282e122873694034ca439b49fb918212ec901459b898a17fc2cd92a293d30cf462c49d3ab2631943c68b84935706dc4c249a78ba229943c68a8a8e6f1cdc5a1878d1759242659b86f7174514e633e946a82bf10dc0af896c895717fc2db40fba7ae12ac98e920c81d703ec2a6854b00ca09144d5862908da47a44c486d50ad2219c39f87431212006437887370a7203ac4d38309113e09bc52045398daa350c8d595730b4a1c4c5f4453791ee2b9a07dc065089e091407d80bb0c5215a428a85370aa61d9c65c937a8a6f15a428a899b099255e42a4808f06123664379853705ea262207dc2451c2e03ae032844f0c521b542b4851501f603ac29c8535118e0094265889f13a60064433807708ce4d1ca7383bb0905274e5e78345174d26ae9408d430175269e5d3878d1675267639986d69333485c8b986b325cd265e0328995889e4dea4c9c0b500de539c2b487672541)) (q (ReplayFast.packedGroup 6 0x46c123804682cb26dc6ba89f4808f05940238a6882cb011c0b28acb11e624961a889b091e7005c5414165808e05944ba88d595562b2c0b7c34f1505059631289750df6046c23b8acb124a23544558a8306962afc53a910911e62a6c3968fde805705bc0b2802a924b2a0c30886311096560c53047af881e50d2313c35916a1011e3d78627171e0d4402380170c4e2d4a3d7c627008e2772313c62702361ebc1a8811b008e005ca7986250c2218c4424910b235e30323d7c6110c4a18c4a7981068c4f189430886311092442c8d78047002e046c31394f30c4a28a422f87ae8c4f189430886311092442c8d7811b14b2249423b8a33069646c431389f0912b56ec0c5487388de47ea3d7c9f70f5e28a21f1c9b301b62722023c981008e21ca1d6c45701e2448c4c986f4808f215440488490fe6011c44a8981023604b4a3f92cb0e76265c19783e328b209ec21083ac932f32dc1a78b489327115c17380f10ce1011e023898116f1264608f8125004926063088625130222543128849221646bc65b8991069e25d46064991808e225435cc6250d7125e61a38bb2915f11bc109845705ce03c47a946b99092442c35c41e5869e2bb20efc44503ca22bc49087b703be49ea0f2d0fd088a22bc0f2892090e718cc2ae81c485df2bac1a78b0c808f011c44a811b08d222ac31482ef081e04b49658711065e1d0c2ae92ab27c217cc43942ef8236011c44a846902ae1bec455841b0e6604b4965832f05de0e2c2ae82c7059e0b3434893dd02a12256a79811a82af114410982e701e20a5c39c86610f8257b40ab8265031514f6a0c84e505ce1f0214bc0f1052d0c7e6ba8d3d1809041e424910b235e32da023c11b008e2b6ca3f8b53112a34f2023c11b0c22011c4ba81070c4a11a457c8b33236227ac424834b2216189c573410791322c4a023c11b12ea011c31286110bbe57441288c0c808f189430889710bbe18bc42587b91a7a30148f4853d141e11341b2840300ee0c7c083804692eb51fc08d49718c4a34e24b3c403220d25965c784e5125f0cfc5a148778dd62cca3e0c45101e21984a1595ec837b0654519411b823606f462f423b8bea55a43e08f92837b046c0de801704760cdc1a28c22847721dc19c8a48837b046c62f954f04762a7c08d8b8102362adc2ef86252ba2565c08d8cab0476046c0c886290aba1d1c8f481bd19562c9c1598d391915046e497896502360d44636411b925e046c50d4965925e046c00b8bf8925f046c4978337125e005c4acc345186924be492833914b1249600b8a06908f487c115468d81ae562a2e9c5df12490f8630882e08237157408d42e19522574462241c58bb6174a08dc937125e24dc11d862902362a7c17086d507c21d9c0de802908a2084c23685490d1a21c42f985af1f8e17fc6a7930904621d4c90f9331070a3e720dec4510a921a340e281bd0be60c442d785ff04610f8623691e910a61b5422884830836567c2f98fad1f963f1c1f0871728790b86170876705c208ec272846d0c5215343468dd70be6211c7c583131de10b8611d84e508da18a43ba85f312b20b848b18bef13c9256611d84e50c5217cc1f08847908e2a4229bc53714e9250e03e825c820f08640838004927329a4484cb6511ef23dc56d48d58dd62a0a361c6eb16a5124e3758c0c87c33e2c18a8fca83272a4458288f7187d046e314823b0be62a7c24986d5027e18440c983e10ece1c2c2a685490d1a38340c895971de225d47c5958102350f868f488531e1205342a5801907c1064e36a86290be618cc424910b027e184454889390326235448489430d863f1a46ac46d0e8e47a450784030f5217763858e0c892708ec319884b0c22177431485f3105a4ab446a87670a921a342d781910ad6565c5b28b85092629a246ac46d23d21dd47e58319062a3bc45f78f8a8bbb08ec09f8a9112724ab40c9cb5d160a23542ee8193187124be31493c291ab235447b892e92732d5c6298aff1272064a4abc62504a1250e5ad95d1188524de2ef85db293524962e88a8a923b32ac47fd5d11701198e0eb866289ff25b427f447188a611c230bc4630c2d06ce00681b28937126c92048af8c263bda2a8c623115d0e4eaa1855084b7112412d438787260e1a3c3c4110f0d23a62dd93488a67119c29948c3802e1b7245ac2e71a1119de33b8ebe848b04fc1224297a5f20b9c23494ab089e0a5a457c60f25f5226e22f88ae8da7171caea417587d61b4a01bc03702e90c962298324911f1114247488188ba2d7243bc01713f9217622f848e8f5f110c247c5df091d1166309844504a508ee11d84590c4a1ebc62c86311092442c5488d290c520ec462247afaa9e08ec22c86250c622124885885d1a5218a43bc91b10f5d21763b6823a8f5f0d0c65b476d86862b2a394cbeb069e310a22cc45916ba08ec22c870f86862e3a383c343066a2d4211dc629076208ecab386250c6221248858aab0d7346bc652423b88b22de20c9c6250c2218c442587b91092442c45b933d01b2107c474823b032600aa359c33914f51a5e5bb833916951a362ae854929cd116631483b10d661f1c00b869708b2250c34646b38f8e005c6c086968c8b1174322469798a21f1c00b845913f11a364f989a108861912344c33515011a166038b108c8b177c1fe95c88b6f2c0c1a78ae889d3) (q (ReplayFast.packedGroup 6 0x114430880470c521bec0b286230b8e18bc0bd92010e2204b4965832b0776106c16785ed0e26041c5c7417b8b8e1844314817b039a1bac361866317f107360f48fc882f718445c7866318d905962288611008e18a437d816524021c4409692cb06560eec20d82cf157217b4389852a82cb011c2ef8c670c222e2c68195d119660cfc2728be28167025430880470166294c31185c70c5e212c3dc81651a7a2712059c7c70165055e143832e81670254308804702ae171c311862f10961ee4424910b1272198cae88d7d02160c7c582832f01662c4c57c8b0f050e0d2c29b41578c222e2c31289eb10961ee418f8b2e81671ee41f040958c22011c04a8157016607340bd86dd1452188c2e3862f109220dc0cc873d0b8228da0bdc453008e03c40bd824da4c249bc89d824d045505ee0238aa302f61844311862f0d722de2121c62f0332212441b88e0839b02540ab80b30c22011c0e686dd137e188c2e3933b1092212c3dc882d140107360e68479042a011c13082e7025226641214261839a380c02385df0c2218a43bc8d07021250046ec86af03c21bd4095871d0e4a090c0c88ccd0c4618bc42687b304c2098cb2c944507ae4492130c453083a2f1c1ce8891051d0736023947f0c22282c0bdc611113102ce22980470c5211b405982130066294c2e3817b24de4b1493092cd0bda374c00881cd1d6e08ac70182fd1f163dec884829f13e105ee3088a530b8e188c317884922160ac40bd89cb01d703ac883417b8b8e188c317884d0f161ecc42487f308a6198c4e78461116605d439e83eb2a8e236c0b0872b0d820d841d08263138d00ce236845306e60bcc0238629052e268407888ab039644241158ab90bda0e341c88ec51ef63f347af8947038200cc33c864b1bb23f1c130829500520adc3e58f8b2226037a059c04702f60a2c6fb804702f60a2c701846d08a602cc207826305ba483449486f511960edea008dc6816727c423683b7259a02ca1dbc45325264c948fa86ce8517108c529417b953e51fc0bd85c7076e2db40cc80470c52072c7af81e98aba17c20bdca9f008e265c5c54157812a1844023815702f607a431185c70c5e21343d9828b1452287c0cc83dd146d0a2e145947f144107a60bd8a5303d20a2e078845724c244ec42341e9993e18443148b75093257420bdc9e91999055e04a817b03d20a2c0ab8df7084727742e386112ba228ca145c1e9141e50c430886230b8e18bc42587b91092442c49c94c72ba235f420f810b12a603341118b1283d3011c4b2417b812a011c211817b03d2171c31485ed051507a630885c70c4618bc42687b3089e11b445589a101e20f5c1158161134e07a40cc8b6c8847011c04a817b141e011c0bd83b7153e24e21f0cc9b27da2cca1dbc6110b8e198c1f0417b94a6265c54f8b8a812b18a41db8095225236bc4b38778812b0edc023842313fa025451e861102f6282a04aca53189602545e0833f199527f6211804713fa3332500c20f146d27f630885c70c4618bc4258849163a20b43dc820f198d22b613184531b720ba42398365042a454c137826d04ee0b046e388ad048522be3318b78892311cc2298365042610f417491530806492c2489083056601dc8c7453d8c22198c50d4423a8320ede308804708460edc29e89f30c46171c31788491096442c41688af1402287a457c8af021604a46be8b7893e7011c666453d8a7a0a44529810b0c46171c3178849221635f46fb89dc876f108c02383b712ca27a630885c70c4618bc42587b913f90ede211844f28fe084439c92f9076e4b2a4b2d47f14a5108e0238965084627a44f98a2c93f30fdc50f49f388e60f5c45549e993f20fdc63e442392ca27a44f986110c46171c317884b0f720fdc424882d084528fe160926093e70f5c239914293d3011c4f44965808e27cc4b28a2d199928065008a36945b171c31488c90bda1bf2510c61114172de43318c5092cb011c4fc8965143613944f8833f14b1259630885c70c4618bc42687b301e257b40b089a703d20644930896516b927e62728c6717c60cfc68149f3808e27cc4fc8a0b141f184431185c70c5e212c3dc8a2727da27124fec9fd1905282e4f985c70c22188c317884910962a7c41687b91416108e5838c7b041f083c2b6933d116e05ac2114a0b8c22188c2e3862f109620b43dc93ed162e280639687f693fb4fb458e49f994a62a7c66649f393d227cc49cc5c7127127ce30894c7083e198c30886230b8e18bc42587b9160a35d499e8c3893d3575c42587b90c222cbc6ba8c9493b70bb4439464786ca10141318399274a35ca0bdc0f108ae4b14115852902f625b46dc409581e2101413191330c8e0ba41648095051a51e24e9c45d091d26a619a8af48a5714ac65895d1171114860b089a687cf06641f344238b02108c290497592ea2be24d3c5c729e122665ba8899193d268623580f12bda22ac9668945a31646aa471c263128a238c1cf4999a7a207324cbc611113232ca4c9c72b02e9260609493d30481198e23294c683bf110c2208bfc82371114309862508be077c31782530cc62b4a023c04702362ada1f3c08107ce07aa08dc11b048e011c5c08625008e575c424910b235e046ca798caa903b30941a58bd484eb09d431943dd87ba20724bac0d710ee3b22479c3eb088e0d8c0b694c0808f) (ReplayFast.packedGroup 6 0x107467784212b26025442a880910921fcc0c98cbe8843000c0648caa883b2a7cac98047000603241de85c712390ef665485df2ba20ef21dbc3dd0bee574211dc479042a1144af6843d05e24cc41db41838332065c5b340c98842107411d83ef0192060c00186291a56317c1a08a4a884303240018cbe83074984294926f03720c440c1811c819308ec20e821324de11441f78365080614cc0648a3f2812060a1f7c0470c5217b400185df0e663f34675872d191508ee0018b810476000c0238cef2a9e531c22f8cbe8477107411d829188e6100c455423b883a000c023823b19de0fbc0238003083a33bc211823b99de0a446799569032e17dc2e386230842564411d8c590c664b2c424873b0f1d108630684e51a9e2072148c0951092442c5c086631afa042c148426188120982148c4e519e6317c148881c87df55a4ab383ef191510760018b27000610742108cf3197e0d545ea840506860d3c62f832518491086ac98047000633bc04a884b0f721082211c0951092442c5c095c5197d1076ac98003008e33bc04a884b08461074593882d0f7211c454f839088e30ac415b872b02c244b46754423ab26011c0018cef083a100c22680031702198c9008c5e883b564c023800319de025442587b9083a10866ba8c8a883b000c59343e19326238a1eec4630e7a12321deca9f16fd0e4661294cd14950c7e0b493a8862f05ac45942e1985e0cd4633428f86860d0452c40958c464ec2001c00308f60b843e38629012a1de48b282dc812b000c23d82e108f218a40f98611008e02543e386dd0b8e188c3178855101221243f98df70ef20ff40c9828f188a17b483d83bd103d0a3e147834325e90b8600182e10c22171c311862f1092442cae2847b0c521de48b2870f16b90b86001847b008e18a43bc916518ce0d0c68142dd8726315a147c45d06760d0c1a0865f13de11c4512424d96b60d3c5a2420f88ae03c4126413786862bda04ac137000655ec3088047012a083c597862313a6091c582420f88f618a410786232676212c3dc8d3d051e34ac5fc428faaf618444e9420f88f618a40f58d2b18cd07ae19a8c2e812b55ec308809503d6188c2e3862f1092442cae28ada83d72b5c312885c812b07ac23d86290236025499d884b0f7234f46958b4483d755ec308845d03d626a4311848e83d7046c383419388b6194caf241378006011c0c98136839b2e3c6fb8c6c8327184431185c70c5e212c41687b9109211ec314877922ca064c582820f18c9064e308845d0686223c59941378dba2cbca3f84450c8a319a04acb8b02362cba001c193012a000c09f8611008e18a40e686230b8e18b4424883724de091c37d813724c223d42f68191099e3f242a6854b1b8e3f2c7dd873b05361b6c34e85971f1615bc125908b1032206c324886f0dd21c020e6c13f0399064e0c9893b0129064e04a8df7000604fc46185c7012a011c314819324de04dc09892610bda23d42a6854b099e371c7dd829b1f16422c40c915d03d644ec6ec8011096a3cec7d68d5122be3f320f5c4cf089e0e94272828f24cd064e3088003027e230c2e386230c5a212c3dc88490fe602540f58193160a28ac97e841f0842058446d82b7188907ae3088003027e230c2e386230c5a21343d9809505c20b7418b8e03068a32dc0cc83e707d607ac5f4807f081e51e218bc13f11860ac415b872b02c21b4c59642e18c22000c09f88c30b8e188c316884b0f7221243f9809514564bf420f842102c20b7415b834511b632da15bc44f056d0b76308813f1186171c311862d10961ee41a283e0856f22b420193388563113c4568403261905ee1a88b1a812b000c04a813f02f6073602386dc812b04fc02386dd012a07345c7829786a22d4a0e6c6110b8e188c316884b0f72212441b910b027e36eca6381971afa107c0858a2b039a1c44965873b0b3212dc2a992a30a3a0a5c2288de6852f1bec09f810512e90736636835117f102ce0409384812b025409f88c30b8e113c23680470c5202cc88485ed051e073439b428f88da04fc0408e53254e01b418b40b3812a084c227804701660b9c39c871125960f0448540b38c2204fc46185c70c4618b442687b31092442c0598b5d068a2e3a059c13f1186171c6dd8197187e0b841f984e51759025609f88c308da025488480b3039b259c3ce40b38c22171c311862d10961ee4424910b016636eca638b05083e28aa059cb4316ba0cfc5c74095827e184446185c70c4618b4424910b121236ec6be86930325000e00181cd0006011c0bd8ccc8007025400180b30b8e011c31486fb0bda3f2454f94f483d30c841db40b3808e2a7c52940038006025405985c7008e18a437d81e9171e1b0c2f68fc883d3171c0238629032e07a2145c34b13e109862368595286907a62f68f5f2832072a059c003012a02ca0abc629104d02ce2368611008e18a437d910917162ae42f695d11f9213dc059840307fe3e72059c611092614aa001c0950166000c0ab81cd8f8e28f20abc157012a02cc001817b8c5234ac5104165896e16620abc0950166000c4f94107825a055a001c0470c52000c37d8ab90bda3f243e394f48007011c0838a530c22188c2e3862f109a1e2c3d98849106e442c4ee81970cc635f452c853d140e289c965873b06960fdcaa3859903d61af435f8002820f)))) (q (q (ReplayFast.packedGroup 6 0x31945d68d0b0e76182c6b387a902ba0a340e44185842614cc8f4933122ad060e4a59656806704240198504823703245484033823600cc548411b8c521de40c18c5115222d740c2811b16090616229966302c2174c5ae862507fa06148f18c67032a46c462241838c521de42e98c51049a060c632845f0c1e5744a63872923620b820c1c183151d06b630994df0f72212ca754109835a04241588c3f24be3142158c1ad02120ac454f8c508597220c3b142b7889e53b2158c109187e0adc0848a910192113431482cb0cda129c1608b050c264cec425884d105a1ecc63285dd262622cc39582b118890b2e00b930b0583286c5fc872316090ade08481ad18a104263e38108839b17140e6429b9bb2371a13ed38905b504260848a27021208a61a28c9a835f2c3ca6e8c04821311e468a810882eb49bc23c8dcd064243fc6e3410982ea11e489f8229035a05d451e96610dba1714314845308f208543bc81f302121c2c36f843704fa06bc20382cb2a9109f623c821508a607cc084870b0dbe10dc6ec915f24de0b2caa483a12312526427d86f0845305d423c913f05b905d63e38174839b1b040f441758a0a05d40e641e98e7a0fa413e87fb0ec505d60ba81e9002e230c11482b70562058439582bc845305d423c910924c2005c9118e0324de29d42a687cd003107a6937813108f244249669261002e11343148ded258a0b2436e92a72a9e17b455c83671d6e0b04af6862307ae18ac70182fd109a0be4acd878b0e5629ac4c78a6e82eb05d4226831703d105d623c9109259a49842268317019214540ba8403056e0ac4210852902c235a4114829b20662b9a0bac0c91186171c23c910924c2005c31492230bda394c040817515cd0c5e23c8ded019107a693288c3012a212c41681e9056e0ac40b0872b299229420f4c8c324ca025442488370b8e188c5198a510ada07a215ec6231572561c317884b105a44b455f42298e56184c461822929920d1467f4229918620b47fd4175a67621343c587b3109220dc3f9862304520cfc0ba8cad177a103c15e4175889a11840cc873d02ea22cc46d94870e5605841b08bdd081e0e72114ccb7062e33fa0f4c1990e7a165a0e6c5050a7e07344d78339133d073610a926f24c204c40f481cd0322281c4e28a330bbe112c1f595e714a107a62268365080614cc11493a1064237342fe864c839b49bc0988479259a11340e682c906ce100c0f4453f866e2562282c2dd002e055e314815686fb4b743b1436788d622aa15ec44d04c60df421b8ce106ce14fc18241cda616011a0d9d65329bd06b63e381cc825704ac68a94850852069c0d683110366141415e45dd952205ac63245cd8b9a171c35a45cd951616ec54641e988f24b34930913b1faa49bc22a955703d2382a09bc335026d168e19a8343186907361478a1b051e168c11a8359039917063078c648b4711ec16e45518b8a1b721dac5bb29b5055e3bc815686fb098c22983991ae60584395855085e3183c55f42bb808a00fc0a841e9842a0ed40f4843c84ab0df41bf825502c20b94178820c855f44743fd898e854b114410e41d1801a00240e842a1854a0abc15d82a120b10abe81182af1ff10a9683e9003054a40d22cccf3b1e62077471a456f84561882247d51b21190f760778dca85d70bac1ee848f18d113de0e984f68a7b081c10180ad0bd514de3f888288a57080c05593ea898317cc260452988060d94ad386cf1a321aa46b344cfa35e1254af187c30e9a133a27bc5cd1055133e3f5825a884b3b44a3a842489631724390418587fa0612090c121013e12c20c7d373031e376a25ac0ad1ba10da621b83691991124e203849282530b9c09442b9824e0092090cd15290a10cc0d381ad0572097409044b1a90a04ac0d381ad08eb09740a844258892535220ec2e5084a0b6a112c449044a1cb4a1242eb9786333c19f8c4c84830bac37241298482229c23a8129034e06b44c0825d083911c614386e3116a1034238449981260092249c36526d9123e19d8be488e3049408f9507004910963569512884717ac103442188e6463c3d485dd0ee91076055815083031cc4422417982f2060401243ef881a381a1f3c38b0b450f86131841313150f761aa834317510ba61748120877b0f9430b43918ada16fc333431f84da009217fc2ff0d122aa217fc3430d650bc62dc966e847711a409694ce83273a0c8498e8082df2b240b78acb0eee2584541833922ca2a420b7cacb155605bc5658aab03260d0c548420f928e10dc2584193955651fc1ac89b083070d3c53b415b8426115c39c411d863e35d2064c003006603245258cbf06b233ca064c3ef089a11b43148047006619b42e380c9000604740ad926f24c223d496685ed1ba644ec00884cf1d6e3f54af68d8d05fa442417f83a11ef6488c7e4920f2c1a218c7d6415b8c52011c019866d0b8e0fbc06480032b260254425884d0f721ecc3c58cab14962c9c1f3839117aa103c1f0411d8c52011c019866d0192000c65581830b8e04742e388fe80670fbc0648003008e064c0198cef1956056c23c820f24c249bca1892cd1ba644ec75b81e983d20bc20adc1990b8e108c08ec5f707ba55a2019c19307de032400180470c5200ccaa785df0bda0ef465581991ebe072c6e9913b24de50c4212811d02b608ea0c9c003008e) (ReplayFast.packedGroup 6 0x30ba190c34f068e2b92186c24318190bfe22d8b6c85f3104c22a83650dc603ac98a91cf00490bb610682030b7256620c2c18501b902ce20380b28587171441042999a4e23a457941c3a9264b2a0c2d4a11199034e34680d31699047e95582c3053103d61b2931502f203ae10c89da81cb28cca6c8c0c81bb0dcc03b916501ba475a065c0e506e601dc06480cb1186171c00b862901d644a42f68d9c819711dc714845301ea032ca55873881d70dcc03b862901d634aa065c45305ce03d40658185061619c417c802481d703941b980eb00ed03960e180c911aa03760e180c911ae037407294eb14d221248858db728322a82072c0c9008e2b12065c2ed023e146407280ca85f304941b441c38ab2070a161c6b70b69070e1b9807722ca070c1b980770c520b0c9ec877885870dcc03b87110c5215542f980bb0daa3f2c7298fc705861c5c53942c1926223ea15ed4571095064e741819321263a1474842b1869a2e7a148c7ed25bd09ae225861304410936599835115f108ce22687ae830b0b9c2298c1a81bb0dcc12380778352000c158807701ba04240c2829114d21194201836508ce11342c486291572561c56981912cae0accaa4816127e60af499b872b29da0e6c9d08767022e0e1c13595b904ee1b8428d85590c4243ea0c2d4491092442c5348dbb1361037606e8077000606a4084823314d2119446b858915720612119c0770562000c0d48109291629a42328232848736dc8858849289108ce2c48ab92b0e061656981a31541037603b80030352042453480dd221621244748abe81bb36dc98c89a480ef000c15881a9021203242e3844d0b12037423281970cc617dc246873b0486119c0c282b31ace008c03b81c90036085c6f8840306ca1134306958701fa08ca121c0dd0cc6183c1268cac81bb162431485ed0b8e1134121840301ba2e3c5c28095109620b416086470a522d0c1ff90708583037404a884b0f722e14201836508da0324226858916a6125c56d82130c3e4c8428b82330582139a119c2331c16197499742c184260d943a095491c0a182a121c5c70c4603745c2824316d90ac600181a902120ac4160876d15550b0617c82c10e1e561c33142f9858223ac45742c1a2060322158c0030352042415882ff08ca347c88588490cc623a46608335185906160b084650c46162433181970bee478424683d70e761ea450a918e800700c40c282f9247a0b0428f800315890b06160855911850be60d481851a060ce461742e1a9b634f212cc5d10bb633720c2c031247a0b8417c81848387155449b4185806206140d441bd8ece53120c2c46d002e011c2268515037a084c30f8e1322ae1bfc0c2822f0c160c342419109071a0e142658853266226242aa89e50b3a1b5429a8969126e142444f8258837b011c23295870aaa24dc0de81c315a506f6232955315a606f44d842e1806248f41704317813e1262188c3c5041506ce4ee8b5303662b6a170c0310352042417082f98ab2011a170c01705c22d4c4ee8a690e462b6a170c017008e06145328629171e29a45b683eb067e2d0c20785550be63e72160c0c9156907ae2e885db19a9066e2e88c2c83035234663411b8c26183c56a40e18c1e33fa06ec60f1709017620980ab04c636c4450841c806300c468181a900620d0c66640318352038408d80dd00ba0d0c01880ed8ba233fa018c4650c4a2ccc30984592a962b4c31781110226212c3dc95b121fa00c40a9855901da011a02eccd3106a06a4232813f163a184c5698917022215642ae805d0c4a32ec02381d30302066c3288ca48303331c35f86130c5e213c412884b0f7218a43bc8963197e094406c84a109d230640c0868b053a1b5485541a58ba22caa076c3e503a606943d687310ca2256a06cc0d902e2087a070c10903521c3c5bc40dd81c20b8406e8d3101922b0c1a18aa481c303840f58c130672332a070c5a30c521de4160937d02fe528c27680ed01c20c442f3883d0126080c72f8413178e1b541618fda85c334c4160c0dd008d0ac6383869684d32d2c568885b0365046e08d86dc835300cc61f40b386ca11540bf94a3035214aa019c033247a09a4ad98109006609a45ae862518a231b4633845f01662c141de8d2708b231144258355069e0f5c3dc8bad17f243f4229826302c24ce2059cc6d18a20d6450d8d3101650a3688182dc84d300cc0848b5d04d21744632426998da3144312937d056209a462f8c5913d6212c3dc80b306aa114c6988bad160a104c05582631b6256c406681c084d3117c3129357160a184c22c954b07ae0f941fd834f021631145d68bf906ca02aca3c828d08a609a2158c0170165046e00b82dc806700cc61f40b398a231b41a78bf8806704240198a91016603245ae948b023505763bd93908237177c31285c10c5e212c3dc95d1160a3194622933d083e531c56981c318cd02ce08d8a9116ba057415880170b9a230c0cb82c108ce4424319884d0f66286c0598bac8583065c2e6862903963d7c2aa85f085630b04548415d82ba005c46180fd0b9a188c2e081610c5e2124425910b105a2d746db8c450b820ac43958490856344b4632415d82ba2a42126c1970bbe0eda0aec5df08da2d74312861f042611342e095d10c5e3114424884d06ca20dc3d98517030a18a433681970bbe286c059840308da)) (q (ReplayFast.packedGroup 6 0xe14312845f047a442c400827b08860d3449083f113750e160958269159a0d344d942698056042c00182690c4a117c11e910b10025294587427ba94a2baa134c02b02562b340968335159d05ee0db8986805705ec309827b0256000c0158b4b17f61894318884b0f725184608402b82f609ec01582690c4a53640018a1f06fa28da134c27b025600ac13489d082f709ec0158aef02f626fa190d4f30db909ee190827b02560d34477862684f700ac001838513ea281416e8355065e4b2c4ef827b0e760a1c40289f6870b00ac1c282dd068e0d3c19792cb13de09ec39d8287100a28c21c2c003070d0c86190834d07350c860158385136d0b0e4e6837d13ad08863db81e5a8c229420d2c3f111f1041e88e87fb035900ae083802b0256331c2e888eb00060e340d28cc518220ce462441a58c4a18bc42587b900060694a308c8117f60ce40d441a595de0e7458d4107805604ac2ac81070ba22dcc58b8c1112ae32f2083c559005623ac095800307861894317884b0f72041c58b83d51821041e01588eb025615641e186250c5e21343c5884b0f72000c0d28b0715de2c6c58a92cb0e761cb41a5876115be0f7c0838684834b0f541ec41378c4a3c7a015c3a10c4a0c842ac9593026e06940f2802b185651843dc884b2352157460e402b888a189409f8221183e248c4f588491096556c1a1910b0f7200ac31a42218c4a51843db87b92216200c425834306aa18d443589eb17e22e640c883ef1811079619083a10ab2564c09b81a508be0d3c0f28ce907e234ea0f2c1372b260df40d2c4450c4a000c0d28bfd07d227aa0d2c62500060fac317834f0ba2323a09bc62503ca06945788af713d6212442a910b10120d5431a886b026d0696ac981e505860d3c0d2402b844200ac11143eb888a184c00183e99092212c42a910b0f72202431a8221124206440b083d70cb20fa4601835517250fa61a78978826f064409b43b7866a06a2190c12b000616e42ac9593076e0fac19086250c5e212c3dc83e887d70edc58e43e987aa30441ecd46117f50f5669e826b197a05cc63c43c395a22d2cb2a8b70876f1564ac985b90742189422f862f10aa2024a5285b92b26189400183b707860f160018c04878718bc42587b91a7a322a1dbc003161d0e8609583a1076e0df45c243b782562b6a1d0c00316c90e7619c8afc871b2b44190cb5f06fa2dca177c47307a90b0e22f862508822b4c129819107b20fb409b41e580060bba09bc13705860fbc0f28cb685870c8456e41ad87be1cf42584185a89a1fe2095c1ad2cc2498488c81910d320e3409586dd030a091c311954f18ca32b41b1846105850e360d6926124de5984123817502561b740c88479042a000c1c68451087a0f0c2a68dc6871b11e431481f30e76342c41d884d11d106be441948c825704ac0d6c1af071a06b46a18cc6835b1f1c0d78a510dba2cb40d68c2c871b091c0d787c7071a27fc19a8a12871b0d341a08bf2835f06bc123810906fb51843dc884b0ba217e433341af835e1f1c6a1837d048e56a44df437d8f8e06bc6a182472b520df20d7c7c700060e341ce86dd0c4616ec474884b0f7251840d7439d848e04243e391190dba23a4426878b16260ace39682b287370d6457b438d8f8e294c474884b0f72000c25e89c4870f0d3c5124385869e270a1bec9b7066a26e2161c5c507be1cf431594e9075d0ace1ef898e85330d8c1ef8424826f04dc2db4209825a05420c2c247021102ce5658a83069629d2001c373030a0424019829906e6061400180dd070a171416182b306e6061401984650412000c06e8ad303460df40598ca5066a30321becaf9066a2c72161c2b306e60614001858900660df42a882c286fb3304186c34111510b0e1b9818500660accaa98dee85670dcc0c280030b8a0b0c1b980dd070a061401984650412000c2c4862915a606440d1837d02fe2c4c314837300061624208844d0566595ca41933701260e1c10542c386e603741c2818500060c341614385a2b6561a186c5890aa10b0e1b980dd0822061401984650412000c2c486292aa62b4c4e2819102fe4d5caf6878723760bb42f580b12bbd08261b98185021200cc104829996a60cd45bc923d01b908261b98185000617141048373030a00cc23283850c26000c2c480dd0c52349c569884b03221ee4adf833502c20df419c8cd284130dcc0c28033070a000c2c480dd05320c341b284070b12119430982c315a6068c186819d0322245c089811104110a6610d8373030a000c2c482c30532212c416803308ca184c5698191070a0374314844d08220df40b0830d185a520c896855d0a521caca98437d882214f2104c473079e1cec10d858905860a6442587b903a618a41be90fd06760d0c0b08b9f015608241c3c55d0bd50df610d8299109a1e2c427882510961ee44248919182e304406c8559181d036641b86230ada164c30980d90e621e4c3fe8819067e502c20084e906f90e161b981850006188c2c48109070a55741c394dd13b90e1e1b9818502122d4a1c2c61306e60614001858900660374232838506ca101c1c3838d0aa2349c569884b03221ee4adf833502c228f42268672871b1e546dd43878c2616241619553140d0e1623286130b120da42a88ad3034628ca1b4c61306cf1714aa943619626090c597430d861a) (q (ReplayFast.packedGroup 6 0x6040158171019e04ac314819f034a0584984861f0ad10696236823d10ea0d445a0419f86a22d8a0c0c0cf148a000c067802b02e218a4513846d0ad2114430f822f02c208f443a89f082e317440b8860f04ea09320b8c0cf0256000c4e2844b13ba289c09bc60f02e60af2076c1ab036e0dc206dc3110419033e06780ed0056036c20a80cf0ba20e1206dc0cf01da033c2dc802b02e202b409b84512402522c00186fb01b611b443a82a50b8a067c4fd8bdd030233aa0cfc34b17ad05c601580cf04b217440cf8415069605c20cfc0cf000600ac09b948b03d6096437586fb0ba217140d884510b7248042368875054a1b544fd82a102e106063758e66826f033c09b80db123e1894128855919d505c62ed8bc882cf10b41a3413782562e1406dc5d1019f000c095802b034a033c399846d01b6522c43a954f0df60a940b38625033e1cb409b85e721b2407412b8be90dd62f5209bc02b026e25f465b834b177904de396862f07be212c42687eb0f1604dc3b28be90d7e2f420b3cb8f170a2e040c0872d0dd640a206dc1a500560464095802b034a000c39980cf01b6561c0b384150156161cac38447109621343f581710f16118c12a872d165a0af40b082ec82cf0694095802b0006033c39980db2b0e161c425817102ce067e5ee834b19fd05c63dc8b1328c232b20b3c72d0f721faca30813715cd036e5c78adb170a036c5b6840b036e35fc25a842b16fa520c17040db8e5a05cc22383df06c60e341bf822516861fbc3f580db082a02ac3ff887d1702158c73e852f0eca13845be40cf96ca32442368c9b04d62c3c0678c750233102c6bf842b268d033e231860f0c4a253c09f844b057a18bc569891702e2059c425819f0f72088c06787310f4a0ce408c42bd8c4a0af4317425587be0d8c12a42e195b62e141708b42871b04dc3f895cc868f04b4a1c42e182e608f2157cb2f165a077c58941a58056000c0d282af05c211b443a8733054a0d1c1c0438784ae40a21c0cd0319fe2fa439681df07ea095c65b840b20090d1e01581a508da21d417082af07020d1c1c2c34b17b90e061a58be2868f00ac22893470696077c5de42e1834a00ac095846d10ea2e3c1a58b42855f0694015800308da09ae43a822199360d2c5da41a584421844095800305c209ac31282af165a18ac597884b105a06942ae8b2284d709ac3118b8a84d72b6c308826b17090b865b28b0f055f189430882e084d7536ca19422180560884a45826b055e33b41a58bd3066b11b443a42af8056522c00182af19d600aca4581df08da21d44be8cb706962eda157d48b191509ae0158221291604ac5c0422180061cccac3802b025618a415783350c4a0d1c317837d10961ee4135816119d633e4a238cad08160884632846505da02ac05692b70bd659321a3cb2d165e04ac0158003055e0cd40ef8b13068e2ccca41840b285e523c19c8b04868f1564592834b15c10cd65c2837d15b50abeac38b650c4a2c3c64a862f1916090c42587b904d6058439995870c5231d420582af0443102c2b182210bd61b5436b42af8352119456982ed032202b4211427b947a0d44669402b8056000c473423d8e5a0fd436285370701077e39683df055d0696396951e826f111c12b823c805709ec09b802b000606941e2861108be18940cd80031e6a3c7a0d2c1df17fa307c30781a484f704dc129c12b16a509260db911a826f092409b800304f6094c30884430c4a0fc4240892084a7184422f862508860d1c5da838519221744aa5825302160cd41eb83e50352381c63a4385832206dc44d83e518e909ee09b812b00062d9422183f104f62e14399955f0e5a3e947e6840d0bce2db45be95e5235a224a13dc3f10c522e14399872d1f4a0ec420b4249800604ac0158b810886553c6458ceb034b117c31281a48347188c1244137888600ac001827b0c4a117caa78137069e0e1209bc02b2a9e09ec0d185c5026d068e22f80030b8a0edcaa58ad302160d1c0c881a3176a0fbc63a438599ee069464941378886117c09b427b800604ac0158b810c521ccc5b28b850e5a1bec5c787790dd643ca124c5c51e3d06c62e885db19b106065b28257168500ae1248c19025609240158555036218940c041b196e6224c5b7402b84f600ac426878b1092442c124812b00060d4464083f9198a06c496594f30e5a1cec4688ca2805709ec2ac8249005604ac00183850dba21248858db7109a1e2c30f82132ae20d4464083f91946331496587a10e5a1cec371876107ea2f121c2c27b025609241a88b7684f7156451e8249849209ec161c359186909ee1248559025627244ff862508be09ecaa8910c84f7000c43489f484930d3413d85590492558c31288a90c5d092622f800310aa202425240f380720924079877c84f71564095956c847b0f6ca8a402b847a00ac0018c8304d30df4663423d80562c72110c0ab081a0a1c2b184f30e1a0e12015c2c304f609a4312802b0216117c11e910b11de000c1108a26858704ac1618b5104f60b0c095835913910b0e13d82690256000c1a682c284f700ac13d86250216117c11e910b100204b41c394a5221621243128003291a2ffa1c3c45f066a52940d4427b84d204ac001827b070e2d1c1be8b4e870f04ac1db837d066a2d621c2c74509d509ee096802a84d300ac085800304d2) (ReplayFast.packedGroup 6 0x230c5b4824c81fb00d4064809d094e04247fa81851659036604e8109006a032425382e11389027604e81a9006a074c03b8a270b062d9204ec09d006a005c36e85c7019203643198849109a442c3d981b11fea4c6458283f70a4203f206cc0170dba3fd44ee8a1b138a119407e83f702c254e204ec09d01b200d4064861f0426575c425882d022221e42b586ef18c9044601a95d7109620b4424910b0192187c109931910f215ac3778b8481b300d4064809d0c3e084c4ee862510f215ac06c813b14a10366425882d0dde294204ec03501b2177caeb8b690366212404e8b0481b327744b889c4806b00d454f80d9006a042415c80170dba188c088910303362ae4315884d0f162b2c55f82b30e5a2a843cd84e514e9044606c80350252042206cc03505720ab415c80350212008488c8d430dba1f1406c8bad18da31142e294490d820fd439e82ca81b300d415c80210f8a0364089811082bb2b9c3328bd48227042419e8ae706fa2f72088d2610322350c01086dd223228cc0e689f081b3296419e8be8806b00d454880d904d600d41528a6881b300d403b8274806b0ae42368021002e1b743118035220621d4aa780d9035231942dd862b175a31b4426872d10710366881954f08da21d406c81110f1a24ba088cb8f0fa233ca06cc021002e1b744ee8243033d00d601082b9002e1b7401a81a9160a184c1168c64806b0ae401a8021002e1b741a282bc806b0ae401080170dba0af44e289dd24ca008415c82e9144e104423288b1002e1b7422782f308da11eca7582430b8a2124425884f109a28cc48b8ad30f7220b4412878b06ca042c0888113032206741e783cb0e7609040b0821f14a215b42c080d9006a0572120c365073244ac13182771182127412042e980420b861be8a50857b00845998b8f06d2296215cc02b05722b2c5418351153e26c215cc02b05420af415c8a90857b00ac53442b984d600ac152c9b105e21e32150c02b000609d60948a9a84d7522c0674259826e0cc212bc849221636dc65b42538d5a0f42128c21508ae4b343d387e5015108f61a2835106ae2e420e4c06b039108b631183b528c107a62ac80ce83632e140c2c6230276183c39692e30fed03761218a6881430284067c0210192011c562802101ba032454d80cf01920084094ca6106fa2afa067c0210192066c09480cf0c4a2b2c2e2862b030a2134550878b09ca29d43cd872d157d04a601080c91556008402380c9158a008406e80c915360084064819b019e117c22081a2819f00843e380c914d100862ae8020806711740d14021805651fc01040318c4a117c116402183620084019846d227e3224015846d22ce06c41be803118a500ce0198cbb03520d0c673403386fa337a018cce7067e2f42010c02b28fe00ac010846d22ce44fc01881a919360cfc5da403183620084015846d22ce1b5401886130bb61894317884b0f72113c24195cb08f604fc1be87e3019a31942328917021605446e78201047a3e2c35f835e806300ac2369167227e00c409481a916c60cfc59c40318bb600ac227846d0906459cae580310066033c49792612cc2380c0fc81f52b4a2f8a067cb8f2cc2340a019c02b08da459cae581b10c2600cc067833f177900ce2ed87b5171e2fa493086c5032207a2018c1b10c2600c45ae966118cd00c663680cf188900860d8802b0c5209441b980310066008442587b90ef2094c121825719a6329435f82a306ca101c9468fda84af06c4309802b2b6243f419d8343019a05841f08be884a700ac1b9812904a606c2128c5db03621f1c1288257190609a40d842578c26189431788551012111449083f1035209561a18c9a84a3176c3198b7904a206a41a18b6284a7184c5bc90fd2b620cec0b080cd07c22d0a128c85510122204a52423d8156373c36a83131f1908b61f895548447101c19241b1805606c4227822d166606c4015844f044608b64b980f104561e14112c15102ee038c15c4223844600ac0d8846d22ce472a111cb05005606c4ae587e8844315cc2cd41b1836200ac0f5c0f108ae08ac0bb87a712e6038c012812702a106c658e8b3303620d0c58241858c4a17140c2911c836351fc01540f5880e03d20d7c46f25ed06b632783e6834b24dc66d419b91ae05ba0c0c1a91875032e0e980ca80ef0dcc03b403386e600ca071c0e305d103260e980c882e311dc2ca4167912e062a09bc437078104a6094810881d342147f040cf8bb6188ca4081ac8057033c61680cf186a04dc0b380e90c4a033c2e8802b08da21d43968ba1035e1e6a0b3c0cf078904de07480cf078a059c224819b026d059e0678af88257059c90040e984a6033e0748cff06a2033c52880e980061ccc0c080e90256179c34381a4825704ac07480030e6600ac0b884510c1e033c36e85bb2aa606c40f58c6d296608741c041eb86a203a20d8c451035252cc11040e980061ccc0b88181019e00ac513956314b247ac0d885e701d21beca7a90d881d3114430f822d22ae08bc074816102ee009441e84ef28b627c20d8c0cf0006289c095802b02e21b740ef819f92fa28ca095c0cf025627741a88b8e830306040cf835119cd067e0c08171019e067c312860f0b9e18ac425882d00561144109862903621cb42b485150c3e182c117856b02c236220d8c003034b0d4464d419f8006))))) (q (q (q (ReplayFast.packedGroup 6 0x52ec8fb8017297600d404e80e105f2124a01ac003002e52ec22a809d05ce04bc01a91f701c30dcc07080fc8187334c60c86eb197d005e00b942d0185005e07280fb0186162404e8017069a0b0a072c0c319a603ec04e80e506a2306207dc0fb147a29641a78a0681f7030c04e80e58b12005e1098457049e1e9c39c8015002d030e00180c3193103760018c988187037404e80c308a252cc2c482130f46000c228821d17ce30cc37d8dff2a361ccc1c340dd813a030c2c4812f008d030e695809d813a030c06e94bb187d037606e80c3013a52ec11440dd818652ec04e8a268187000c04e80c30302042450b40c3813a037423c80c3227e0ab407d40c381ba11e493792610b12084c072845526ae528c061921b02ea07cc36f9561237a5222072c00301ba027451182ad066e300206ec003013a039406e846d149a33ec43a835717b1037600180dc8213000c8fb40dd81ba47dc07ec003149903d60018cc281bb000c06e8c7e81d7000c64640e5813a0384072809d01ea25f407540fb800630045118351192d03d610980dd08aa05fc1b29321080e382c32e932f294503ae0018c15066e28e2072c09d01c2000c23980e501ba25f463f40e588ae05fc1b284071aed037600180dc81c3038400191f713b2196c51740e1800631cc32d8b6081bb0d0451140cf800613e2065c00319a1027604e80dd06ea033c06580c918a103760018c6b019f032c04e80cf06824984937866b06ea143206bc0030afd033e04e80032232498465a819108c20d8c1ef873d075e33f43f9887b0565032e50d828f013a02841ba8a3c8143000c52b409d8142027450d80c986b231b2050c28f013b028404e897d0191028614680a08193000ca168b8d18d633f465a810f031d02ce0018332814302840598373013a000c37d942d1bfe33c45c68c6b18661ccca8d810f01ae3b6c7078f2681670b74050c0030142331ca168cfc81430284059942d000632d40ef8b8c8167102c272942d00060dcc6828be70e66546c2df83f50d8241dc6bc907e8143000c22b837319a232fca08855b19764f744648733094216f43df409d800650b452b4077a23228ca01ac21310e500ce10c813c80631c4423b91d28043114c20380eb01ea0d9499c9315063d005e14280208007005c00188cc80434b2c3888258802f005c0d480310066008403b82548067005c0d4828f0063005c0d48109000618a4018802100ee2d7c54a85df0066198cae88c7d076231ba019c0170006183c63d4031802e06a408480030062032c5af8583143d00c600b81a90212000c04e88c3198228f41b38b78805700ac527834d185500ae1ac834f13fd007622f82fe802f00ac00e80168057005c0e9800302ad00762ef80c903a60dcc00186290762155426040178056005c00e8a9128fe00ac00b8003155626c41ac8aca803b00ac00b80031556007406791030251007622088c305e200ca00bc0311bee00c415695870042005c36e801d088200cc582837d18c900c600e84410042005c36e8035014202cc88180312ad102ce220811b006351ec01840a1802e1b7422081a308be27741ac8b8e806b00d4307830d18c900d622081a30066117c5ae401d8006007462884770042005c01a821302b6115c9658711026e452a00ec0031982008400b86dd0b8a28f41b9955316f211e401a911904a200746524035800609a458e402b854200ac05080fc805700ac5348003155619bc31288071066523455f400383d2000c01a8df7000600d400b8047889e4b2c38880d91216084409b87388007011c059800319360d4460240b38006289a04ad1390051011e02382470069011e0238095006a03640644095812a1b74023803501662d4caeb884b0fd653cc5b688f3170902ce01a85df07ee575c424884d22161e2c37b80b325961ceca2a8cac816753cc01a4095812a037402385c70c6621343d980b3052e011c1fb80c90c3e59944d340dd812a02cc228804713ba189401a8a072bae212488586f71466098414540958166011c01a8a59012a1b745c78625259653cc39d8495196d025606e80e1012903765c781970b8e188c22880351092213412b910b0f6609841f98be88167011c06481d3006a02cc36e92cb29e61cec2aa80dd038a23da06ec625092a039458940b3808e032401a86231fea171c3198849221620dc56d81971afa042c96587110a2a1cec0b28552808f011c4618623022203ec059819b0c62212488589b11596188c228803514d20374550826106ae29d2059c80f0069011e01a80fb08a20444015819b008e1b74311863114d221248858db715420984059411181f6440c07ec02b1596249454140fb81f6564c07e80470dba188c318884b0f7226c45308665156d03f6ac980350056113c00b88c30c4653ac424884b109a442c3dc878b01fa044409d8adb02260d8209dc7b90c4600d4015844f0cca2e041218cab02270d5c205940f02e20572088c02b089e00d4461862313ba36dc519840b281e05c401588c3006a27c436085c507ea070a07ed593118653ac4258a5916661ee43328cf281f700d406c80fb14d203ec31289b114c2536454140fb806a00ac06cc2e7089e11b490992cb0e2204e44858d9901f6360c187831d0de61f7204ec003005629e419b89a2806b00d404e85590191027601a80c9013a129c06c810901fa) (ReplayFast.packedGroup 6 0x45a40d9841504ce1de424541b3861e0c7485490c31d4e13540d943318ae652d40af842b060d059607180ad012602ac18b92b926fa05920e2c55912e6188407183170ae6027c41e816503fa16c42a188c682cb053c2b9809f012652d40af842b02ca0c2a0d9c1b3038a0cfc10f432588564a42161c4dd101620fc161400380062ca2175c00305d505be001816e863f000c4f6431d8006581a188c00314cd04d60018134861f000ca8d430d800637fa17fc00329510bf60018a7e85f3000c51742f18006285a176c00317e90ba60018a5485c3000c68242cb800628e2161c0030bc50af60018cf48573000c65042b3800632d2157c00315750ab60018cfc854f000c55342a580063002150c00315310a660018c7e852f000c560428f80062b1a146c00314bd0a2e0018ac884f7000c55742758006280a135c003181509a60018c1484c3000c6184259800630a212bc00314e109560018bde84a3000c5d8424f80062e72126c003167d09260018bba8487000c5e1424180062f9a117c003163108b60018b0a8453000c5ec422780062b8a110c00317c9087e0018bcc843b000c4d641f38006316a0f4c0031899077e0018b8c839b000c67241c58006338a0d9c00318a904a63cc84ae812b025409441af80120054b3441339cbe07547a340c3826606bc66981cd00063344669855719763334965871122ca18ec2e486bf1f8e1b54b0c91491f923764a8880c28267000c66881330ab632ea099c1b1147a071458e8133155607a465f85d7198d04ce0ef81e90366000c0d88a3d19a217948b28639026504e69b4894c82674b2c4d5847705ce09146ef916b0062151c0998139118e182c01285ab014a1e644aa41e98006155c66841df99a6073662881b1068a28f20e2ccd3036606c451e81c5068a31420e2d47b22ca000c23b82e719a206c40e18aab08ae187431d9101045e03dc4a485e1050a3bc20e1c61d224200aa0d9cc1904f606c6001855f19a106be001855b19a106a64f08a1906aa28320d1c33f067628ea0cfc4770ee1066e3418c3c832313cc36a4181882a005404c81b52a4105760ae80ca82f71a9c0d741658156053ca38415d82ca05741a78d0282eb000c598416582ba0d3c0b28c9a82bb05d40ae87c707e22cbc5c5887f0f06200a0bac7c702ea05740c0817a831f3cdc4628028830306040c78b53170a0a645b6847106aa2d0a0c7c3bd072232b4616847106aa2f720c2c0ad0da906061c8834318c905ee0ba815d15f22b6c157834306aa2c142388ae682eb340c0ae816596660e4467f415d99362c3c0ae87c716c905766028c95077a31d40ae8343187d05762388355176903160018c328057055c2ab8157002e1b742f28165018a006c38d89ab00561b540ae80a501321c0c01282dd027711dc388828529c900ae09d8175005623220bac73302ea05ec52141758df632ec66986bf21ce43442ea817482f73ed47eb84dd1f9904ee37d873323d60612062c1570aae063c00b86dd02ae17940c081650c3a05ec399801b0426379438d84290a9a151c2a587750c1616ac062813b12aa234a0c7c1570e66006c8f585570df60616a7a8fde805700ac1ac872d193506060ab855702ae005c36e85e50c3a18f400d818102ca1b540c282cf065e0b720c2c0170dba1b541248213041608340da918702fa20f428e85530ed646fc3888683227a0b6a0c0c15702ca005c36e871b0e66179430e801b042626ac36b8417053a06040c280c5230e064c4698e5b1f823f5c7e683b31f69031600b86dd0bca006c102817d01890616a0894d105b9031610982270189060623b82dc82e305c41538d4920fe1d54875417598221bac65e41718e5621446a490d30eb64202094cfcd02523f5a0b2c55b02ad057616c841682af000c3bc95328277396c0a38eca826f000ca99412f80063df45e641298ea200a2088c00318fe1cb466140fd80061ccc24740c5ab76040c06285b281c3000c51183f11471006e0708785002e1b7422b801b05ce11a4a59897d12ba25ac073883d0792038400d84572966005c36e85e50bce044a00dc0e1285a006a054cbdd0e5a2ed200dc003025204bc07e81130e66546c00b86dd0e8e038423692870f0a115c10981110152006c11041118006044404d891517cd04be00b86dd0bce04a4089c0030e66546c0894129866a038208dc1b503fa01bc255822e81fb000c07080170dba11b4399951b10ea25f408985e710b203f491941138006581c36a8fd68223131c04d88a281fb115c2ff857311fa2572072c17d02ee13fa070c0e505ce038400b86dd0bca093c22b80170dba06d400a821308ee03f42d940e581c2005c36e85e5049e0ab407280fd0c3a179431e84570e6608bc0b09101049e06d4881855b289e159c265868f0e761da43a187670c0a25744b794c5268a0bf403493ff0d220f5c35d811102260d0461f411382262554a2841138ebe21f444287eb101224b41a0866f16a9044622b861d045e058446491030ebe21f44168cbf1976519466340fd836a261207dc28f1435039607080170dba18742f2863d08ae1ccc1178161049e06d488191010ab6513c2b389ab0d1e1cec3b487430ece18144ae896f298a4d1417e93ff0d220f5c35d8a3d144e47ac3af887d0fd624b451940e19a56028404ec0cb068200d60018c6a802f02741238003002e)) (q (ReplayFast.packedGroup 6 0x113c00d801702fe528c89084110dba039c300937d107a00943c38203023601a40de421d826a085e00780a0841f074c7768ef11dde3bcc0fd81571dbd04ae0958c9a8413179410241f180be444c0c041eba29e096a0f4c3f71935079e09a81d988f61de20a5c1090295075616c86d4838b10548ce41bb85ca51f416d41ab8e5a2cb2032c42700c904ae3968cfe80cb04ac05e812b259650ec3a381c528320eec6a0824103764adc16086d50a2206ac27b806482574b2c3b3812b0776409a095d2cb0ece04aa0e2c4092906523c05e41bf8e6602520ddc291282609e20dcc1890e66000c7a141b389ee17b47b741ab85fa0d2c147418b97d257645ea41818d3e4b820bbc34506b231220b3d28f26c505962f981a520ed058e302851b0716153a075c16b01d5057e1a2803482bb1f1c05041578af20b0a0a5c299045e0ae43fa80f48283114c184820f060904de13b83cc82633f2c7d181e71cb104be9de956e825b079c7af41278b32049c0ea81e31ebd049e72981d91c8104966a29594811725b404541238ae6062a090c44d287d017602e8355069609a2089c11304d20d0c176411781960d0c01a411386720d3c0f440ef867e0ce4127408f9cae3b240a08ef480eb192c9f24033842a00ca039c6c31701012657b887716490016234821700ea01cc089828500021b9c21d8217042a00246c280ef000a15340228049172e152ca488557272e023c6868e0104f5044e0398075042e10bc10a8991024a058c0029483008a4e5c047816e80e701cc092814b0009023e6b28d0d03aa35ea039c21700e608442fd94aa80e700043738217043201cc012800501de2e5c2ab812280e710ec109846900e601a4ae083291a1a023c00086e70c12180ca7a85410a4e22744f8410baa1e044c004811680eb0484085841500ea048e36a831d1b410486217943e821711a4217848280eb10bc2348483025a105420880010dce085c10c83bf087610bc109810b01de00940398075022604841839229011e4dd44ef4121882a102c20883d7042e08641df82151146179c2f481df02421b72089d50f28e6227468d82ab1a2103be00086e7001200142aa8b9681cb11ac68a8375014203941ba80ef08a211ac8d5888b045604fc0dd8d43094e4ca44bd8123009615a42a5854d131216940e0816681df0dd407780f9868a0cdc13040ef86ea091c01a40e5953e1b7400b80f92a4a374c072812708a2129c6c680ef0455039623584510906114423580f902262a7c1ba80e50141049e07c8a9f0dba005c235913b2355044e966811281f311ac8d58a9f0dba005c0dc81bf249a2a7c36e8017037206fc07c816f06ea049caf68823248217b40e7840301c1049e0df8a9f0dba005c0b7837502620b240704113928a08aa077c46b265200448d540e581ce11ac07b8271027e1b7400b816f021203862f684f7061e1bf204fc08905150086044802101ca0a9a010c09f01de038408482e907f60c7c08986e300420d3c13a40e181ae0382089c34305e1027e04f8156820f0e4407a40ef85fe027c17f83e502120be2072c21d07e20424150409f82120b2a044c3fd019501f612b819704990176121824f069e0882007c0e500ba07ac0ae807d001e15740448db11a462284a3e4089a8fe0394175407d81ca02b405580158ef2005202ec0e300ba0c5c9be81c480bb03943bc8137001e022410580e50ef2017403e408981c6003c41e809f01de06dc0728559011203f63bc82ff01f903964ca800f81ca003c08380ab082a05743d380f108ae0894115410781ca51fc08392e505d6572c0599469269d041e0728127020e02b4089412785ce04b44c1832708de105a083c10705d50486128823f0491041e09380e50242003cae5855d0032087c12a8221049a09440838248824f157436a40e58822104c028d47f05d5003e2ac80e3001e06d40db81f503f220f40d5825d0aba0544163812d00a2460413288670daa064c00c821e80a307d40d581b503e20142044c45307ba09b4a10957e80fb179c00ac6d5063a3f6a007c1650ab20054102800f0996150c2a582c701ca1884463400f82ca0054102800f0aba15642d885b50ae6468403e80890612052c4a1408992be02243eb8193025d0226b0b82de80fb16c42b985b5077601f412e8209242d01f62da83bb0b6217fc6a786070c0a0814093945d298a114c2099137064651a200ac00f0aba059407181ff002a0b1c028812700fa054407885590aba057c0c0873301121ccc9cd81768303104c203910505ce219a0afc95f10c2172c0d980898012104c0c0830f11b9014612e80250612250402840158aba1564006801526fa15cca5a808906621ccc0af8431064a257c430866102961884463854502ee0cb484f400f82ca15641338015001e0c0c18081510a8e1e0446381ff0add099e0b282c704ce0814abb85b1009606342ff8d4e858f132c2a5847484cf37d42ac855d02ca038c133800f004a172c136826502ed099e2ae812700fa0544163941503670c740bb84110ef23f6a0bbc31d061e3f5a007c5590aba46040b280e3001e0974012815107ba012c132812d0a9608149cd87330365003e00785590ae6099c0ff81770c4216c42a1860a84cf15cc9be800d001e15642ae918102ca52d40af8205085610c41b7830b1bea052c07895350c42231c9df851b0a8a) (q (ReplayFast.packedGroup 6 0x2640198637027e179436e825b014a07dc2ab813f048a4d647778f5b02863b0c0809505018e182c097949d2cbd00ce07c820101321794019813d8c764592019c13f2a5600cc09e851d0c6e18ec3058575293a1c7c32786570d9a22f20d3c413002903e607c8205027e091c16e823d2cc249840d391191c0649bc14180a504ca0b7c23c92930ab6153414d86cc84972c6c1a28afc847b04fc4898092840b03e41238205102e083e11e820f17ee0d245d5420f866e0cf45cf420592c203e612380f9000a027207cc24700d30b8407c8068835304ac1ac88c8834306841a983570692305a0d0c1a106a20d645ca41a185622f120cec063009a1f220abc1571f5e09d47de415784f60a9c7d5414f829e0d641a98bda829f33141ab8bbe8293156405041399a8a0f4208fc5690a920c340078d210be216843ba40eda8fe0282068ce4d1f3a07747ac40c18e66396a056c7ab050a0a5a00ac0150ab600ae10081f5002a001c01591a70b0a1524321402b802a155c00380150eee0804003841126b21b5403187330daa0f4c0b140078056053c93e8007040207ec0a48f3d1f8e05240568b7317060d5459e40ad8af615e47eb96091f5d009e08280ec800f053c00380150aae4d62003c14f0402009c031899b000d009e0a786d4800f001c0a7801503ea08042af806307a600a436e82050a96009c2c782a11eb5009e03780b7004e0f4c0148d451ebe3bc47c5811f1d8a06740d080c104961dfc06f406385563ef47e3826d1f5d001e0a780ad002a155c003813f0272001c00a814f0402155c9ac86d501a23f1c7d7826d00c63ef2068c007002a053c100855726b21b54155806383a607ec100858900c60f5c2a58143041d018e75c8ec51d8e055c7614007802a157c0fd8201029e1b5400a855726b202b40fa8a5903524ba43a3841706e6087479e8fc71ec23e347d7824b00c615e4003855702723b1c4e080d1148d06a62da92cb130a152c2a492ab12a206a215ccfd11f720a847ed42ab855609dc1508faa85573eec1388fac840b3f1c2c78f6083470d544f8414f8ab600520a4c25d043a2d02056c015038607ec0a792988127024c05689e703462832056c205068a2e92049cbc5040a2962015c1f524c100561008015080e102c04980ad055602840158353053100ae00a84070816024c056802b057208bc0a481070db9052610081488573024c05680a104020054203840b06a60aae0158251044e052436e83910451052626284ba823f3514abc86c68127090400a840b0762047c00a840704020974399830f0daa434200ac20104820aac05080ad002a001420892b701261ccc187825d023e434448d82b8823f0a4414282bc81270aac05080150822001495b8093015a09040fa8201023e1b54399830f1202052215cd01d053e414a00ac2ab014202b400a42ab8556001411082e0855f001406242ab8212105a08dc4df02350a9e270811a8543137408d4085810a046a148c5d502350a3e2f0811a851b128c08d42858b92046a13dc4db023509e626c811a84ef135c08d427589aa046a138c4d3023509b6268811a84cf12e408d426189c6046a12ec6c50235087635f811a81cf100c073413788e604da0d7c457035d04ee207821c82170a74085400b801604ea0d1c33d0345096e09f81c2836304fc01541ad8cba06b20cdc1b1147906062d586ec80bf017c0c087db10de0c6c34f92c08263187494c803f223d023672c808d09be3ecc26c8fbf0b7222ec02681ce811b396414e811b0a1613d428086c91f9604c47df8fb300b645640178fe3011a1e4c3c8915d22fe444c8e3926300521c748fc8f9103363e04b22867b1ab218fc7ee825f0a3e0bcc1b98734823b05a42318195023a17d4267411d87ee07ac08e874d06d9095e64d9659182d093e09a80a0831f063c8ef424d8ac61584050424985ce113c234843c8487243458d40838106046a076c6fb01da3b24039c073171d08fe1878fa484730ff44fc420586a60d5c19e8c4e839f08340e7816e81d70814075422d84ba15da115c2d70da9089608d82391f7108861a88357049d06e618781b8843f042406e420388be11f20e6cd7502d24d920c9c1a50be61ccc0c4830f00063d3a0c1c905122105fe0c9811a8243128408dc17f1976046c0c18b230242518466f4121991204840e6411b839a1ddc10f820302361eec3d9846d1912337c22689330bb2121c65383d703062c8c5be8cdf032a568a10fc6150399080e1018ab2843b098c242411b839a1ddc1b98203030606240e6811b1e8d080e0e694af04061ccc4698fea84071ddc0e64183839a060c3bb817f1975060e2af861d0c7a16e4109817f285a317451a87730ee2070c388854d0a8a1cec0b78c4724de182c5b7856b0b3a043c8d186dc82ff05fc0c18a44837b0d3c52c41838abe07320bfc35919cd058e0bf90ed02c643e20bfc17f0e961d5c872417fa1de1d3486a41638ea2438a08dc161286e127a076c0d307c62752075c12702dd000e001828d054205cc1574003800603ac11640d9a3d217942a484ba80d30d441764005800a003c050804786ae0b82002c11b001e01a4227846d02fe060c173921301b2011c965800529e61cfc39c837101da5414338862102c60ee20c1c2e1001e057c050417f8f8a090208dc00f019d039e1b28467030501a60078785043a) (ReplayFast.packedGroup 6 0x432478e80a1062600742ac830d28fe07ca0a9c54d02a6433c2a286370abe155c0bb8da51e32182c13f859d074a37620bbcf1d0c96193c0a2827f29ea0e9410894cb0e91054e35188891e39037e08880370d9609d4341867d053a18ec3b3815301be1a8c4448ee503f200e20a9d0151fc23c6c17b9645062605143e787e703b20d6a088c6cb006e09d408d82cf05b21a0c33e829d02ee411480696450f96444c6df90bb2182153478b8d5d0d461d9c85f4037859e0b64341867d053a00dc7318e711d2608f4b2240398d9617ca01bc037059e0b64365826d022200e473981ff0be60b64167863b1cf1044601b82d90d061b2c3e581111cca07fc11485f282230b6433e86cb0cd20a7401d863f2c8a097c9c582f31d3e0dcc70c81ff0be601142af8557112900e614e86cb05b209b4340911324ea0e943528d5d00ce495c8e38111044e16242f7963b1c4d00de16782d90d0619f433f86cb053a054c01c803703fa3a5c73b8eab0cea590c8fe87cb1c5e444c92b854d1d5d054e71d8e391c6e38f4033803b0cea590c3e58e1b2226495c2a68e3e806f0b3c16c86830d021b2c14e857d047e09b410281d3081a09440888e731cc207e401b81531c8509462098415101a19dc00e81a882231a940339113238e49d492b8d5d044e16246ec81110a9a3a8475881f90756391a088ce271c6207e41d58110847f0b3c16c86830cfa0a747318e711d260f1c11ec7cb222621b41178e950a9a38946ae86a31d321d9c74d422f8e2a1b6c18a869f0e0908162be8039059e0b643418669053a0814254880d102a444c3c483c71cc2019c3528d5d24ae38842a68e68840b1b2c136851f003a15a410282d90d063994114c63b1cd9081628f86cb003a15a413682cf05b21a0c33e829d078e1f2c88991c7045205dc73982f700ce495cb1d820484530b3c16c86cb0c7617bc2c48e79044f019c1c442218e2a0d72107c4150be508167138e731cca57e474741f1a77e17ba0d4c1a923d500762af86cb040a103c202867d06e60a3416782d907ae1a0c3408669053a1de400e902b0322418412f854b0a921f2c79481f121e100763e3851f0a461494186853901e200740ba4205840a157c2a582cf0a920cac4a88034840b147c102855f041d0076061801d2471083e3e3830d01ba077c29c80f1001e05d40b7811d05661024034420585b21a0433e86cb0abe06443bc84150be605de0bb8e9304da3a7a100c12119fd07f680982751cd5079e19c8034837718ec031413987a604e20d8d0a3212e09e474441ab83562c3a0d0ce5f1f72067e13a8fc483233ab48648275215d05f60be8e931d3e09b4743417d82ee428413c909482ef046c13a90b882ab0554483404980922be43758b2682af2cb40b4814b992205ac58741079caa041c7294147851e3f42065c11305c101a60658069001e050e1708d2b022501a603480cb9a56032c01a81750516117489a82ac80d301a4050413d8f8e077c0ca82b2825f522c07881c08007000c18781890e663d0a095c65d2806454a088cee51dc609d470e410d9d520a8474641078542393a07acea51d5209dc74d40c79ca209b472740bf813a205c05f809d12c2083a060c0290f7a1d543a98fc6817f0274409809d12c2105400a80bf08d244fc39980c1013a04fc72d81471d96155c08240c1882a44fc06040bf813a11a489f813f08a250dc8aa817d1156006c39994b3002a02fc060c0a906ae04aa05fc13f12ee155c90d409d80d200141708351018901a604e813f019e06c403481e7029603d414c8391064101a609f80cf036205d2020c0410bd204fc03480cf017e079c14c40bf808217a409f85e7002e01a436e81e7020e08ba034c13f0082179c00b85e9000a04fc17086dd06a2096457c80cf07220a92020c0210082001409f80cf017e0b840348351044211a41528259082a22ac57c87f504d603040db929a81830b840348287044102fe2f580418042204c2f280210816469c959943f0d5e3764a00842f0c6e151417a4017802e1b72019c157008100860108033017e104c06380c10726098c6d888a10375031e06b85e5018e03cc01080bf082618ec3b8819f0ede10c41c986a7274e35ca079cdd92291031e01080bf0826035c019813f1b6204f416e40bf827e035c2f286dd04b604f405f40c1881a0a1ca7781910d521a9c27540bf81820d6405f40c19936090c1c8888d198902fe1a28177186e0e441254085861e0302020ce4f1caa09c4728403186a20d641344021804218ec8b2823c804304fc01080cf036200c401980411cb63e9404281ff04520944a7b8226808304441a982290e5a0942018c1a10e6608f41738223006100ce01980bf034208f4229813f008102fe05f80330e66031c31d8fea818f02a41a988c8808311dc0204033806602fe09f8021019e0804399823e8067029404c820103ee07f409f85e504b61b7401986370c7604bc2ab8245017e236476781012a0a031c7e2956f0c1502fe122813f04e208140a180bf1d8e3d8408095050b22031c3cf8028817f050c14e813f1fee0b5c05f8ebb1eae3d5408282f32bf102fe13385910052585c05f8fa11f0e590c7bb40bf82863e1405f8f3f2c863cca05fc153027e03cc3be80bf021a1f2ca7c91131aae3b02102c271053a3b8476f8eed1de63fdc16b8eeb1dd24cb488a877c825f)))) (q (q (ReplayFast.packedGroup 6 0x21c046869f097e010414092c307523cba046d0f51e561d3c13f90f7074e4b0c7b940878fb21f6c8bf886f2c8a08bc816405fa0863c5402f90b280c3192c327927524da089a02bd0cb04ea3aca020c69f097e4e1c77340318d96008400e86830d0219f483590871bc2401c14e96450f9621b401882d11cfe09d408d906f20f615242a18d45211257c438a82e0806340dc11790890a9215340bb4021806218ec010402f873e06a2010c0310eee19fc33e86cb003a1a0c34086390aae157c01082d1005e010404380570eb63f0202bc26d0eb63ed2020c68100621c2433f867d0d06007401887770abe00843658681005e18e42ab82d1010e3eec14e805700c2435c827901b21b20c5402040878a9615242a1930500de0cbcabe82dd251234843ba40618d9619fc33e86810d0600740188021005e0b442af8777053a015c7c5806103b24072030c0670c96193cb2287cb2226471c92b92750122089c1d2926b21b9015e3b3854d0e220b74179805700c257e4829874f20a90186791874f1e41015e80e874f203d00be168829d005e41cc7ff9069206259143e5886d045e41d42a4854d20da590c787402f8abe1ddc017829114a100be2ab8f99005e0804679402f86b2030a010c6cb003a1a0404380310abe18e43bb86cb003a1a0433e864b004236940be8549005e082c0b780571c8a020c0c1823923d20492017d1872b850086018855f0c721ddc33f86cb003a1a043258021005e0184105808d0a924b0cae18775086a461a030c16f030608e41b2928c805f1b2c33f867d0d021a0c00e8031004218e404685570a9615242a18153053a00bcb0580df00be01820a9cd451a420914944877481bf3bbc08d8e1e80c3037c72540218abe155ca7a8021011a152cb0540218aae157ca7a875b004100c6365801d0cfe0b840a980a100c200c4236816480c3054c050867d01ae113c03081f882cb44241878351013a0a940b283f705f9054e0a9801d0d0619fc365877908da22ac2ac914303fa0e7c0e2819283fb0c3400e88ab0cfa19fc3659109061e062486c8d550156046c7554153803a1de423681fd0ab222ac8a186210ef20074341867f2c8207f42ac830d0cfa369436585eb0be60c3c9df80ab02a507f636580a1013a17ca0fcc15f05c107ce29282fb18490086010854b12ed0766341875b1ef505de8379037200e590c78840418082355a0a9c67d0cfe431c6aa82751d55047e01683792745016602c8eb482233ad408d90b481bf046c7c440c7a09609d473c408d811a394c38c82751f750236063811b04f23eaa043cf9d1c9a046c7cc402f811a3f2a010c02f0041016e1478e5280b342d413a90cc808300ecb124039807209e408d909c80733a6c1368e8c805f00bc745826d1d2d00de13a90c0805f09e408d90988043429485e82751d45007633e82d9008200dc00e81451cad007601b804100420b3c33e8549003a0c64189905e803b00842a582cf0a920cac01786cb007200740908a12807300e42ab855f142100e6050855903e500de020802f00420b3c16c8683053a016401b8e491c96591488a805a806f016402080210d0619f43658145006e3e1431d8149023d00de020814500aa00bc02c829d2c8a00dc3e581d32226010401082cf053a016c7cb863b0071016e325864f1aba09fc35183a50faa00a202cc041005e008416786830d96016408d81451ef63e2c17b96010a923f2a02cc021008200bc16782d90d060a747248e4b2c8a1f2c88984bf0a923962020c02100b60164020854b059e1a0c7748eeb05ee58048ca405b8a9619f477a4059805e00842a582cf05b21a0c33e829d1c46388471596450f9621b42a4822f1c590106010854b05b2387c365802f023600842a582d92c16010401c863b1df900be010854b0d0200bc1d1802f00420b3c34186810cfa3ec47bc8f8905ee58042a48fb2806f00b41bc8674805f0b643408e4e804300bc34080211f5500be340802105b2393c01086810cfa1b2c13c802f2142016431d86cb041e1de2017c6cb04f2016434080210e1200ba018c031014100be17087150d96016433e86810d060084017829d0ef2103c01b90090ece15349658eff062600d201bc2e10e2a1a0433f802d0cea1f2c8898887061e00da02cc02105b21a04746909d0cfa1a0401090af00421a0c340900b0d9619f43408683004200bc14e802d0cea1f2c8898dbf110e3c542a690b2806f3c4c2a690b0805f0b3c16c829d207a39bc7f8802d0cea1f2c3e991c70f2e410c167903905b239bc13c903b00b60a7431d82e10e2a40fc3b3854d20823c14350940b0986074c2c4905a80430b3c341867d0d960a7401b8275005e04440108ff3208e59143e9879700b24124825863b007215340e9940b1e0d016638a82e10c76412a010c1110d9600dc13a86830cfa0a7406f80210c76432c6df87d922fe04d2010c03700b2044401786cb053a054c3c9803903a61054010808682a70b8408880370d9609d4341867d0cfe0a748bf8153218e403c01c83c703fe3d320a9d6450e2a404206fc111006e00bc36582750d060a742a680df0fb21f7c8bf879702a618ec0ec964502ee3c020ecc111006e00bc36582750cfa0a7478c81778072074ca054153806e1b2c13a86830cfa0a7409ad0172c8a432206fc54d02221b2c01b82750cfa0a7406f8153026a) (q (ReplayFast.packedGroup 6 0xc407180a08097003c01880ec801f00c4050800f0ab20c32007c031014215642ae86fb005a0b8410e8fd2800b05bc01880a10ab2001401682e1001e021418686fb0ef243c438b90e8801f00c4050800f000a0b843888112800b05bc91e803100960284a45816f000a1ccc18780d8809705bc027923d009e0014062804f00620284025806502ea0014016809700d210b4a598074812f00b4170803101420d2c12080dd298501d61208273256e0062034c04f0062012c11d80a0805b00b4356803101421574028c6d5003a1b32025c04b006a0b8419c82ae809f34ac025c085019500b6027802d0d0601442369296805b00b403a8069009600b403a80052832000a025c02d00a20014227804f0096020401880a108da450c0ea8811083613f40518097045a02742b988410b6216bc8b7929d28890276040816f0622072c27b8f5e80a300b4027803100a2028203ac0310142115c07891030381013e00e80310142012c05786cd0d4e195403080ab05b200b4040804f0be202b403a80b3013a04da03ac0810622072c7b38995013d00b602582e1010200c405080d1005a033c00e80af0d9a018432a86a700ea013c18881cb0be202b47b587151ed9013e027893c819f0b84120834b018902ce01880a1003a0b64057807a805b012c01880a1005a1de4059801d015e46fc0308988816700c4050802d0ef2019417080ef006900b6067802d009600c4050801d05b202bc366806102f500b6059802c81a300c405080ab0309033e06580b3926602ca04ec36b0391012e01880a1013a012c06780d101be114412082d5025e035a06fc0d1013a012c0ba80dd848202040ef8409081e105415980dd023a0a2a06bc2e103ce0312068c0cf022e0b82067c03101421c44813404b813a012c16d82408097033c068846d09061134a09804b039e142c02b40d18286033e341809d048226543bc9479054603f204ec29d0daa0b8401880cf1c960a7c724868323a21b3c72c8715013a395a067c29d0daa0b8401882b505523dd434191d10d9e3e4438a8f8f013b09344af408fa38a229427d40858062085a040c03102b9011e20d9142806302740b781090062074c070403180620b84a79815e806304240e982e101ae11b402380171156106c0428351068a0b3401a87110061011e0e981090372087a018c90b0189005e023813f002e50b40b780810482011c09f801701ca13940e5808f081e50b4018408f811e04fc023801701a205ba047d42d027e011c00b85ec808f04fca1680cf008e50b403f830f0e6625da023d42d013a011c0b78083285a0424399830f0a9a142c7f182e10e2e3f5a025c2db05c6012ca5e4047811e50b42728046811f023c06f808f0a2a187c109860a81bf03ec2288843264650b409f80cf0245023ea16813f08a2039407d816f010603dc18686fb011e37942ff934d10e2240cad6408f82de01fc09f80df011e46ecadd81c681ef04fca1680fb02de020c12784c500fe044408680f71c2d043607289030219044609f942d0b62033c432410d82de11440728213039e049c23f8071248503de0b7942d00fe582c06f81e301ee051476f40f7821203dc90f40df80fe582c0ee80de81f750b404e40df828a3b82068c07f01a2076c0964047808e090206cc6fb061a3f7a064c0fb06820322048c0d902320ec2046c6d5081a007403d408984c2046c8554087821a3a9203dc06104a61b32033c40d0029018636a805f803a452202ecf690b1e433a02cc1b7243d015e36c8055803a1b52020c195051e54da00dd4bb003500ee947890e806303840b7402f889a103c88482632b7a172ca20402d80ba0b82010c05721650076010802d003a02f2016c0310d96008434186810cfa19fc14e802d215e43cc815803b27461f2c3e991130f2e00bc794854b0a9a064486490f105a24dac830402fa15e0a74017819121920b4483086a51ab900be6d2829d0a92150c87884bf20c20b446a28ead0236502c04390da805b015401080310cfa19fc36586810d060074016802f033e397a017c04100aa0084018805f0abe19f433f86cb0d021a0c00e802d053a0b447cb8f852c8a590c3e590cd222609fc1d38f6911be00ba020c055004200c402f85570d9619fc33e86810d060074016829d00ce33cc29280890f96444c43680610a9a0104168849b1daa08bc76e40418d96008433f867d0d021a0c00e8031005a017c2ab805500ce33cc292829d01121f2c889806100f60bdc2a6886d00b2015c1bb80411f8901ee80b8ed304ea01ea044c1352c8a09d47818ed300f7126c736406780421a0c02a829d0e2a019c3ec917f2c8a3c0c2a6902c80cf0154010803100be155c365867f0cfa1a04341801d005a1c54030854d00ae40b424d853903e63b72030c0210d061b2c14e8f1d1e0609d4b228e330f960b448e38f0d00ce02440308f2e80ab0084018805f0cfe1a0402a405f849e027c2ac800f0619015685a875b0e31010600e867d0cfe1b6c38a869d05c2326c12b87050abe22846c0402d853a152c2a4804105a2351403d80551d1a402c78a90b3028a00b418c822080ab150c2a4805f0e2a43d48168eb31e56385408d814500aa437c08f8087abe2022202fc54305c2155c2af957d14b257c4393875b0221010614e832b022a017c0208ffd20ca418c1bb82f70e2a2fdcb2c8c9a8083) (ReplayFast.packedGroup 6 0x1e43b740018002024a008c0510d560682004c04b00d90006008808f0036105420580690012006403280af280202846ec809d015a195c2a2804b00020bd2004c6d511820a54149864b00124a94019401b802201d48b24015a6b2018a008c011002a024a008c0110036102ca0c897d041a0554105401b815e012c00880191bb200d42564011810a006c8d28010803702bc01a80608033006401a86d5082a025c07286070bfe038c030807900964a2c00d80b301b5006e04b8019006a1b5420a804b19ae0144ab08061008e4d6c05f94f501d1006601a8019003600c425b80c08037012c2819358802b105400a4019817e011c52c801b0822105400c8a4113e21b0439991eb204a0ad47534019817e006405280dd0036025c008840b082a1044a258047255602b4a0b891513e1006600d8415082202a400d840b082a025c00892ab0031029604b80110b5a02ba00dc0a70036013c05280ce8037025c106820b036a029c0bc8219006a494c00d8038814f025c105820d00961ccc01a91a101c20042052c04b012e083410581b502f2086401a801ba4a6006c00840a38c32073204dc0e30db9026647881030145013669f804c810f3084043409582960dcc0b681568127021405e404d80ca468402685350a5a4f24305864f0126056404b8574812701340ac911f2b71024602586408113012c96191a101d5021e03292370a86167a036c50726b100de036931080431c54010400f801e002c0be8715006d01e635380508073021c04490d5054e429a01bc091036209b4052402b9f8a00ac138827b1d1900ae75482752155003e01c90a7006e3a92000c001086a37ec89f84150216062a005c07519ae002c0b78d93051e003c0158fc7054e394a015c02b0a86364c03c80df0b9601bc69a809480f336546ce82a11b4100ae6c980628017364c031800b1b2601e2005cd93096e00ac005809912be1332011c023238101e603c80a7020d01e603a80b7020d00ae023808500ea1b5401589410df600442a58ddf0192024a015c0470daa01d403c80ed017600ac2e5818102e101e607680750a621b5403180bb005612dc2a1800b01be085421c843500f2026a076c0bb005614c436a8075040e52c40378062816f0984153800e814f3f1c08d8fae814b09d47504091812242ea04dc06b03a202da048c1b102363a52034c415005500c6005809b01620294012c04b095d002e053809b0162026404b804701da002c01280691a6a16b4103804b0a860b3401882dd042203c2034c097001601a40d381be80d3025c05880a5040e20f410c85a90a8603c2012c097082a02f46fd8207003701a48c3400b81ee15c42d3800b03f60244264801b01de1cbca59951c8037025c0fd8170801703dc2d38573008e035c052809903de1524048804b0a96009404b800b0eea24ac00d40f783f6026404b80f702f2267207bc0b1012e150c10c80f181be0ae200dc43327aa006c83c818c81db029c04d80b10183025c03140a781360b6400e80b1012e1b3403086ab014e426c83387552121029e04d80b1003a1b3435580610d4e025c07181ef05a20b6416b829d014e00a43aa8f9a814f4114836900d1e9642ec85f877d222a1a6a04dc0a701da025c037809b0daa018a053c097002a03c401f8207014e03dc2d680c101f71aac02840f7814e1b5400a80a7012e0672078c047006a02da077c3950e6503b6077804701da00547cd40ef8966011c0768fbd0eba12cc04b804701da010c85b8503222e1d6485e40ed808601bc27880b681cb014403082be81c70144030892681c316b40b8400386f6000a00dc01b0005037eb17800281bb082400140d98376000a06bc1c3000503460988002819f514c00140cb8e32000a062c427000502ce24d8002815f4acc00140ad92c2000a055d4370005028e94c800281434974001409fa45a000a04ed1a70005025e2f28002811f17a400140858eee000a040c561000501f631e800280eb18ec00140698c72000a032c6370005016630e8002809f186c001404b8aae000a023c55f000500d62ad800280631524913402d8006518c00d802d1062000c22b82e70c3a11dc1188949104500b6001845728cd0046289817e801f1c240014005a85a000e0078011000a074c001400f805a11cc008800f000a074c01880a101e2012c03284e5115657b401a87c1035e512c21b80470e8e47a493882ef00b2153415d404780220c3c00281d305c2020491085ed09ee3dbc19f807d04a900b6008800503a600b420c80fc805b003c2369143000a074c0088003002200140e9841b08da011c007844f010200c4050821301e2522caf69161035e21948b7812b075a00d489e800f000a074c01680310142013c4c4838b12fe02bc0a685f3034a3c22027c5491171011e008800f000a074c040803101420c440e5804701e222acaf6944b061e06ca023c175008e0a7406e9143001d011e00281d3001e011c008c01100970b8402581168023012c007802d08da4ab40349419132a5254008808f04810046034800503a6020401880a1283221c403a804f001e02140a0801122de01ac0a84085801e52ac040846d255a01a4a0c8995000a074c0e588710912114c137838f070606b48a981e107161c2c9a74069a55a00c40509419000a04f4034855d063901d6018814880d300b47b0404f801e))) (q (ReplayFast.packedGroup 6 0x21400c821d19e6021c767401980323f6a010c0c300ee003e0458c34800300d4025806b018600fc000816f01060a3c11a800f1caa0874010825d0df22fa2010c1e900d9003e01f8031000205bc041828f04361b5407d807900a21ab49dc895f1216395c04885530a3a01ec13282db07ae103c036800f00ea0082018c44f009e00cc028895f26b600c416a86d4806700cc2a5809e807f0004227821b011a02e404d804f01420994058803e8143000410d80b9089e0c24182800b2421013e8c0804e813708ac018406b806a117c0269165001601dc173821b19e602841f88c9b0136377a01bc0370169011e0ea80bc807701ac01d403780ee02ca008c0370021011602380448053011c0144023808e008a04cc0470131005e00b80108077011c01d40b9808e23b205bc14f002102d612580108167090c0084027808e009a041c083002102c6023885e815f034c00840ad87260042054c2450021029e023853a814b011c36e40a3a72a0042050c82f0021027e70b80108137011c7084097808e2e1a049c04724fd02460239360811f011c05a408d808e02ea045c34d002102260878010810f0354008407d808e041203dc047020101de1ac8010805b233c016406f81f2004202dc011008e020c05d8e5f00ea016a032c0751f75017600580751f910046023801114b2017450380c50672286a02ec0ad002300440cd4053806a0a3a016c121051e032a008c04714a20044023802d14b2091c1a18a1a809b011c064402d808e11ec06b89c5008e012c5258a59069e281c01689dd009a014c36e8651146622fc40187b90b8605841f081a280a7011c52c834f140e0ef451982230191013602389dd144e19bc40187b903c900b6023804b019a292c016805d009a014c49a404d808e11ec06b89b322320132016c047009611ec06b8105005a114ca82936900ca0d9420394092412022a032c04700ca117c23d80d7019a01364de83e500990196023845f009611ec01680cd149624d41f28a33008e012c06b810504220f5c229950526d20d94a04808a805b011c025847b01ae04140668a59149600b4032845f00de24d41a183e507e22874a8c8a0880df011c032845f08f6035c06689bb07e20132032c0cd00ba011c23d80d7009a014e1f28052809b011c0258a4b126a2712016c04708f6035c0668a59009a00b402ec45b00a7011c03b89dc809b011c23d80d714b2117c016c355008e012c52589b51efe278a008c047002205bc2ec8a5906aa0d3c06489f1140e0b9c0ad802d19c244cc0298035008e012c525812101950046026816f008e271400889dc809b011c0b78a59009a281c02e89c5226a116c1aa80c9146654644f8405d808e01340018a06809b011c0de404385ce0a24194403f81b2089200ac015010d00f600a905a8073011c00080d6803f011c00f4037806e0dcc04a873300020624b36403786e602543998001031233ac67f8b2d07ee18641ab8bdd006e07ac7a48409195900de1b9805c804b3d940cc819716d9007e0b380b480371f84113401188be44d2004c44519a5001e003801b008e00440048f6503a602ec012801f059a074c05d829d044a152403788e51fb63e5c7c28fe70d2a3b3a012c1d30036011c0088009004a00fc42f8224804b00947b2401b808e00247b2801b000e074c05d82d90049001e004800702dd006e004801b02de0024023801b01760b6400e82d7007e217caee8037002202f47d48fb91f8a3e5c77e8f852bf201ec8e68351120900967d481d71e8d007e00f82d3017500460048043004900260048015007200f40088fda807b002403280150b721aec01e802b1a4a07c201ec2a7019500e6026816f02663d92004c009007201f486a803d1d4a09ec04490c080fb002403e808d01ea098413c90c4811b022401c407d801200e401ec09102c50026004804700fa038c36e803d00c2439203ec009008e3d942c6809a8013011c07d80e30dba01840044063800205ba022c045030e03fa01ec5910b163dc2006c00d007a034202fc04700461b740c78063008e017c05d406380ce018a036ccf30146326a034c16d02e6296a033c0150bdd0156002800103122a6c04a805480bb00040028189035605a402ac0851e8d013ea1083088063113c0e04029a7e64aba00fc1f5000d006e0f78006802b023c00d80fb0096466c00a80750341006e00f80970a9201d400d401f80ea005404780291cbd00560fb80148037007c03a80650a86152400d40299fb609ec7e2401b8ede02e41624007806a006c25b80311a8a0f4c02780150096001c005806f0d6248ec01492cb00aa3d7c3898f8b0a960eac7848c4280ab006c25b8031008e0a1436e404f80ce0f4200dc01b00c2011c00a85b5031e1b7200dc007002a012c09480d8802b01d4003400980ba4302003d165008e0024027801b00d21b7403280070a92063c02a80350029001e00d9261001201940008007040e00d4a58928100de4a8a004c01b00d201f404f927d00121dbc00f92ed1bb201b2004c5490011015628786a900aa1b42036d1dd011e089200dc01b00d3025c01880cf096e190a00dc0b100d2103409c80690162023400d840d040e018c9da86d680d3006c36e80b100fa013c9ac806901e60f4c03140698ede15240c7401b8162006c2a483d30edd006e058801900130024112401980c2) (q (ReplayFast.packedGroup 5 0x60028001001100160318003806a000c2dc8005010600b2001c003000e02ac00581d3001a0014093804b014e02a4007809f012e01c4124400f8002000c00380ab001a012c013400b8016000c00380ab00960044007400ba832000a003c003010a074c0038189000a002c0014007800a000c003800b802e397a003c00700160294001840303a64fcc8c595250049002e0e98003089a4c3c003800b27e6488488380e7004a0292005c015072e000c226930f000e074c9f992210032011400980070102002a00cc0030466001437c82b704f90056001844d261e001c00581d302764fcc02292210102004e0008005015e01cc37d8ebd1c32076c76b400b80ce051a003c00b006a4ed40a380052ac201440158015000d002e01a8147000611340e9800b261e004c03080510d5a359c49f8006802722f42d280068017000c01a8083000a103c36a8ea9043a09745f44005806a000c0028001051e003400d801303a600a400583d7003201441159561073e2d92005c001001a004c0e9802915b600040068b8503a60234147807f000605acb3d800b08961ec402a8b530f72103c45b80cd1319006e000800d171d004e00081d3005200345c2808d051e000c1b983f700d21cb43998f4f1e9220442048f51043a2b643fa8b6a801f0154001400d8006159404e4009801a2de2001c003001200360008077171d00260008b790007000c12380ac80070024001800d00ee2cca006c00900062c72004c00d006a00045bc8009051e11e402b8018801b01dc004ccd3001e002400680b70bb205ac0518be8801b33fc9a187b9100622fc0269519196d002600487b10f724cf467f400b851e0082000c035000200e40b7800d000200e411a828f0106006407d804b0016162400d80131a8e00f402f401b800e008c72f400b801a0a3c00c804b0daa0a7400e8001095a007c00d800b0852015a00dc08310ae006c0ca84630082022411b401f81f63f1407d806480170144356800b00ea3e2a005c0510d5a410c02886ad01f600e402c80070076031a000c035006200340008235051e020c00580190daa01e4028804b0d5a007c0238e5e803f020c14781d300ba01240178011121602540c48afb12a2024c71a4019843a00cc7ed400b83a6016c0258083051e087400c805d0016012400f80368067087403a8fc6803f087438884770086015c00f8e5480630004006806300ee2c72006c001001a2b2c01c8b32801b00045998005006a014c041800d005b397c009c0751ca50036041805900a6074c006808f0026012c6698cf301320ff40b08203087e00b467f4021810607b2000c001006a012c010821b00fa) (ReplayFast.packedGroup 0 0x300de0002001c00302dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36115 : (runProg 6 (evenMask 217) (s36115,get4 s36115 0) p36115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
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
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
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
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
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
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36115 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,Z7516,(R u1 Z3 1)⟩,⟨Z611,Z4807,Z611,Z611⟩,⟨Z1434,Z5438,Z1434,Z1434⟩,⟨(R u109 Z2315 109),Z6638,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z158,Z3861,Z7721,Z158⟩,⟨Z958,(R Z4962 u120 120),Z958,Z958⟩,⟨Z1645,(R Z5604 u120 120),Z1645,Z1645⟩,⟨(R u113 Z2551 113),Z6839,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z295,Z4276,Z295,Z295⟩,⟨Z1139,(R Z5108 u106 106),Z1139,Z1139⟩,⟨(R u104 Z1856 104),(R (R Z5855 u62 62) u126 126),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2808 u39 39) u63 63),Z7086,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z499,(R Z4652 u106 106),Z499,Z499⟩,⟨Z1333,(R (R Z5283 u62 62) u126 126),Z1333,Z1333⟩,⟨Z2158,Z6254,Z2158,Z2158⟩,⟨Z3320,(R (R Z7407 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3652,(R Z7551 u64 64),(R u65 Z31 65)⟩,⟨(R Z694 u16 16),(R Z4831 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1469 29),Z5475,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6734,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z179,Z3996,Z7749,Z179⟩,⟨Z991,(R (R Z5000 u62 62) u126 126),Z991,Z991⟩,⟨Z1723,Z5658,Z1723,Z1723⟩,⟨(R u49 Z2589 49),Z6865,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4336,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1190,(R Z5153 u120 120),Z1190,Z1190⟩,⟨Z1931,Z6018,Z1931,Z1931⟩,⟨(R u113 Z2928 113),Z7155,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z530,Z4737,Z530,Z530⟩,⟨Z1358,(R (R Z5325 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2223,(R (R Z6326 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3378,(R (R Z7439 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,Z7595,(R u65 Z64 65)⟩,⟨(R Z771 u80 80),Z4862,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5525 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4084,(R Z7781 u64 64),(R u1 Z195 1)⟩,⟨(R u24 Z1007 24),Z5042,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1789,(R Z5732 u106 106),Z1789,Z1789⟩,⟨(R u60 Z2646 60),(R (R Z6933 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z354,(R Z4405 u120 120),Z354,Z354⟩,⟨(R u24 Z1209 24),(R Z5204 u120 120),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1975,Z6086,Z1975,Z1975⟩,⟨(R u127 Z3038 127),(R (R Z7198 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z556,(R Z4761 u106 106),Z556,Z556⟩,⟨Z1401,Z5367,Z1401,Z1401⟩,⟨Z2246,Z6390,Z2246,Z2246⟩,⟨Z3460,(R (R Z7458 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3800,(R Z7626 u64 64),(R u1 Z101 1)⟩,⟨Z908,(R (R Z4919 u62 62) u126 126),Z908,Z908⟩,⟨(R u29 Z1564 29),(R Z5566 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6793,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z275,Z4192,Z7830,Z275⟩,⟨Z1039,Z5079,Z1039,Z1039⟩,⟨Z1834,Z5774,Z1834,Z1834⟩,⟨(R u113 Z2714 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z4516,Z459,Z459⟩,⟨Z1254,Z5242,Z1254,Z1254⟩,⟨(R u104 Z2067 104),Z6162,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7301 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z579,Z4785,Z579,Z579⟩,⟨Z1418,(R Z5404 u120 120),Z1418,Z1418⟩,⟨(R u60 Z2262 60),(R Z6530 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3506,(R (R Z7481 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,Z7527,(R u65 Z19 65)⟩,⟨Z615,Z4813,Z615,Z615⟩,⟨Z1444,Z5445,Z1444,Z1444⟩,⟨(R u109 Z2326 109),Z6662,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z163,Z3868,(R Z7729 u64 64),Z163⟩,⟨Z968,Z4969,Z968,Z968⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5615 u62 62) u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),Z6844,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z299,Z4296,Z299,Z299⟩,⟨(R Z1144 u88 88),Z5117,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1860,Z5958,Z1860,Z1860⟩,⟨(R u103 Z2829 103),Z7100,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z508 u106 106),(R (R (R Z4668 u62 62) u106 106) u126 126),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1344,(R Z5299 u120 120),Z1344,Z1344⟩,⟨Z2189,Z6278,Z2189,Z2189⟩,⟨Z3328,(R (R Z7413 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3674,Z7558,(R u1 Z36 1)⟩,⟨Z715,Z4838,Z715,Z715⟩,⟨(R u93 Z1484 93),(R Z5489 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,Z6742,Z2435,Z2435⟩⟩,⟨⟨Z183,(R Z4023 u106 106),Z7756,Z183⟩,⟨(R u24 Z995 24),(R Z5008 u120 120),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1737,Z5674,Z1737,Z1737⟩,⟨(R u113 Z2603 113),(R Z6873 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z334,(R (R Z4362 u62 62) u126 126),Z334,Z334⟩,⟨(R Z1196 u88 88),(R Z5173 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1945 u40 40),Z6034,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2942 u125 125),(R Z7166 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z541,Z4741,Z541,Z541⟩,⟨Z1369,Z5335,Z1369,Z1369⟩,⟨Z2230,(R (R Z6334 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3417,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,Z7601,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4872 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),(R Z5535 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4115 u62 62) u126 126),(R Z7790 u64 64),(R u65 Z232 65)⟩,⟨Z1018,(R (R Z5049 u62 62) u126 126),Z1018,Z1018⟩,⟨(R u103 Z1808 103),Z5738,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2664,(R (R Z6941 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z380,(R (R Z4415 u62 62) u126 126),Z380,Z380⟩,⟨(R u24 Z1213 24),Z5210,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6106,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R Z3049 u124 124),Z7245,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z560,Z4769,Z560,Z560⟩,⟨Z1406,(R Z5375 u106 106),Z1406,Z1406⟩,⟨(R u60 Z2250 60),Z6414,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3467,(R (R Z7469 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,Z7690,(R u65 Z115 65)⟩,⟨Z923,(R (R Z4935 u62 62) u126 126),Z923,Z923⟩,⟨(R u93 Z1581 93),(R Z5577 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z6802,Z2522,Z2522⟩⟩,⟨⟨Z282,Z4216,(R Z7836 u64 64),Z282⟩,⟨(R u93 Z1076 93),Z5088,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1844 u40 40),(R (R Z5798 u106 106) u120 120),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2746,(R (R Z7068 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z471,(R (R Z4548 u62 62) u126 126),Z471,Z471⟩,⟨(R u93 Z1287 93),Z5253,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u104 Z2082 104) u120 120),Z6182,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u127 Z3244 127),(R Z7369 u64 64),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R Z588 u16 16),Z4789,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1422 60),(R (R (R Z5413 u62 62) u120 120) u126 126),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2286,Z6550,Z2286,Z2286⟩,⟨Z3550,(R (R Z7486 u16 16) u80 80),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,Z7535,(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4817,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1451,(R Z5457 u106 106),Z1451,Z1451⟩,⟨(R u45 Z2331 45),Z6690,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z167,Z3976,Z7734,Z167⟩,⟨Z979,(R (R Z4977 u62 62) u126 126),Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5636 u62 62) u106 106) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2574,Z6850,Z2574,Z2574⟩⟩,⟨⟨Z314,Z4314,Z314,Z314⟩,⟨Z1148,Z5127,Z1148,Z1148⟩,⟨Z1864,Z5978,Z1864,Z1864⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z7127 u64 64),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z512,(R (R Z4703 u62 62) u126 126),Z512,Z512⟩,⟨Z1349,Z5313,Z1349,Z1349⟩,⟨Z2209,(R (R Z6298 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3351,(R (R Z7419 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,Z7581,(R u1 Z40 1)⟩,⟨(R Z721 u80 80),(R Z4845 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5499 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6746,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z187,(R (R Z4041 u62 62) u126 126),Z7763,Z187⟩,⟨Z999,(R Z5017 u120 120),Z999,Z999⟩,⟨Z1761,(R Z5694 u120 120),Z1761,Z1761⟩,⟨(R u113 Z2613 113),Z6879,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4370,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1200,(R (R Z5185 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u104 Z1961 104),Z6046,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7173 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z545,(R (R Z4749 u62 62) u126 126),Z545,Z545⟩,⟨Z1384,Z5347,Z1384,Z1384⟩,⟨(R Z2237 u111 111),Z6350,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3433,(R (R Z7448 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z87,Z3762,Z7614,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4887 u62 62) u106 106) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1529 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2509 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z256,Z4130,Z7820,Z256⟩,⟨Z1025,Z5062,Z1025,Z1025⟩,⟨Z1820,(R (R Z5745 u62 62) u126 126),Z1820,Z1820⟩,⟨(R Z2677 u120 120),Z6956,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4462 u62 62) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1217 24),(R Z5218 u120 120),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u103 Z2022 103),Z6126,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z3060 60),Z7280,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z564,Z4773,Z564,Z564⟩,⟨Z1410,(R (R Z5380 u62 62) u126 126),Z1410,Z1410⟩,⟨(R u60 Z2254 60),Z6434,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3493,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,Z7712,(R u65 Z125 65)⟩,⟨Z930,Z4947,Z930,Z930⟩,⟨(R u93 Z1591 93),Z5588,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),Z6809,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z287,(R (R Z4247 u62 62) u126 126),(R Z7845 u64 64),Z287⟩,⟨Z1091,Z5093,Z1091,Z1091⟩,⟨Z1848,(R (R Z5809 u62 62) u126 126),Z1848,Z1848⟩,⟨Z2770,(R (R Z7075 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z477,(R (R Z4583 u62 62) u126 126),Z477,Z477⟩,⟨Z1304,Z5259,Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z6206,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z7382 u64 64),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z594,(R (R Z4797 u62 62) u126 126),Z594,Z594⟩,⟨(R u60 Z1426 60),Z5422,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2293 u124 124),Z6574,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3570,Z7491,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,Z7546,(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4822 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1462 u124 124),(R (R Z5462 u62 62) u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2338 45),Z6726,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z175,Z3988,Z7738,Z175⟩,⟨Z986,Z4986,Z986,Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5645 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z6854,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4325,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1158 24),Z5143,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1906 109),Z6002,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u24 Z2853 24),Z7140,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z522,(R (R (R Z4716 u62 62) u120 120) u126 126),Z522,Z522⟩,⟨Z1354,Z5318,Z1354,Z1354⟩,⟨Z2214,(R (R Z6314 u16 16) u80 80),Z2214,Z2214⟩,⟨Z3359,(R (R Z7434 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,Z7588,(R u1 Z44 1)⟩,⟨(R Z746 u16 16),Z4854,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5514 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u104 Z2475 104),Z6751,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z191,Z4051,Z7777,Z191⟩,⟨Z1003,(R Z5036 u106 106),Z1003,Z1003⟩,⟨Z1774,(R Z5710 u106 106),Z1774,Z1774⟩,⟨(R u113 Z2617 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4381,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 Z1205 24),Z5195,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u104 Z1965 104),Z6066,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7193 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z550,Z4754,Z550,Z550⟩,⟨Z1394,Z5357,Z1394,Z1394⟩,⟨Z2242,Z6374,Z2242,Z2242⟩,⟨Z3452,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3767,Z7618,(R u1 Z91 1)⟩,⟨Z904,(R (R (R Z4899 u62 62) u120 120) u126 126),Z904,Z904⟩,⟨Z1553,(R Z5552 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2513 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z265,Z4138,Z7824,Z265⟩,⟨Z1035,(R Z5069 u120 120),Z1035,Z1035⟩,⟨Z1827,(R Z5768 u106 106),Z1827,Z1827⟩,⟨Z2681,(R Z7021 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z441 65),(R Z4487 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1221 24),(R Z5228 u106 106),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6146,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u60 Z3067 60),(R (R Z7296 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z569,Z4779,Z569,Z569⟩,⟨Z1414,(R Z5398 u106 106),Z1414,Z1414⟩,⟨(R u60 Z2258 60),Z6498,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3500,(R (R Z7477 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,Z7716,(R u65 Z129 65)⟩,⟨Z934,Z4953,Z934,Z934⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5599,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2531 49),(R Z6817 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z291,Z4258,(R Z7852 u64 64),Z291⟩,⟨(R u24 Z1111 24),(R (R Z5100 u62 62) u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1852,(R (R (R Z5841 u62 62) u106 106) u126 126),Z1852,Z1852⟩,⟨(R Z2783 u120 120),(R (R Z7079 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z488,(R Z4607 u120 120),Z488,Z488⟩,⟨Z1323,(R (R Z5266 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2151,Z6226,Z2151,Z2151⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7401 u16 16) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨Z601,Z4802,Z601,Z601⟩,⟨Z1430,(R (R Z5429 u62 62) u126 126),Z1430,Z1430⟩,⟨(R u45 Z2302 45),Z6590,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3578,Z7496,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,Z7517,(R u1 Z4 1)⟩,⟨(R Z612 u80 80),Z4808,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1440,(R Z5439 u120 120),Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z6646,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z159,Z3863,(R Z7722 u64 64),Z159⟩,⟨Z959,(R (R Z4964 u62 62) u126 126),Z959,Z959⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5606 u62 62) u126 126),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z6841,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z296,Z4278,Z296,Z296⟩,⟨Z1140,(R Z5111 u120 120),Z1140,Z1140⟩,⟨(R u104 Z1857 104),(R (R (R Z5858 u62 62) u120 120) u126 126),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2809 u63 63),(R Z7094 u64 64),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z502,(R Z4656 u106 106),Z502,Z502⟩,⟨Z1335,(R (R Z5294 u106 106) u120 120),Z1335,Z1335⟩,⟨Z2159,Z6258,Z2159,Z2159⟩,⟨Z3321,(R (R Z7409 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,Z7552,(R u65 Z32 65)⟩,⟨(R Z695 u16 16),Z4833,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1472 29),(R Z5477 u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2383 45),Z6735,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z180,Z4008,Z7750,Z180⟩,⟨Z992,(R Z5005 u106 106),Z992,Z992⟩,⟨Z1725,(R Z5659 u120 120),Z1725,Z1725⟩,⟨(R u49 Z2590 49),Z6866,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z331,(R Z4341 u106 106),Z331,Z331⟩,⟨Z1192,(R (R Z5155 u62 62) u126 126),Z1192,Z1192⟩,⟨Z1941,Z6022,Z1941,Z1941⟩,⟨(R u113 Z2933 113),Z7156,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z4738,Z531,Z531⟩,⟨Z1359,Z5328,Z1359,Z1359⟩,⟨Z2224,(R (R Z6327 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3382,(R (R Z7440 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R Z7596 u64 64),(R u65 Z65 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4864 u120 120),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1502 29),(R Z5528 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2495 49),Z6766,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4095 u106 106),Z7784,(R u65 Z221 65)⟩,⟨(R u24 Z1008 24),(R Z5043 u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1791 u39 39),(R Z5733 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2647,(R (R Z6936 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u24 Z356 24),(R Z4406 u120 120),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1210 24),(R (R Z5206 u62 62) u126 126),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6090,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u127 Z3042 127),(R (R Z7199 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z557,(R Z4764 u120 120),Z557,Z557⟩,⟨Z1402,Z5368,Z1402,Z1402⟩,⟨Z2247,Z6394,Z2247,Z2247⟩,⟨Z3462,(R (R Z7459 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3810,(R Z7629 u64 64),(R u1 Z102 1)⟩,⟨Z920,Z4927,Z920,Z920⟩,⟨(R u29 Z1565 29),(R (R Z5568 u106 106) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),Z6797,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z276,Z4200,(R Z7831 u64 64),Z276⟩,⟨(R Z1040 u88 88),Z5083,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1838,(R Z5779 u120 120),Z1838,Z1838⟩,⟨(R u113 Z2720 113),Z7058,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z460,(R (R Z4545 u62 62) u126 126),Z460,Z460⟩,⟨(R u29 Z1255 29),(R Z5243 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z2069 104),Z6170,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7305 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z580,Z4786,Z580,Z580⟩,⟨Z1419,(R (R Z5406 u62 62) u126 126),Z1419,Z1419⟩,⟨Z2264,Z6534,Z2264,Z2264⟩,⟨Z3545,(R (R Z7483 u16 16) u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7530 u64 64),(R u65 Z20 65)⟩,⟨(R Z616 u80 80),Z4814,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1445,Z5449,Z1445,Z1445⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6666,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z164,Z3875,Z7730,Z164⟩,⟨Z969,(R Z4972 u106 106),Z969,Z969⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5623 u62 62) u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),Z6845,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,(R Z4300 u120 120),Z300,Z300⟩,⟨(R Z1145 u88 88),Z5122,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1861 104),Z5962,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7101,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4687 u62 62) u126 126),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1345,(R (R Z5301 u62 62) u126 126),Z1345,Z1345⟩,⟨Z2197,Z6282,Z2197,Z2197⟩,⟨Z3333,(R (R Z7416 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R Z7560 u64 64),(R u1 Z37 1)⟩,⟨(R Z718 u80 80),Z4839,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5490 u106 106) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6743,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z184,Z4028,(R Z7758 u64 64),Z184⟩,⟨(R u24 Z996 24),(R (R Z5010 u62 62) u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1754,(R (R Z5678 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2604 113),Z6875,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4363 u62 62) u126 126),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1197 u88 88),(R (R Z5174 u106 106) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1946 u40 40),Z6038,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2946,(R Z7169 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z542,(R Z4744 u106 106),Z542,Z542⟩,⟨Z1380,(R Z5336 u120 120),Z1380,Z1380⟩,⟨Z2231,(R (R Z6338 u16 16) u80 80),Z2231,Z2231⟩,⟨Z3422,(R (R Z7444 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R Z7604 u64 64),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4874 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),Z5536,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,(R (R Z4116 u62 62) u126 126),(R Z7793 u64 64),Z244⟩,⟨Z1019,(R (R (R Z5052 u62 62) u120 120) u126 126),Z1019,Z1019⟩,⟨(R u103 Z1809 103),(R Z5739 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2670,(R (R Z6943 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4416 u62 62) u126 126),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u24 Z1214 24),Z5211,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z6110 u16 16) u80 80),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u60 Z3054 60),Z7258,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z561,Z4770,Z561,Z561⟩,⟨Z1407,Z5376,Z1407,Z1407⟩,⟨Z2251,Z6422,Z2251,Z2251⟩,⟨Z3488,(R (R Z7470 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R Z7696 u64 64),(R u65 Z116 65)⟩,⟨Z924,Z4940,Z924,Z924⟩,⟨(R u93 Z1582 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),Z6803,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z283,(R Z4227 u106 106),Z7840,Z283⟩,⟨(R u93 Z1077 93),Z5089,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1845 104),(R (R (R Z5800 u62 62) u106 106) u126 126),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2750,(R (R Z7069 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z472,Z4555,Z472,Z472⟩,⟨(R u93 Z1292 93),(R Z5254 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z6190,Z2083,Z2083⟩,⟨(R u127 Z3246 127),Z7378,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R Z590 u16 16),Z4793,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1423 60),Z5419,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6554,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3564,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,Z7536,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4819 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1453,Z5458,Z1453,Z1453⟩,⟨(R u45 Z2333 45),Z6694,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z172,Z3980,Z7735,Z172⟩,⟨Z983,Z4979,Z983,Z983⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5639 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z6851,Z2575,Z2575⟩⟩,⟨⟨Z317,Z4316,Z317,Z317⟩,⟨(R u24 Z1154 24),(R (R Z5136 u62 62) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1868,Z5986,Z1868,Z1868⟩,⟨Z2841,Z7134,Z2841,Z2841⟩⟩,⟨⟨Z513,(R (R Z4704 u62 62) u126 126),Z513,Z513⟩,⟨Z1350,Z5314,Z1350,Z1350⟩,⟨Z2210,(R (R Z6306 u16 16) u80 80),Z2210,Z2210⟩,⟨Z3352,(R (R Z7420 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,Z7582,(R u1 Z41 1)⟩,⟨Z722,(R (R Z4847 u62 62) u126 126),Z722,Z722⟩,⟨(R u93 Z1490 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6747 u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z188,(R (R Z4042 u62 62) u126 126),(R Z7765 u64 64),Z188⟩,⟨(R u24 Z1000 24),(R (R Z5019 u62 62) u126 126),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1762 u106 106),(R (R Z5696 u62 62) u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2614 113),(R Z6880 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4376,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1202 24),(R (R (R Z5188 u62 62) u120 120) u126 126),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 Z1962 104),Z6050,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7189 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z546,Z4751,Z546,Z546⟩,⟨Z1385,(R Z5348 u120 120),Z1385,Z1385⟩,⟨(R Z2238 u111 111),Z6358,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3434,(R (R Z7449 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z7615,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4892 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5544 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z261,Z4132,Z7821,Z261⟩,⟨Z1029,Z5064,Z1029,Z1029⟩,⟨Z1821,(R (R (R Z5748 u62 62) u120 120) u126 126),Z1821,Z1821⟩,⟨(R Z2678 u124 124),(R Z6958 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4463 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1218 24),(R (R Z5220 u62 62) u126 126),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6130,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u60 Z3061 60),(R Z7291 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z565,Z4774,Z565,Z565⟩,⟨Z1411,Z5384,Z1411,Z1411⟩,⟨Z2255,Z6438,Z2255,Z2255⟩,⟨Z3495,(R (R Z7474 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3824,Z7713,(R u65 Z126 65)⟩,⟨Z931,(R Z4948 u120 120),Z931,Z931⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5593,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2528 49),Z6811,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z288,(R (R Z4248 u62 62) u126 126),(R Z7847 u64 64),Z288⟩,⟨Z1095,(R Z5095 u106 106),Z1095,Z1095⟩,⟨(R u104 Z1849 104),(R (R (R Z5812 u62 62) u120 120) u126 126),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2779,(R (R Z7076 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z478,(R (R Z4584 u62 62) u126 126),Z478,Z478⟩,⟨Z1307,(R Z5261 u106 106),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z6210,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z7394 u64 64),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z595,Z4799,Z595,Z595⟩,⟨Z1427,(R Z5424 u106 106),Z1427,Z1427⟩,⟨(R (R Z2294 u106 106) u124 124),Z6578,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3572,Z7492,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,Z7547,(R u65 Z28 65)⟩,⟨Z671,(R (R Z4824 u62 62) u126 126),Z671,Z671⟩,⟨(R Z1463 u124 124),Z5464,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2357 109),Z6731,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z176,Z3990,Z7739,Z176⟩,⟨Z988,(R (R Z4989 u62 62) u126 126),Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5648 u62 62) u120 120) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R Z6855 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z325 u39 39),Z4332,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1167,(R Z5144 u120 120),Z1167,Z1167⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6006,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2893,Z7143,Z2893,Z2893⟩⟩,⟨⟨Z524,Z4733,Z524,Z524⟩,⟨Z1355,Z5321,Z1355,Z1355⟩,⟨Z2217,(R (R Z6315 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3372,(R (R Z7435 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,Z7590,(R u1 Z45 1)⟩,⟨(R Z747 u16 16),(R Z4855 u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1496 93),Z5516,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u104 Z2478 104),Z6755,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z192,Z4060,Z7778,Z192⟩,⟨Z1004,(R Z5037 u106 106),Z1004,Z1004⟩,⟨(R Z1786 u39 39),(R (R Z5715 u62 62) u126 126),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2628,(R (R Z6917 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z346 103),Z4384,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 Z1206 24),Z5198,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u104 Z1966 104),Z6074,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2999,(R (R Z7195 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z551,Z4755,Z551,Z551⟩,⟨Z1395,Z5358,Z1395,Z1395⟩,⟨Z2243,Z6378,Z2243,Z2243⟩,⟨Z3454,(R (R Z7454 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,Z7620,(R u1 Z92 1)⟩,⟨Z905,Z4904,Z905,Z905⟩,⟨(R u29 Z1554 29),Z5554,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z267,(R (R Z4182 u62 62) u126 126),(R Z7826 u64 64),Z267⟩,⟨(R Z1036 u88 88),(R (R Z5071 u62 62) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1828,(R Z5769 u106 106),Z1828,Z1828⟩,⟨(R u49 Z2682 49),Z7028,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4497 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1222 24),(R Z5231 u120 120),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6150,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u60 Z3068 60),(R (R Z7297 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z573,(R Z4780 u120 120),Z573,Z573⟩,⟨Z1415,(R (R Z5399 u106 106) u120 120),Z1415,Z1415⟩,⟨(R u60 Z2259 60),Z6510,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3501,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R Z7717 u64 64),(R u65 Z130 65)⟩,⟨Z936,Z4955,Z936,Z936⟩,⟨Z1606,(R Z5601 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6834,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z292,Z4260,Z292,Z292⟩,⟨Z1114,Z5102,Z1114,Z1114⟩,⟨Z1853,(R (R Z5843 u106 106) u120 120),Z1853,Z1853⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7080 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z491,(R (R Z4615 u62 62) u126 126),Z491,Z491⟩,⟨Z1327,(R Z5270 u106 106),Z1327,Z1327⟩,⟨Z2152,(R (R Z6234 u16 16) u80 80),Z2152,Z2152⟩,⟨Z3317,(R (R Z7404 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z605,Z4803,Z605,Z605⟩,⟨(R u60 Z1431 60),Z5432,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2306 45),Z6594,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3579,Z7498,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3616,Z7519,(R u1 Z8 1)⟩,⟨(R Z613 u80 80),(R Z4809 u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1441,(R (R Z5441 u62 62) u126 126),Z1441,Z1441⟩,⟨(R u109 Z2322 109),Z6654,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z160,Z3864,Z7724,Z160⟩,⟨Z960,Z4966,Z960,Z960⟩,⟨(R Z1654 u88 88),(R Z5610 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2553 113),Z6842,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z297,Z4280,Z297,Z297⟩,⟨(R Z1142 u88 88),(R (R Z5113 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1858,(R (R (R Z5864 u62 62) u120 120) u126 126),Z1858,Z1858⟩,⟨(R Z2810 u39 39),Z7097,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z506,(R (R (R Z4666 u62 62) u106 106) u126 126),Z506,Z506⟩,⟨Z1336,(R (R (R Z5296 u62 62) u106 106) u126 126),Z1336,Z1336⟩,⟨Z2160,Z6266,Z2160,Z2160⟩,⟨Z3323,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3656,Z7554,(R u65 Z34 65)⟩,⟨Z696,(R Z4834 u120 120),Z696,Z696⟩,⟨(R u29 Z1473 29),(R (R Z5479 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),Z6739,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z181,Z4010,Z7751,Z181⟩,⟨Z993,Z5006,Z993,Z993⟩,⟨Z1735,(R (R Z5661 u62 62) u126 126),Z1735,Z1735⟩,⟨(R u49 Z2591 49),(R Z6868 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z332,(R Z4354 u120 120),Z332,Z332⟩,⟨Z1193,(R Z5161 u120 120),Z1193,Z1193⟩,⟨Z1943,(R Z6026 u64 64),Z1943,Z1943⟩,⟨(R u113 Z2934 113),(R Z7157 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z536,Z4739,Z536,Z536⟩,⟨Z1360,Z5329,Z1360,Z1360⟩,⟨Z2225,(R (R Z6330 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3384,(R (R Z7441 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,Z7598,(R u65 Z66 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z4866 u62 62) u126 126),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1503 29),(R (R Z5530 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2497 49),Z6774,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4096 u106 106),(R Z7786 u64 64),(R u65 Z226 65)⟩,⟨Z1009,(R (R Z5045 u62 62) u126 126),Z1009,Z1009⟩,⟨(R u103 Z1796 103),(R (R Z5734 u106 106) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u60 Z2648 60),(R (R Z6939 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4407 u120 120),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1211 24),Z5208,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6094,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u127 Z3043 127),(R (R Z7200 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z558,(R (R Z4766 u62 62) u126 126),Z558,Z558⟩,⟨Z1403,(R Z5369 u120 120),Z1403,Z1403⟩,⟨(R u60 Z2248 60),Z6406,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3463,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3811,(R Z7631 u64 64),(R u1 Z103 1)⟩,⟨Z921,(R Z4930 u106 106),Z921,Z921⟩,⟨(R u29 Z1567 29),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),Z6799,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z277,Z4208,(R Z7832 u64 64),Z277⟩,⟨(R Z1041 u88 88),(R Z5084 u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1839 u40 40),(R (R Z5781 u62 62) u126 126),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2731 u125 125),Z7059,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z465,(R (R Z4546 u62 62) u126 126),Z465,Z465⟩,⟨(R u93 Z1281 93),(R (R Z5245 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z2071 104),(R (R Z6174 u16 16) u80 80),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z581,Z4787,Z581,Z581⟩,⟨(R u60 Z1420 60),(R Z5408 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2275,Z6542,Z2275,Z2275⟩,⟨Z3546,(R (R Z7484 u16 16) u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7532,(R u65 Z21 65)⟩,⟨(R Z617 u80 80),Z4815,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1447,(R (R Z5452 u62 62) u126 126),Z1447,Z1447⟩,⟨Z2329,Z6674,Z2329,Z2329⟩⟩,⟨⟨Z165,Z3881,(R Z7731 u64 64),Z165⟩,⟨Z970,Z4973,Z970,Z970⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5633 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z6847 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z303,(R (R Z4306 u62 62) u126 126),Z303,Z303⟩,⟨Z1146,(R Z5123 u120 120),Z1146,Z1146⟩,⟨(R u104 Z1862 104),(R (R Z5970 u16 16) u80 80),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u127 Z2831 127),(R Z7106 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4688 u62 62) u126 126),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1347,(R (R Z5305 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2198,(R (R Z6294 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3339,(R (R Z7417 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R Z7563 u64 64),(R u1 Z38 1)⟩,⟨(R Z719 u80 80),(R Z4842 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z5492 u62 62) u106 106) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6744,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z185,(R Z4034 u120 120),Z7760,Z185⟩,⟨Z997,(R Z5014 u106 106),Z997,Z997⟩,⟨(R Z1759 u106 106),(R (R (R Z5691 u62 62) u106 106) u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2605 113),(R Z6877 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4364 u62 62) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1198 u88 88),(R (R (R Z5176 u62 62) u106 106) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z1951 104),(R (R Z6042 u16 16) u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u60 Z2962 60),(R Z7171 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z543,Z4746,Z543,Z543⟩,⟨Z1382,(R (R Z5338 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2235,(R (R Z6342 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3424,(R (R Z7446 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,Z7612,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4884 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1527 93),Z5537,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z4126,(R Z7795 u64 64),Z247⟩,⟨Z1023,Z5058,Z1023,Z1023⟩,⟨Z1815,(R (R Z5741 u62 62) u126 126),Z1815,Z1815⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6944 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u104 Z386 104),Z4432,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u24 Z1215 24),Z5213,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6114,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u60 Z3055 60),Z7260,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z562,Z4771,Z562,Z562⟩,⟨Z1408,Z5377,Z1408,Z1408⟩,⟨(R u60 Z2252 60),Z6426,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3489,(R (R Z7471 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,Z7698,(R u65 Z117 65)⟩,⟨Z926,Z4942,Z926,Z926⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z5582 u62 62) u120 120) u126 126),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2524 49),(R Z6805 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z284,(R Z4228 u106 106),(R Z7841 u64 64),Z284⟩,⟨(R u93 Z1082 93),Z5090,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1846,(R Z5803 u120 120),Z1846,Z1846⟩,⟨(R Z2756 u62 62),(R (R Z7071 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z475,Z4568,Z475,Z475⟩,⟨(R u93 Z1293 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z6194,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z3255 127),Z7379,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z591 u16 16),Z4794,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1424,Z5420,Z1424,Z1424⟩,⟨(R (R Z2291 u106 106) u124 124),Z6558,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3566,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7537,(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4820,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1456,Z5459,Z1456,Z1456⟩,⟨(R u45 Z2334 45),(R Z6698 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z173,Z3984,Z7736,Z173⟩,⟨Z984,Z4980,Z984,Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5641 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z6852,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z321,Z4318,Z321,Z321⟩,⟨(R u24 Z1155 24),Z5139,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5990,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u24 Z2844 24),(R Z7136 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z518,(R (R (R Z4714 u62 62) u120 120) u126 126),Z518,Z518⟩,⟨Z1352,Z5316,Z1352,Z1352⟩,⟨Z2211,(R (R Z6310 u16 16) u80 80),Z2211,Z2211⟩,⟨Z3353,(R (R Z7421 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,Z7583,(R u1 Z42 1)⟩,⟨Z724,Z4849,Z724,Z724⟩,⟨(R u93 Z1491 93),(R (R (R Z5504 u62 62) u120 120) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z6749 u16 16) u80 80),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z189,(R (R Z4043 u62 62) u126 126),(R Z7767 u64 64),Z189⟩,⟨(R u24 Z1001 24),Z5023,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1763 u106 106),(R (R Z5700 u62 62) u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2615 113),(R Z6882 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z343,Z4378,Z343,Z343⟩,⟨(R u24 Z1203 24),Z5193,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 Z1963 104),Z6058,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7191 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z547,Z4752,Z547,Z547⟩,⟨Z1389,(R (R Z5350 u62 62) u126 126),Z1389,Z1389⟩,⟨(R Z2240 u111 111),Z6362,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3437,(R (R Z7450 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,Z7616,(R u1 Z89 1)⟩,⟨Z883,(R Z4894 u120 120),Z883,Z883⟩,⟨(R u93 Z1532 93),Z5546,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z262,Z4133,(R Z7822 u64 64),Z262⟩,⟨Z1030,(R Z5066 u106 106),Z1030,Z1030⟩,⟨Z1822,(R Z5754 u106 106),Z1822,Z1822⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6970 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4464 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1219 24),Z5223,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6134,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u60 Z3062 60),(R (R Z7293 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z567,Z4775,Z567,Z567⟩,⟨Z1412,(R (R Z5388 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u60 Z2256 60),(R Z6446 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3496,(R (R Z7475 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,Z7714,(R u65 Z127 65)⟩,⟨Z932,(R (R Z4950 u62 62) u126 126),Z932,Z932⟩,⟨(R u93 Z1593 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),Z6813,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z289,Z4254,(R Z7850 u64 64),Z289⟩,⟨(R u24 Z1107 24),Z5096,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 Z1850 104),(R Z5838 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7077 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z483,(R Z4595 u106 106),Z483,Z483⟩,⟨Z1321,Z5262,Z1321,Z1321⟩,⟨(R Z2133 u106 106),Z6214,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7398 u16 16) u80 80),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z599,Z4800,Z599,Z599⟩,⟨(R u60 Z1428 60),Z5426,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2297 45),Z6582,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3574,Z7494,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,Z7549,(R u65 Z29 65)⟩,⟨(R Z692 u16 16),Z4826,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1464 u124 124),(R Z5469 u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2359 109),Z6732,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z177,Z3992,(R Z7740 u64 64),Z177⟩,⟨Z989,Z4991,Z989,Z989⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5653,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z6863,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z328,Z4333,Z328,Z328⟩,⟨Z1186,(R (R Z5146 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6010,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2921 113),(R Z7144 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z525,Z4735,Z525,Z525⟩,⟨Z1356,Z5322,Z1356,Z1356⟩,⟨Z2218,(R (R Z6322 u16 16) u80 80),Z2218,Z2218⟩,⟨Z3373,(R (R Z7437 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,Z7592,(R u65 Z62 65)⟩,⟨(R Z748 u16 16),(R (R Z4857 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5517 u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6759,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z193,Z4068,Z7779,Z193⟩,⟨Z1005,(R (R Z5038 u106 106) u120 120),Z1005,Z1005⟩,⟨(R Z1787 u39 39),(R Z5718 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u60 Z2633 60),Z6927,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z347,Z4388,Z347,Z347⟩,⟨(R u24 Z1207 24),(R Z5201 u106 106),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1969,Z6078,Z1969,Z1969⟩,⟨(R u60 Z3009 60),(R (R Z7196 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z554,Z4756,Z554,Z554⟩,⟨Z1396,(R (R Z5361 u62 62) u126 126),Z1396,Z1396⟩,⟨Z2244,Z6382,Z2244,Z2244⟩,⟨Z3455,(R (R Z7455 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3794,(R Z7622 u64 64),(R u1 Z99 1)⟩,⟨Z906,Z4911,Z906,Z906⟩,⟨(R u29 Z1555 29),(R Z5555 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z268,(R (R Z4183 u62 62) u126 126),Z7828,Z268⟩,⟨(R Z1037 u88 88),Z5073,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1832,(R (R Z5770 u106 106) u120 120),Z1832,Z1832⟩,⟨(R u113 Z2708 113),(R Z7033 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4507 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u24 Z1224 24),(R (R Z5233 u62 62) u126 126),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6154,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u60 Z3072 60),(R (R Z7298 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z574,(R (R Z4782 u62 62) u126 126),Z574,Z574⟩,⟨Z1416,(R (R (R Z5401 u62 62) u106 106) u126 126),Z1416,Z1416⟩,⟨Z2260,Z6518,Z2260,Z2260⟩,⟨Z3503,(R (R Z7479 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z139,Z3859,Z7718,Z139⟩,⟨Z941,Z4957,Z941,Z941⟩,⟨(R (R Z1629 u16 16) u64 64),Z5602,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),Z6836,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z293,Z4265,Z293,Z293⟩,⟨Z1127,Z5104,Z1127,Z1127⟩,⟨Z1854,(R (R (R Z5845 u62 62) u106 106) u126 126),Z1854,Z1854⟩,⟨(R Z2785 u126 126),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z496,(R (R Z4616 u62 62) u126 126),Z496,Z496⟩,⟨Z1329,(R (R Z5275 u62 62) u126 126),Z1329,Z1329⟩,⟨Z2156,Z6238,Z2156,Z2156⟩,⟨Z3318,(R (R Z7405 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z606,Z4804,Z606,Z606⟩,⟨(R u60 Z1432 60),Z5434,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2312 45),(R Z6598 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3582,(R Z7500 u64 64),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R Z7521 u64 64),(R u1 Z18 1)⟩,⟨(R Z614 u80 80),(R (R Z4811 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1442,Z5443,Z1442,Z1442⟩,⟨(R u109 Z2324 109),Z6658,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z162,Z3866,(R Z7726 u64 64),Z162⟩,⟨Z967,Z4967,Z967,Z967⟩,⟨(R Z1655 u80 80),(R Z5613 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2554 113),Z6843,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z298,(R Z4288 u106 106),Z298,Z298⟩,⟨(R Z1143 u88 88),Z5116,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1859,Z5954,Z1859,Z1859⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7098,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R (R Z4667 u62 62) u106 106) u126 126),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1341,Z5298,Z1341,Z1341⟩,⟨Z2162,Z6270,Z2162,Z2162⟩,⟨Z3325,(R (R Z7412 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3672,(R Z7556 u64 64),Z35⟩,⟨Z714,(R (R Z4836 u62 62) u126 126),Z714,Z714⟩,⟨(R u29 Z1476 29),(R Z5488 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2395 45),Z6741,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z182,Z4012,(R Z7753 u64 64),Z182⟩,⟨(R u24 Z994 24),Z5007,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1736,(R (R Z5670 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z6871,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4356 u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1195 u88 88),(R (R Z5163 u62 62) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1944,Z6030,Z1944,Z1944⟩,⟨(R u113 Z2939 113),Z7164,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z539,Z4740,Z539,Z539⟩,⟨Z1368,Z5330,Z1368,Z1368⟩,⟨Z2229,(R (R Z6331 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3385,(R (R Z7442 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,Z7600,(R u65 Z67 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R Z4869 u106 106),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1505 29),Z5532,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2498 49),Z6775,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4114 u62 62) u126 126),Z7788,(R u65 Z227 65)⟩,⟨Z1017,(R Z5047 u120 120),Z1017,Z1017⟩,⟨Z1800,(R (R (R Z5736 u62 62) u106 106) u126 126),Z1800,Z1800⟩,⟨Z2651,(R (R Z6940 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u24 Z365 24),(R Z4408 u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1212 24),Z5209,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6102,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u127 Z3044 127),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z559,Z4768,Z559,Z559⟩,⟨Z1404,(R (R Z5371 u62 62) u126 126),Z1404,Z1404⟩,⟨Z2249,Z6410,Z2249,Z2249⟩,⟨Z3465,(R (R Z7468 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,Z7688,(R u1 Z104 1)⟩,⟨Z922,Z4932,Z922,Z922⟩,⟨(R u93 Z1580 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),Z6801,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z281,Z4212,Z7834,Z281⟩,⟨(R u93 Z1070 93),(R (R Z5086 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1840 u40 40),(R (R (R Z5784 u62 62) u120 120) u126 126),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2734,(R Z7067 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z466,(R (R Z4547 u62 62) u126 126),Z466,Z466⟩,⟨(R u93 Z1286 93),Z5249,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2074 104),Z6178,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3242 127),Z7346,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z585,Z4788,Z585,Z585⟩,⟨Z1421,(R (R Z5410 u62 62) u126 126),Z1421,Z1421⟩,⟨Z2277,Z6546,Z2277,Z2277⟩,⟨Z3547,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7534,(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4816,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1450,Z5455,Z1450,Z1450⟩,⟨(R u45 Z2330 45),Z6678,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z166,Z3922,(R Z7732 u64 64),Z166⟩,⟨Z972,(R Z4975 u120 120),Z972,Z972⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5634 u106 106) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),Z6849,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z308,(R (R Z4308 u62 62) u126 126),Z308,Z308⟩,⟨(R Z1147 u88 88),(R (R Z5125 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1863 104),Z5974,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u103 Z2832 103),Z7121,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4702 u62 62) u126 126),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1348,(R (R (R Z5308 u62 62) u120 120) u126 126),Z1348,Z1348⟩,⟨Z2199,(R (R Z6295 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3341,(R (R Z7418 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R Z7565 u64 64),(R u1 Z39 1)⟩,⟨(R Z720 u80 80),Z4844,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6745,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z186,(R Z4036 u120 120),(R Z7762 u64 64),Z186⟩,⟨Z998,Z5016,Z998,Z998⟩,⟨(R Z1760 u106 106),Z5693,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2612 113),Z6878,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z340,Z4369,Z340,Z340⟩,⟨(R Z1199 u88 88),(R (R Z5181 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z1953 104),(R (R Z6043 u16 16) u80 80),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7172 u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z544,(R Z4747 u120 120),Z544,Z544⟩,⟨Z1383,Z5342,Z1383,Z1383⟩,⟨(R Z2236 u111 111),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3427,(R (R Z7447 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,Z7613,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4885 u106 106) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5538 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z255,Z4128,(R Z7796 u64 64),Z255⟩,⟨Z1024,Z5059,Z1024,Z1024⟩,⟨Z1818,(R Z5743 u120 120),Z1818,Z1818⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4461 u62 62) u126 126),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u24 Z1216 24),(R Z5215 u106 106),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u103 Z2016 103),Z6118,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u60 Z3056 60),Z7275,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z563,Z4772,Z563,Z563⟩,⟨Z1409,(R Z5378 u120 120),Z1409,Z1409⟩,⟨Z2253,Z6430,Z2253,Z2253⟩,⟨Z3491,(R (R Z7472 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R Z7704 u64 64),(R u65 Z118 65)⟩,⟨Z927,(R Z4945 u106 106),Z927,Z927⟩,⟨(R u93 Z1590 93),Z5587,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z6808,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z285,(R Z4240 u120 120),(R Z7842 u64 64),Z285⟩,⟨(R u93 Z1083 93),Z5091,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,(R (R Z5805 u62 62) u126 126),Z1847,Z1847⟩,⟨Z2757,(R (R Z7072 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z476,(R Z4576 u120 120),Z476,Z476⟩,⟨(R u93 Z1299 93),Z5258,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2095 45),Z6198,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7380,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z593,(R Z4795 u120 120),Z593,Z593⟩,⟨Z1425,Z5421,Z1425,Z1425⟩,⟨(R (R Z2292 u106 106) u124 124),Z6562,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3569,Z7490,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R Z7538 u64 64),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4821,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1461 u124 124),(R Z5460 u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2336 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z174,Z3986,Z7737,Z174⟩,⟨Z985,Z4981,Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5643 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z6853,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z322 u39 39),Z4319,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u24 Z1157 24),(R Z5141 u106 106),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u109 Z1905 109),Z5994,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u24 Z2847 24),Z7138,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z519,(R (R (R Z4715 u62 62) u120 120) u126 126),Z519,Z519⟩,⟨Z1353,Z5317,Z1353,Z1353⟩,⟨Z2212,(R (R Z6311 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3357,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R Z7587 u64 64),(R u1 Z43 1)⟩,⟨(R Z745 u16 16),(R Z4852 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1493 93),Z5510,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u104 Z2472 104),Z6750,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z190,(R (R Z4044 u62 62) u126 126),Z7776,Z190⟩,⟨(R u24 Z1002 24),(R (R Z5027 u62 62) u126 126),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1765,(R (R (R Z5703 u62 62) u120 120) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4380,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1204 24),Z5194,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u104 Z1964 104),Z6062,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7192 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z548,Z4753,Z548,Z548⟩,⟨Z1390,Z5354,Z1390,Z1390⟩,⟨(R Z2241 u111 111),Z6366,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3451,(R (R Z7451 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R Z7617 u64 64),(R u1 Z90 1)⟩,⟨Z894,(R (R Z4896 u62 62) u126 126),Z894,Z894⟩,⟨(R u93 Z1534 93),(R Z5547 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z263,Z4136,Z7823,Z263⟩,⟨Z1031,Z5067,Z1031,Z1031⟩,⟨Z1826,(R Z5757 u120 120),Z1826,Z1826⟩,⟨(R (R Z2680 u120 120) u124 124),Z6987,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4472,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1220 24),Z5225,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6142,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u60 Z3066 60),(R (R Z7294 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z568,(R Z4777 u106 106),Z568,Z568⟩,⟨Z1413,(R Z5397 u106 106),Z1413,Z1413⟩,⟨Z2257,Z6494,Z2257,Z2257⟩,⟨Z3498,(R (R Z7476 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,Z7715,(R u65 Z128 65)⟩,⟨Z933,Z4952,Z933,Z933⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5598,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2530 49),Z6815,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z290,Z4256,(R Z7851 u64 64),Z290⟩,⟨(R u24 Z1108 24),(R Z5098 u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 Z1851 104),(R (R Z5839 u106 106) u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7078 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z486,(R Z4596 u106 106),Z486,Z486⟩,⟨Z1322,(R Z5264 u120 120),Z1322,Z1322⟩,⟨Z2150,Z6218,Z2150,Z2150⟩,⟨(R u127 Z3300 127),(R (R Z7400 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z600,Z4801,Z600,Z600⟩,⟨(R u60 Z1429 60),(R Z5427 u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2298 45),Z6586,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3575,Z7495,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3651,Z7550,(R u65 Z30 65)⟩,⟨(R Z693 u16 16),Z4827,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1468 29),(R Z5474 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2364 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z178,Z3994,Z7748,Z178⟩,⟨(R u24 Z990 24),Z4997,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1712,Z5657,Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z6864,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z329,Z4334,Z329,Z329⟩,⟨Z1187,(R Z5150 u106 106),Z1187,Z1187⟩,⟨Z1924,Z6014,Z1924,Z1924⟩,⟨(R u113 Z2927 113),Z7154,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z529,Z4736,Z529,Z529⟩,⟨Z1357,(R Z5323 u120 120),Z1357,Z1357⟩,⟨Z2219,(R (R Z6323 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3375,(R (R Z7438 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,Z7593,(R u65 Z63 65)⟩,⟨Z750,(R Z4861 u106 106),Z750,Z750⟩,⟨Z1500,(R (R Z5519 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u49 Z2490 49),Z6760,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z194,Z4080,Z7780,Z194⟩,⟨(R u24 Z1006 24),(R (R (R Z5040 u62 62) u106 106) u126 126),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1788 u39 39),(R (R Z5723 u62 62) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u60 Z2645 60),(R (R Z6932 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z353,Z4400,Z353,Z353⟩,⟨(R u24 Z1208 24),Z5203,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1970,Z6082,Z1970,Z1970⟩,⟨(R u127 Z3037 127),(R (R Z7197 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z555,Z4757,Z555,Z555⟩,⟨Z1400,(R Z5366 u106 106),Z1400,Z1400⟩,⟨(R u60 Z2245 60),Z6386,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3458,(R (R Z7457 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,Z7623,(R u1 Z100 1)⟩,⟨Z907,Z4916,Z907,Z907⟩,⟨(R u29 Z1556 29),(R (R Z5557 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2516 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z270,(R (R Z4184 u62 62) u126 126),(R Z7829 u64 64),Z270⟩,⟨(R Z1038 u88 88),Z5077,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1833,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2713 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,(R (R Z4508 u62 62) u126 126),Z455,Z455⟩,⟨(R u24 Z1226 24),Z5236,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6158,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7300 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z575,Z4784,Z575,Z575⟩,⟨(R u60 Z1417 60),Z5403,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2261 60),Z6522,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3505,(R (R Z7480 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z7720,Z141⟩,⟨Z957,Z4961,Z957,Z957⟩,⟨Z1639,Z5603,Z1639,Z1639⟩,⟨(R u113 Z2550 113),(R Z6838 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z294,Z4272,Z294,Z294⟩,⟨Z1131,Z5105,Z1131,Z1131⟩,⟨(R u104 Z1855 104),(R (R (R (R Z5848 u62 62) u106 106) u120 120) u126 126),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2786 u120 120) u126 126),Z7085,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z497,(R Z4651 u106 106),Z497,Z497⟩,⟨Z1330,Z5279,Z1330,Z1330⟩,⟨Z2157,Z6242,Z2157,Z2157⟩,⟨Z3319,(R (R Z7406 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z607,(R Z4806 u106 106),Z607,Z607⟩,⟨(R u60 Z1433 60),(R Z5436 u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2314 109),Z6630,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3613,Z7515,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36115 ok36115)
