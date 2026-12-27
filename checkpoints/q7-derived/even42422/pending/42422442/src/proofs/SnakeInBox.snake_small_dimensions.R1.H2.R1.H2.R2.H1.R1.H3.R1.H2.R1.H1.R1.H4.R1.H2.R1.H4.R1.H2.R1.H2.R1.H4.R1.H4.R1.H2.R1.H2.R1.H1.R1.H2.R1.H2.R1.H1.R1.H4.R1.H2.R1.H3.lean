import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s25658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95668787241006) (lf 57349) (lf 57349)) (node (lf 128104447402121) (lf 7527055302971760164908) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854107422429315212) (lf 792710503452639244) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329169461) (lf 1153049061244076102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13490004103) (lf 12886237248) (lf 13490004103) (lf 13490004103)) (node (lf 105564995961004) (lf 7896026217641687826484) (lf 105564995961004) (lf 105564995961004)) (node (lf 12618104422856248672278) (lf 882786895388737556) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178761)) (node (node (lf 10035244966473235529736) (lf 864783497901375516) (lf 10035244966473235529736) (lf 10035244966473235529736)) (node (lf 11585104751532353863706) (lf 116561118134336) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1843423) (lf 1098986069003108384) (lf 1843423) (lf 1843423)) (lf 3506497)) (node (node (lf 18144022421519) (lf 8264952079822667284510) (lf 18144022421519) (lf 18144022421519)) (node (lf 44535120453701) (lf 828737101985218568) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 7674674293757002055728) (lf 7047274535) (lf 7047274535)) (lf 3252619))) (node (node (node (lf 1597587) (lf 918841537910636588) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034107016) (lf 8264961094718503436332) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 53331750412365) (lf 1153018271025725452) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577781975) (lf 1153051262549065832) (lf 16577781975) (lf 16577781975))) (node (node (lf 5167751181) (lf 963882476215304259) (lf 5167751181) (lf 5167751181)) (node (lf 16443187381) (lf 8265060178308352278580) (lf 16443187381) (lf 16443187381)) (node (lf 15101239497) (lf 936831191234117654) (lf 15101239497) (lf 15101239497)) (lf 3326231)) (node (node (lf 14295408787) (lf 7084360458003596869660) (lf 14295408787) (lf 14295408787)) (node (lf 4228309023) (lf 13690847308) (lf 4228309023) (lf 4228309023)) (node (lf 17248821469) (lf 1099005860212703264) (lf 17248821469) (lf 17248821469)) (lf 3391821)) (node (node (lf 4362346525) (lf 112160789856286) (lf 4362346525) (lf 4362346525)) (node (lf 128107132035271) (lf 1153012773199069192) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1153035865627951152) (lf 1908841) (lf 1908841)) (lf 3383707))) (node (node (node (lf 13221568645) (lf 864790088998453300) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577765) (lf 116559775957036) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329734856) (lf 7674521152677973508110) (lf 123159329734856) (lf 123159329734856)) (lf 1711436586065690716)) (node (node (lf 5301985295) (lf 138546787237955) (lf 5301985295) (lf 5301985295)) (node (lf 93694038668630720082395158) (lf 8265006136212335362102) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728715) (lf 891802890870751264) (lf 1728715) (lf 1728715)) (lf 3309861)) (node (node (lf 10256777044238822162438) (lf 8265006121918684200988) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 680003) (lf 123159530176596) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 8560081973902582349860) (lf 1892547) (lf 1892547)) (lf 3539287)) (node (node (lf 125905692598437) (lf 1135001675372658732) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663051) (lf 7674728314962298044424) (lf 1663051) (lf 1663051)) (node (lf 59930162339885) (lf 8707800052675719594040) (lf 59930162339885) (lf 59930162339885)) (lf 954870333855924252))) (node (node (node (lf 4764917767) (lf 954863187500105782) (lf 4764917767) (lf 4764917767)) (node (lf 131403519221903) (lf 105564793733166) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443416787) (lf 7674638246268285353998) (lf 16443416787) (lf 16443416787)) (lf 17249050817)) (node (node (lf 2214715401) (lf 1135024762163740739) (lf 2214715401) (lf 2214715401)) (node (lf 4362543157) (lf 900825483825446976) (lf 4362543157) (lf 4362543157)) (node (lf 15101304989) (lf 1098975073886666784) (lf 15101304989) (lf 15101304989)) (lf 3359031)) (node (node (lf 1220745) (lf 123155772080156) (lf 1220745) (lf 1220745)) (node (lf 8412634141899923931268) (lf 630578716770140168) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 7305703377987562766374) (lf 7852564517) (lf 7852564517)) (lf 3195235)) (node (node (lf 127005338443943) (lf 109962437705800) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827939109294114897932) (lf 9076734907762302648328) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 9002947964452679057476) (lf 16040911023) (lf 16040911023)) (lf 878307491057238046)))) (node (node (node (node (lf 1138821) (lf 109962437656643) (lf 1138821) (lf 1138821)) (node (lf 101716168319113) (lf 95669054717996) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028331806735) (lf 936825693675978764) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135041812513980596) (lf 1153056757825585222) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 900812293645844612) (lf 1135012670153392192) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7717953587) (lf 7379562419573154644020) (lf 7717953587) (lf 7717953587)) (node (lf 14430134423) (lf 1098959680723746836) (lf 14430134423) (lf 14430134423)) (lf 3358987)) (node (node (lf 1543675923) (lf 6420241642551826022428) (lf 1543675923) (lf 1543675923)) (node (lf 2072769) (lf 123158187999296) (lf 2072769) (lf 2072769)) (node (lf 1826975) (lf 1044943972181000224) (lf 1826975) (lf 1826975)) (lf 3195205)) (node (node (lf 86441664369572064459407374) (lf 7379517371482252951582) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 44535120453641) (lf 1044909887320227848) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 8560172052492199690288) (lf 7986798631) (lf 7986798631)) (lf 3424633))) (node (node (node (lf 1409359877) (lf 1008900880973979692) (lf 1409359877) (lf 1409359877)) (node (lf 3154468875) (lf 7896071249239915102252) (lf 3154468875) (lf 3154468875)) (node (lf 6510223439) (lf 8707754992490189996044) (lf 6510223439) (lf 6510223439)) (node (lf 7986913385) (lf 1153056760375722092) (lf 7986913385) (lf 7986913385))) (node (node (lf 112711552966797) (lf 13690830915) (lf 112711552966797) (lf 112711552966797)) (node (lf 16443154597) (lf 7896161325630509187124) (lf 16443154597) (lf 16443154597)) (node (lf 123159665344712) (lf 7305703369191469744150) (lf 123159665344712) (lf 123159665344712)) (lf 3473693)) (node (node (lf 14295474325) (lf 8264952078723155656732) (lf 14295474325) (lf 14295474325)) (node (lf 11806208975238511067168) (lf 8265105227498765598796) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 843877) (lf 1108015258624950304) (lf 843877) (lf 843877)) (lf 3359055)) (node (node (lf 303139) (lf 1134993975838097438) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 7674638242969750470664) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541542568) (lf 9076897059339120836656) (lf 128108541542568) (lf 128108541542568)) (lf 878296495806578716))) (node (node (node (lf 11074183301) (lf 954862082686738484) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 123156845821996) (lf 130303739076749) (lf 130303739076749)) (node (lf 7718232147) (lf 891790796242812942) (lf 7718232147) (lf 7718232147)) (lf 16980549869)) (node (node (lf 96217938911371) (lf 1008922871206674499) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669479) (lf 7822338321638029361206) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 1107975676205760544) (lf 6510321741) (lf 6510321741)) (lf 3260711)) (node (node (lf 10671546503) (lf 8265042150715703230492) (lf 10671546503) (lf 10671546503)) (node (lf 1728707) (lf 138553498501216) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 7674674287159932289060) (lf 1925283) (lf 1925283)) (lf 3473755)) (node (node (lf 6641602578041397330052) (lf 864790095776448564) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15772262603) (lf 9076680864566774104072) (lf 15772262603) (lf 15772262603)) (node (lf 110016824868412175078228012) (lf 1153035866164822072) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 1008913529384468508))) (node (node (node (lf 11208302727) (lf 12214362166) (lf 11208302727) (lf 11208302727)) (node (lf 1071953480082833550) (lf 963865983540903982) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832803989) (lf 7674674275065304383502) (lf 14832803989) (lf 14832803989)) (lf 3187075)) (node (node (lf 5436088335) (lf 15033983072) (lf 5436088335) (lf 5436088335)) (node (lf 106115288719529) (lf 918839882334961728) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353229) (lf 891813885987192864) (lf 16980353229) (lf 16980353229)) (lf 3178809)) (node (node (lf 237595) (lf 1134999475678314526) (lf 237595) (lf 237595)) (node (lf 47834058006599) (lf 8707493781512778776584) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 7674674288259443916838) (lf 15638241477) (lf 15638241477)) (lf 3211625)) (node (node (lf 8486285992611741450374) (lf 13691584588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 9076842994153359736840) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395719213236274) (lf 1153049061109858372) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 954852741804097566)))) (node (node (node (node (lf 1138823) (lf 783720904101576748) (lf 1138823) (lf 1138823)) (node (lf 128105521225897) (lf 7822230229749414133804) (lf 128105521225897) (lf 128105521225897)) (node (lf 100949364644900102929465414) (lf 1107962482066194444) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135041811574325428) (lf 1153049061915164752) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 9597722763) (lf 109964249645128) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 105565196386356) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650839) (lf 7674638249566820237332) (lf 16577650839) (lf 16577650839)) (lf 3457297)) (node (node (lf 115458788458643) (lf 8264916049926136627228) (lf 115458788458643) (lf 115458788458643)) (node (lf 1417373) (lf 13422411848) (lf 1417373) (lf 1417373)) (node (lf 1585320401457348640) (lf 140750776483872) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3342661)) (node (node (lf 14899470478) (lf 7822284265248361283614) (lf 14899470478) (lf 14899470478)) (node (lf 57729259970569) (lf 140746615422984) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 8560181059691454447664) (lf 15638257863) (lf 15638257863)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 1135001672419401772) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 8265042159511796252716) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223433) (lf 8781587004781436207116) (lf 6510223433) (lf 6510223433)) (lf 206716105818168)) (node (node (lf 918828892453707914) (lf 116561319460942) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1499191) (lf 8265105214304626065460) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 7674728322658879438870) (lf 761883) (lf 761883)) (lf 3408159)) (node (node (lf 117110136283269) (lf 7896026204447548293148) (lf 117110136283269) (lf 117110136283269)) (node (lf 1441187618644951072) (lf 14227767374) (lf 1441187618644951072) (lf 1441187618644951072)) (node (lf 106994141370981130044981282) (lf 1108019656671526944) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391829)) (node (node (lf 1351843) (lf 117658348077086) (lf 1351843) (lf 1351843)) (node (lf 15638012101) (lf 7231952413996934955016) (lf 15638012101) (lf 15638012101)) (node (lf 128108407095464) (lf 8560172056890246201400) (lf 128108407095464) (lf 128108407095464)) (lf 864780749122306076))) (node (node (node (lf 1006706695) (lf 1008905279020490804) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060967) (lf 8264952088618760306734) (lf 61026184060967) (lf 61026184060967)) (node (lf 8929188018558074372242) (lf 1098956382188863502) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17248936159)) (node (node (lf 95667109314694) (lf 14228676692) (lf 95667109314694) (lf 95667109314694)) (node (lf 135252279746726) (lf 116560447045686) (lf 135252279746726) (lf 135252279746726)) (node (lf 8389369941) (lf 936839987327189024) (lf 8389369941) (lf 8389369941)) (lf 3457325)) (node (node (lf 118208171532435) (lf 954848888547295260) (lf 118208171532435) (lf 118208171532435)) (node (lf 97926681115941660810297348) (lf 96765278027808) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 8560226089090658467876) (lf 1876069) (lf 1876069)) (lf 3375457)) (node (node (lf 1368103) (lf 12080971828) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 8707754990291166740488) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930401964) (lf 8560181070686570725444) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 1135014318951071772))) (node (node (node (lf 13355835527) (lf 918841539252813888) (lf 13355835527) (lf 13355835527)) (node (lf 3288719405) (lf 116559910174766) (lf 3288719405) (lf 3288719405)) (node (lf 134704470204565) (lf 1153030365788028942) (lf 134704470204565) (lf 134704470204565)) (lf 3293443)) (node (node (lf 5435924489) (lf 16912449603) (lf 5435924489) (lf 5435924489)) (node (lf 12416622761) (lf 9298077853035035983936) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 1071957873766367264) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 18143888187405) (lf 7084333437505344225310) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821732469624815622) (lf 6051171642093026263048) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 1153030367398641702) (lf 15906676901) (lf 15906676901)) (lf 3178861)) (node (node (lf 101716168335525) (lf 14228455508) (lf 101716168335525) (lf 101716168335525)) (node (lf 130306960662733) (lf 1153051256106614792) (lf 130306960662733) (lf 130306960662733)) (node (lf 2007157) (lf 8707800060372300988486) (lf 2007157) (lf 2007157)) (lf 1008895937332641822)))) (node (node (node (node (lf 1204363) (lf 878301994438541356) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123428) (lf 9297969755648862617644) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644900102929432590) (lf 7674593209172499939340) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986667575) (lf 1153051260938453072) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946263563) (lf 1135017065582231619) (lf 1946263563) (lf 1946263563)) (node (lf 64324987297813) (lf 109963242962996) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430150857) (lf 9076861015148939018260) (lf 14430150857) (lf 14430150857)) (lf 3293461)) (node (node (lf 46732801187861) (lf 8264925057125391384604) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592311) (lf 117661166649416) (lf 4362592311) (lf 4362592311)) (node (lf 15101321425) (lf 1107999865461932064) (lf 15101321425) (lf 15101321425)) (lf 3260743)) (node (node (lf 53328528793629) (lf 9298023791147809767454) (lf 53328528793629) (lf 53328528793629)) (node (lf 13490512069) (lf 7674584199774221926408) (lf 13490512069) (lf 13490512069)) (node (lf 16040911015) (lf 8707800048277673082928) (lf 16040911015) (lf 16040911015)) (lf 3441021))) (node (node (node (lf 4630814725) (lf 1008901984982138926) (lf 4630814725) (lf 4630814725)) (node (lf 11068262641749675245580) (lf 954857684640317484) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123159329734856) (lf 9003074034455920082956) (lf 123159329734856) (lf 123159329734856)) (lf 2072701)) (node (node (lf 5301723147) (lf 123151745400899) (lf 5301723147) (lf 5301723147)) (node (lf 65424767508503) (lf 138550545711156) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 9076861016248450646038) (lf 1827037) (lf 1827037)) (lf 3178789)) (node (node (lf 47830836371463) (lf 7379562406379015110684) (lf 47830836371463) (lf 47830836371463)) (node (lf 140750441873584) (lf 15033172046) (lf 140750441873584) (lf 140750441873584)) (node (lf 1876163) (lf 6789194542823244169252) (lf 1876163) (lf 1876163)) (lf 3408215)) (node (node (lf 10773348923200854310916) (lf 819749701456150572) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027399305) (lf 8707691939896383438856) (lf 14027399305) (lf 14027399305)) (node (lf 16040943819) (lf 8707755016679445807160) (lf 16040943819) (lf 16040943819)) (lf 918841536836894748))) (node (node (node (lf 1543626759) (lf 1135006073083625524) (lf 1543626759) (lf 1543626759)) (node (lf 91276186993368266130636814) (lf 8264961095818015064110) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12544308438262509879364) (lf 7231862345302922264590) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17181884638)) (node (node (lf 1006739465) (lf 1135023667417153620) (lf 1006739465) (lf 1006739465)) (node (lf 1515577) (lf 123157516910646) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 882802288551657504) (lf 8389369885) (lf 8389369885)) (lf 3457327)) (node (node (lf 1237141) (lf 116558702215196) (lf 1237141) (lf 1237141)) (node (lf 125908377247941) (lf 135247849324571) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 9076734923155465437220) (lf 7047258149) (lf 7047258149)) (lf 3490145)) (node (node (lf 10847144907794593103878) (lf 1008906383364194358) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344237589254090412032012) (lf 8560226073697495678984) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 61030076637231) (lf 1153030369411907652) (lf 61030076637231) (lf 61030076637231)) (lf 783715955963707422))) (node (node (node (lf 1122313) (lf 963875884313002048) (lf 1122313) (lf 1122313)) (node (lf 106114751783081) (lf 123156980039726) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232641372183) (lf 9076861011850404134926) (lf 52232641372183) (lf 52232641372183)) (lf 3449251)) (node (node (lf 3288604681) (lf 8264852999531353325596) (lf 3288604681) (lf 3288604681)) (node (lf 516139) (lf 12885540928) (lf 516139) (lf 516139)) (node (lf 6376054863) (lf 891820483057057824) (lf 6376054863) (lf 6376054863)) (lf 3375425)) (node (node (lf 10478164980977407000588) (lf 9297942726354516951070) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1035937878814244998) (lf 7674521149379438624776) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 1153035864956862502) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 97318121824393) (lf 1135030262674980960) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854109071898132676) (lf 666609712812425228) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566549) (lf 1153035867104346182) (lf 8389566549) (lf 8389566549)) (lf 10603749406))))) (node (node (node (node (node (lf 548871) (lf 98967322124340) (lf 548871) (lf 548871)) (node (lf 101716705222821) (lf 783720898397323308) (lf 101716705222821) (lf 101716705222821)) (node (lf 8707854109071898083468) (lf 828739301008474124) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104664576213) (lf 9076861042636729712710) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11342520453) (lf 12885450816) (lf 11342520453) (lf 11342520453)) (node (lf 105564995961000) (lf 8264961099116549947444) (lf 105564995961000) (lf 105564995961000)) (node (lf 12618104419007622332438) (lf 936830091722489876) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211529)) (node (node (lf 10035389090458612383756) (lf 1008898685977493532) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 1581237) (lf 9298113881832055013440) (lf 1581237) (lf 1581237)) (node (lf 15101321375) (lf 1107993268392067104) (lf 15101321375) (lf 15101321375)) (lf 3522881)) (node (node (lf 86441664234464075638292494) (lf 98966650126366) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 57729259987013) (lf 882780298318970888) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 1153022671488221232) (lf 7449927751) (lf 7449927751)) (lf 3277175))) (node (node (node (lf 7158066364012550996100) (lf 94568939372588) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 100067101294636) (lf 3154485291) (lf 3154485291)) (node (lf 5436465229) (lf 7674674273965792755724) (lf 5436465229) (lf 5436465229)) (node (lf 16577781943) (lf 9076870070726705397868) (lf 16577781943) (lf 16577781943))) (node (node (lf 42334217805837) (lf 1008918477656555596) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716973625493) (lf 112162266251316) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843413) (lf 1044917583901622294) (lf 1843413) (lf 1843413)) (lf 3375389)) (node (node (lf 117110136283283) (lf 7527082315773431414812) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243487) (lf 7896161338824648720460) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474257) (lf 1108013059601661984) (lf 141302345474257) (lf 141302345474257)) (lf 3457357)) (node (node (lf 6509830173) (lf 963857187447881758) (lf 6509830173) (lf 6509830173)) (node (lf 114912455614601) (lf 6789194527430081380360) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621353597059760200) (lf 9003074054247129382960) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 734173611149213724))) (node (node (node (lf 10000375941) (lf 918833290969448500) (lf 10000375941) (lf 10000375941)) (node (lf 11879686285) (lf 9298113870836938735660) (lf 11879686285) (lf 11879686285)) (node (lf 1728595) (lf 738668406630514702) (lf 1728595) (lf 1728595)) (lf 141304224719085)) (node (node (lf 43432789794827) (lf 963886879429279828) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104730989123407855654) (lf 105565330604086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122060556353738) (lf 936838887815544864) (lf 122060556353738) (lf 122060556353738)) (lf 3326245)) (node (node (lf 10671546515) (lf 105563585773596) (lf 10671546515) (lf 10671546515)) (node (lf 1614019) (lf 138552693194836) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 9002803831672416895012) (lf 1892515) (lf 1892515)) (lf 3359067)) (node (node (lf 99517145063557) (lf 1008901985317683246) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302231115) (lf 8560172030501967134728) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 8781587028970692018232) (lf 68726792233005) (lf 68726792233005)) (lf 963859940924637212))) (node (node (node (lf 4765048839) (lf 954863182198366262) (lf 4765048839) (lf 4765048839)) (node (lf 131403384938639) (lf 9298023799943902789678) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916693) (lf 9002803819577788989454) (lf 14295916693) (lf 14295916693)) (lf 17248821441)) (node (node (lf 3288457225) (lf 15033172003) (lf 3288457225) (lf 3288457225)) (node (lf 1405158271937331252) (lf 7896107289032050409536) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 14832804045) (lf 1107982273275625504) (lf 14832804045) (lf 14832804045)) (lf 3424567)) (node (node (lf 1515669) (lf 138548935098396) (lf 1515669) (lf 1515669)) (node (lf 8412670170696942895236) (lf 6493884492663606050824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 7674638259462424887334) (lf 6778560549) (lf 6778560549)) (lf 3309923)) (node (node (lf 100616656707719) (lf 954873083440300104) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912724082885) (lf 1153035862943596552) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407344877742) (lf 9076734940747651481668) (lf 131407344877742) (lf 131407344877742)) (lf 918823944785068062)))) (node (node (node (node (lf 1204357) (lf 1376419) (lf 1204357) (lf 1204357)) (node (lf 128105521160357) (lf 9297942734051098345516) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197556295) (lf 1044912086343483404) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135041812513849524) (lf 8707908152260916215888) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1138699) (lf 1135012667535679552) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 7822284277342989189172) (lf 1482805) (lf 1482805)) (node (lf 14967038151) (lf 1107966880112705556) (lf 14967038151) (lf 14967038151)) (lf 3391755)) (node (node (lf 10134659219) (lf 6641602571436743295004) (lf 10134659219) (lf 10134659219)) (node (lf 1482925) (lf 9298167925027583557696) (lf 1482925) (lf 1482925)) (node (lf 1843297) (lf 1062958370958917664) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 10671538318) (lf 8264961087021922041886) (lf 10671538318) (lf 10671538318)) (node (lf 57729259986953) (lf 1062924286098145288) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 9002893910262034235440) (lf 6912794663) (lf 6912794663)) (lf 3449251))) (node (node (node (lf 2483101701) (lf 11544059948) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 8265006130714777223212) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1153030365653811212) (lf 53331750395977) (lf 53331750395977)) (lf 7986913337)) (node (node (lf 774704907278172292) (lf 13691805772) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16443154581) (lf 8265096207105371308084) (lf 16443154581) (lf 16443154581)) (node (lf 778333) (lf 7674638250666331865110) (lf 778333) (lf 778333)) (lf 3490077)) (node (node (lf 12147925125) (lf 98966515908636) (lf 12147925125) (lf 12147925125)) (node (lf 1441187619047669808) (lf 117661435084876) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 140753326932000) (lf 876645) (lf 876645)) (lf 3408207)) (node (node (lf 319523) (lf 116558836432926) (lf 319523) (lf 319523)) (node (lf 14027399365) (lf 8560081958509419560968) (lf 14027399365) (lf 14027399365)) (node (lf 1049465172316979368) (lf 1153055656837546032) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 783715955829489692))) (node (node (node (lf 13221666949) (lf 963869287243235380) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 9298167914032467279916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839151123) (lf 936826793187606542) (lf 5839151123) (lf 5839151123)) (lf 1153060609204256988)) (node (node (lf 96217938911367) (lf 1008922877850550356) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802102669463) (lf 112162400469046) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402717) (lf 140748494503968) (lf 8389402717) (lf 8389402717)) (lf 3309863)) (node (node (lf 12282224791) (lf 109961632350236) (lf 12282224791) (lf 12282224791)) (node (lf 1613893) (lf 74775045341192) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 7674728330355460833316) (lf 1990851) (lf 1990851)) (lf 3490139)) (node (node (lf 8412490009117514285188) (lf 900818892795478068) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 1153029265873731592) (lf 13758980235) (lf 13758980235)) (node (lf 1135037413930598604) (lf 9076861034940148318264) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 10940022812))) (node (node (node (lf 13355786375) (lf 1135007169977540662) (lf 13355786375) (lf 13355786375)) (node (lf 130853629116558) (lf 1008901980485697582) (lf 130853629116558) (lf 130853629116558)) (node (lf 16443416773) (lf 9002893891570336563214) (lf 16443416773) (lf 16443416773)) (lf 3195139)) (node (node (lf 5436219407) (lf 1135030262339436640) (lf 5436219407) (lf 5436219407)) (node (lf 12953526455) (lf 7822338327135587500096) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 936849882931986464) (lf 14832738461) (lf 14832738461)) (lf 3277113)) (node (node (lf 253979) (lf 6641602572536254922782) (lf 253979) (lf 253979)) (node (lf 56630687948871) (lf 9002641686692668473352) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241445) (lf 7674728331454972461094) (lf 15638241445) (lf 15638241445)) (lf 3260777)) (node (node (lf 8486322021408760414342) (lf 116559507521614) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510062301381) (lf 1153049057083326472) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577896691) (lf 9076861041537218084932) (lf 16577896691) (lf 16577896691)) (lf 954849988058832926)))) (node (node (node (node (lf 1204359) (lf 810742501865848876) (lf 1204359) (lf 1204359)) (node (lf 128104984289417) (lf 7896017206044386557996) (lf 128104984289417) (lf 128104984289417)) (node (lf 100948774286038799349235726) (lf 140746883858444) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023543) (lf 8781713142954398154832) (lf 2023543) (lf 2023543))) (node (node (lf 13624254603) (lf 963880277192015939) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 9298023803242437673012) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116164759) (lf 1153018271562596372) (lf 135804116164759) (lf 135804116164759)) (lf 3522833)) (node (node (lf 1220629) (lf 94568469331996) (lf 1220629) (lf 1220629)) (node (lf 2072749) (lf 1135017065582280776) (lf 2072749) (lf 2072749)) (node (lf 12986944728738600452128) (lf 1044949469739221024) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162439)) (node (node (lf 122056462221454) (lf 7896071241543333707806) (lf 122056462221454) (lf 122056462221454)) (node (lf 57729796874249) (lf 6493992579054663139336) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 9002902917461288992816) (lf 15638257831) (lf 15638257831)) (lf 3375485))) (node (node (node (lf 4630618117) (lf 1135014320024813612) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416805) (lf 109962706092076) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502292552) (lf 9002947933666353479692) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 206716105719864)) (node (node (lf 7527046286980775231620) (lf 117653516173379) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638441930791) (lf 117659824472116) (lf 34638441930791) (lf 34638441930791)) (node (lf 778323) (lf 7674737329858134196246) (lf 778323) (lf 778323)) (lf 3440927)) (node (node (lf 7822230220957683957892) (lf 8264961085922410414108) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526449) (lf 1135023662652096590) (lf 12953526449) (lf 12953526449)) (node (lf 1892581) (lf 140753863868448) (lf 1892581) (lf 1892581)) (lf 3424597)) (node (node (lf 1368227) (lf 123155906297886) (lf 1368227) (lf 1368227)) (node (lf 13490495625) (lf 7305739390291907379208) (lf 13490495625) (lf 13490495625)) (node (lf 7449976939) (lf 1153029269094957112) (lf 7449976939) (lf 7449976939)) (lf 878307490923020316))) (node (node (node (lf 1543577607) (lf 1008913530995081268) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060943) (lf 98967723868206) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 1107963581577822222) (lf 1744981) (lf 1744981)) (lf 16577847519)) (node (node (lf 95668115988618) (lf 1135023662652096547) (lf 95668115988618) (lf 95668115988618)) (node (lf 135252279746710) (lf 9298113876334496874550) (lf 135252279746710) (lf 135252279746710)) (node (lf 6241820701) (lf 1107976775717404704) (lf 6241820701) (lf 6241820701)) (lf 3506477)) (node (node (lf 118209782210711) (lf 1008892084881047580) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926681115943859833552900) (lf 101163324604448) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 8707800041680603316260) (lf 7315726437) (lf 7315726437)) (lf 3408225)) (node (node (lf 56628540137479) (lf 1135006073419169844) (lf 56628540137479) (lf 56628540137479)) (node (lf 44535388872717) (lf 9002902895471056437256) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 8707755023276515573828) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 774708756708950046))) (node (node (node (lf 11208417415) (lf 105564055650368) (lf 11208417415) (lf 11208417415)) (node (lf 4362477615) (lf 9298113871936450363438) (lf 4362477615) (lf 4362477615)) (node (lf 9003002017000365523092) (lf 8707800029585975410702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3318163)) (node (node (lf 3288604685) (lf 16913031292) (lf 3288604685) (lf 3288604685)) (node (lf 12953526441) (lf 954868679756595264) (lf 12953526441) (lf 12953526441)) (node (lf 6510338135) (lf 1098979471933243424) (lf 6510338135) (lf 6510338135)) (lf 3506491)) (node (node (lf 10477894764999764770828) (lf 7895990176750040891422) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98531217821735768159698950) (lf 7231763262812585050120) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547845) (lf 8707800042780114944038) (lf 16443547845) (lf 16443547845)) (lf 3244397)) (node (node (lf 92919941079177) (lf 1135023665605214292) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323533) (lf 639588115048153100) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852679221) (lf 8781587036667273412678) (lf 7852679221) (lf 7852679221)) (lf 1008893184392585246)))) (node (node (node (node (lf 1335435) (lf 864785697394393132) (lf 1335435) (lf 1335435)) (node (lf 8560081976655523119240) (lf 7084369473998944649260) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100949364644899552838074382) (lf 6789194529629104635916) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13798700558169410289718) (lf 9076870055333542608976) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5167489035) (lf 112163272900684) (lf 5167489035) (lf 5167489035)) (node (lf 11363716797751741530148) (lf 9298059832039456702516) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1761493) (lf 747680004065984534) (lf 1761493) (lf 1761493)) (lf 3162391)) (node (node (lf 10182836931262867980292) (lf 95667980976156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362592303) (lf 123158724870216) (lf 4362592303) (lf 4362592303)) (node (lf 17248821471) (lf 140751447654432) (lf 17248821471) (lf 17248821471)) (lf 3293511)) (node (node (lf 4362346527) (lf 900806792127774750) (lf 4362346527) (lf 4362346527)) (node (lf 128106595147973) (lf 8707601867903835865096) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 8781587024572645507120) (lf 16577781959) (lf 16577781959)) (lf 3473789))) (node (node (node (lf 9463472261) (lf 11678277678) (lf 9463472261) (lf 9463472261)) (node (lf 11068532859376786292748) (lf 1008900880974069804) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027423944) (lf 9076861010750892507148) (lf 14027423944) (lf 14027423944)) (lf 14020088513050675347548)) (node (node (lf 5301723143) (lf 1335374) (lf 5301723143) (lf 5301723143)) (node (lf 30239992635415) (lf 7379562420672666271798) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810643) (lf 792723697592205344) (lf 1810643) (lf 1810643)) (lf 3195173)) (node (node (lf 47832447049751) (lf 864776895597117468) (lf 47832447049751) (lf 47832447049751)) (node (lf 565315) (lf 16912449614) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 7231916400593078714404) (lf 1876131) (lf 1876131)) (lf 3424599)) (node (node (lf 10773348927598900822020) (lf 864785697729937452) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107132035209) (lf 9002839845076273135624) (lf 128107132035209) (lf 128107132035209)) (node (lf 130857723322570) (lf 9002902921859335503928) (lf 130857723322570) (lf 130857723322570)) (lf 89620667285532))) (node (node (node (lf 2617368583) (lf 1135006070465912884) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 864786791201767470) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544200348022960848916) (lf 7305649321597894688782) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 17181819102)) (node (node (lf 2214715405) (lf 1008923975214694486) (lf 2214715405) (lf 2214715405)) (node (lf 35737953558581) (lf 9298167919530025418806) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305045) (lf 891809487940616224) (lf 15101305045) (lf 15101305045)) (lf 3391797)) (node (node (lf 12416376969) (lf 9298113862040845713436) (lf 12416376969) (lf 12416376969)) (node (lf 117111747289221) (lf 135248185573408) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 1153035864822644772) (lf 7315693637) (lf 7315693637)) (lf 3514795)) (node (node (lf 10847144912192639614982) (lf 105564391194688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100344827885064449117683724) (lf 8707800026287440527368) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1648378493627318318) (lf 8560226106682844512324) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 810737553727979550))) (node (node (node (lf 4899020805) (lf 1008911880586788928) (lf 4899020805) (lf 4899020805)) (node (lf 106114751766697) (lf 138550143057966) (lf 106114751766697) (lf 106114751766697)) (node (lf 65426780905495) (lf 1153055654555844622) (lf 65426780905495) (lf 65426780905495)) (lf 3482023)) (node (node (lf 5436088329) (lf 86871887822876) (lf 5436088329) (lf 5436088329)) (node (lf 516123) (lf 1135012667535769664) (lf 516123) (lf 516123)) (node (lf 6376054815) (lf 936856480001851424) (lf 6376054815) (lf 6376054815)) (lf 3408193)) (node (node (lf 10537312397) (lf 7527082316872943042590) (lf 10537312397) (lf 10537312397)) (node (lf 8486466154191170060422) (lf 8707538817509052563464) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 9076861025044543668262) (lf 7449944167) (lf 7449944167)) (lf 3342703)) (node (node (lf 128104984289447) (lf 16912810108) (lf 128104984289447) (lf 128104984289447)) (node (lf 8117504253868195217548) (lf 7231790286609372577804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566517) (lf 8707908146763358076998) (lf 8389566517) (lf 8389566517)) (lf 13087522846))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105564391891008) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 7822203208151649861676) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028331806791) (lf 882782497342226444) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664461525) (lf 1153051260267364422) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 110512261111941) (lf 13087801408) (lf 110512261111941) (lf 110512261111941)) (node (lf 105564995944616) (lf 100067638165556) (lf 105564995944616) (lf 105564995944616)) (node (lf 12618104422856248573974) (lf 1044916484389994516) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3293449)) (node (node (lf 10035389090458612367368) (lf 11275567132) (lf 10035389090458612367368) (lf 10035389090458612367368)) (node (lf 1581229) (lf 8265105220901695832128) (lf 1581229) (lf 1581229)) (node (lf 1827031) (lf 140750642249760) (lf 1827031) (lf 1827031)) (lf 3547567)) (node (node (lf 86441664369572614550798358) (lf 9297969747952281223198) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 40136939708425) (lf 891787497707929608) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 7305793455477668479024) (lf 7449927719) (lf 7449927719)) (lf 3342711))) (node (node (node (lf 1089541) (lf 954857684640227372) (lf 1089541) (lf 1089541)) (node (lf 3020251147) (lf 7379562415175108132908) (lf 3020251147) (lf 3020251147)) (node (lf 53331750412361) (lf 1153029266142167052) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577650871) (lf 9076897092324469669996) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479093899) (lf 1008918473160097859) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025317) (lf 954862082686828596) (lf 134702591025317) (lf 134702591025317)) (node (lf 1745097) (lf 1107967979624333334) (lf 1745097) (lf 1745097)) (lf 3391773)) (node (node (lf 10537312389) (lf 810733700068573212) (lf 10537312389) (lf 10537312389)) (node (lf 1581121) (lf 116561923440716) (lf 1581121) (lf 1581121)) (node (lf 17248821457) (lf 140753058463776) (lf 17248821457) (lf 17248821457)) (lf 3490125)) (node (node (lf 53330676293661) (lf 1008893184392675358) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638012103) (lf 7231916385199915925512) (lf 15638012103) (lf 15638012103)) (node (lf 128108474212521) (lf 9076861030542101807152) (lf 128108474212521) (lf 128108474212521)) (lf 878288799225069596))) (node (node (node (lf 11074117765) (lf 98961281540148) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577741) (lf 8265105209906579554348) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 792711602964267022) (lf 5839167571) (lf 5839167571)) (lf 17249050869)) (node (node (lf 43432789794823) (lf 963886874261880899) (lf 43432789794823) (lf 43432789794823)) (node (lf 93696104730989123407855638) (lf 9298023804341949300790) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1062939679260966944) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 12282159251) (lf 9298023790048298139676) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 123159664394326) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 9076590807967389319204) (lf 1990891) (lf 1990891)) (lf 3391835)) (node (node (lf 125906229469349) (lf 11678318638) (lf 125906229469349) (lf 125906229469349)) (node (lf 7181295691) (lf 8707745983091911983112) (lf 7181295691) (lf 7181295691)) (node (lf 13429788191944845590604) (lf 9002947957855609290808) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 963856087936163868))) (node (node (node (lf 9597689991) (lf 1008906383028650038) (lf 9597689991) (lf 9597689991)) (node (lf 96768768655502) (lf 109962840309806) (lf 96768768655502) (lf 96768768655502)) (node (lf 14832804037) (lf 1153018271159943182) (lf 14832804037) (lf 14832804037)) (lf 141304157438144)) (node (node (lf 5435940873) (lf 15033720928) (lf 5435940873) (lf 5435940873)) (node (lf 101717107974313) (lf 109964048269376) (lf 101717107974313) (lf 101717107974313)) (node (lf 16980353237) (lf 140749299908640) (lf 16980353237) (lf 16980353237)) (lf 3506487)) (node (node (lf 1515657) (lf 92369580572702) (lf 1515657) (lf 1515657)) (node (lf 8412670172895966150788) (lf 6789032397843495747592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 9002803832771928522790) (lf 15906709733) (lf 15906709733)) (lf 3342691)) (node (node (lf 6715398561535624495238) (lf 13423149128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130306155323595) (lf 8707908112678497615880) (lf 130306155323595) (lf 130306155323595)) (node (lf 1990771) (lf 1153035866970128452) (lf 1990771) (lf 1990771)) (lf 89620801503262)))) (node (node (node (node (lf 1335429) (lf 1597608) (lf 1335429) (lf 1335429)) (node (lf 128104447385737) (lf 7084360466799689891884) (lf 128104447385737) (lf 128104447385737)) (node (lf 61029271330887) (lf 1062926485121400844) (lf 61029271330887) (lf 61029271330887)) (node (lf 1103514964915290292) (lf 9003056057440805912656) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1006739467) (lf 918844288233209928) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 7896071253637961613364) (lf 31339638579237) (lf 31339638579237)) (node (lf 16577650887) (lf 140747420729364) (lf 16577650887) (lf 16577650887)) (lf 3457291)) (node (node (lf 14161191059) (lf 7084324429206577840156) (lf 14161191059) (lf 14161191059)) (node (lf 1482909) (lf 138551351017536) (lf 1482909) (lf 1482909)) (node (lf 1585320401457348688) (lf 1098987168514752544) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3260741)) (node (node (lf 122056462221454) (lf 100066161770526) (lf 122056462221454) (lf 122056462221454)) (node (lf 57729796874309) (lf 1098953083653980168) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 1153029268558086192) (lf 16040927463) (lf 16040927463)) (lf 3539321))) (node (node (node (lf 4630585349) (lf 11543273516) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 105564659515436) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448841) (lf 8560226075896518934540) (lf 5436448841) (lf 5436448841)) (lf 7986815033)) (node (node (lf 918820095354028164) (lf 1135019264605519939) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322458773) (lf 116560312827956) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 9002803823975835500566) (lf 761931) (lf 761931)) (lf 3522845)) (node (node (lf 14295408773) (lf 9297969746852769595420) (lf 14295408773) (lf 14295408773)) (node (lf 1441187619047669792) (lf 123158993305676) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 827427) (lf 1108016358136594464) (lf 827427) (lf 827427)) (lf 3457359)) (node (node (lf 352291) (lf 9298113863140357341214) (lf 352291) (lf 352291)) (node (lf 128107132035269) (lf 9002803816279254106120) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 7305793459875714990136) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 810737553593761820))) (node (node (node (lf 13221798021) (lf 963869282075697204) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 138550008840236) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1044913185855111182) (lf 14295916691) (lf 14295916691)) (lf 17249001711)) (node (node (lf 783713206178758790) (lf 14228414548) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968320663) (lf 954863182198456374) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 828753594659684384) (lf 6510321693) (lf 6510321693)) (lf 3326247)) (node (node (lf 14429708439) (lf 112160655638556) (lf 14429708439) (lf 14429708439)) (node (lf 46734412161093) (lf 792710508485935116) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 7674737337554715590692) (lf 1990819) (lf 1990819)) (lf 3539291)) (node (node (lf 8412526037914533249156) (lf 954862088324022324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1053954476615417994) (lf 7674737322161552801800) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135037413930598572) (lf 1153055657374416952) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 900825489529700416) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 11677581358) (lf 1450033) (lf 1450033)) (node (lf 14295802005) (lf 7674737325460087685134) (lf 14295802005) (lf 14295802005)) (lf 3219847)) (node (node (lf 2214699017) (lf 1135030259721961539) (lf 2214699017) (lf 2214699017)) (node (lf 12416639145) (lf 7896125303430559924288) (lf 12416639145) (lf 12416639145)) (node (lf 16980353181) (lf 1044936275599491104) (lf 16980353181) (lf 16980353181)) (lf 3359035)) (node (node (lf 221195) (lf 8264916051025648255006) (lf 221195) (lf 221195)) (node (lf 47834057990151) (lf 1152998479547695112) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443613413) (lf 1153029267886997542) (lf 16443613413) (lf 16443613413)) (lf 3309929)) (node (node (lf 8486322024707295297670) (lf 117659019165774) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 9003074032256896827400) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662547) (lf 1153051260133146692) (lf 16443662547) (lf 16443662547)) (lf 963857187447791646)))) (node (node (node (node (lf 1335431) (lf 810742495423397932) (lf 1335431) (lf 1335431)) (node (lf 128105521160329) (lf 8264952087519248678956) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364581849158054887438) (lf 7674584201973245181964) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7986798679) (lf 9003074071839315427408) (lf 7986798679) (lf 7986798679))) (node (node (lf 13624270987) (lf 13422362691) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 900818886755680308) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116066455) (lf 1153030366190682132) (lf 135804116066455) (lf 135804116066455)) (lf 3195157)) (node (node (lf 29139004465171) (lf 9297933718055750565916) (lf 29139004465171) (lf 29139004465171)) (node (lf 2072733) (lf 116561655005256) (lf 2072733) (lf 2072733)) (node (lf 1585320401457250336) (lf 1062963868517138464) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211591)) (node (node (lf 2214846493) (lf 8265006123018195828766) (lf 2214846493) (lf 2214846493)) (node (lf 12101424440460528091144) (lf 7231862342004387381256) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577847527) (lf 1153030368069730352) (lf 16577847527) (lf 16577847527)) (lf 3391869))) (node (node (node (lf 2483200005) (lf 864786796906020910) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416781) (lf 7896125292435443646508) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085556937) (lf 1153035863212032012) (lf 123709085556937) (lf 123709085556937)) (lf 1024123)) (node (node (lf 918828892453707908) (lf 117660831105102) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339772698647) (lf 123157382692916) (lf 31339772698647) (lf 31339772698647)) (node (lf 680011) (lf 1153030366324899862) (lf 680011) (lf 680011)) (lf 3473695)) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 17248559281) (lf 1008923970718318670) (lf 17248559281) (lf 17248559281)) (node (lf 1925349) (lf 140753998102560) (lf 1925349) (lf 1925349)) (lf 3539285)) (node (node (lf 1351717) (lf 138549069316126) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 7674674271766769500168) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 7674737348549831868472) (lf 16040960235) (lf 16040960235)) (lf 900805692213452828))) (node (node (node (lf 2617319431) (lf 12080930868) (lf 2617319431) (lf 2617319431)) (node (lf 34637770711055) (lf 819750794927980590) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327672045637) (lf 140747018076174) (lf 64327672045637) (lf 64327672045637)) (lf 140753999085790)) (node (node (lf 95668115988614) (lf 1135023665269669972) (lf 95668115988614) (lf 95668115988614)) (node (lf 1107986675685179542) (lf 8265105215404137693238) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8389369933) (lf 140748628738080) (lf 8389369933) (lf 8389369933)) (lf 3359023)) (node (node (lf 7896026205551422750854) (lf 10469621788) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 117111747322053) (lf 108859906113568) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 8781587017975575740452) (lf 7852597349) (lf 7852597349)) (lf 3440993)) (node (node (lf 10846928735012479320070) (lf 900819992307105846) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928820162573) (lf 9076689871766028861448) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413527748780) (lf 9002902928456405270596) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 774706001822973982))) (node (node (node (lf 13355901063) (lf 954868685058244672) (lf 13355901063) (lf 13355901063)) (node (lf 4362477613) (lf 8265105211006091182126) (lf 4362477613) (lf 4362477613)) (node (lf 1761367) (lf 8781587005880947834894) (lf 1761367) (lf 1761367)) (lf 3326211)) (node (node (lf 5436088333) (lf 7084261378811794538524) (lf 5436088333) (lf 5436088333)) (node (lf 864792845495992488) (lf 963875879145553984) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510338127) (lf 1107986671322202144) (lf 6510338127) (lf 6510338127)) (lf 3522875)) (node (node (lf 10478164982626875818004) (lf 8264925058224903012382) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1035945575462789314) (lf 1152999579059339272) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547813) (lf 9002947947960004640806) (lf 16443547813) (lf 16443547813)) (lf 3309933)) (node (node (lf 128104447402149) (lf 14362673238) (lf 128104447402149) (lf 128104447402149)) (node (lf 121509793800333) (lf 6493893502061884063756) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329415221) (lf 9002947965552190685254) (lf 68727329415221) (lf 68727329415221)) (lf 1008913529518686238)))) (node (node (node (node (lf 1597579) (lf 864785690951942188) (lf 1597579) (lf 1597579)) (node (lf 8560118005452542083208) (lf 7822239236948668891180) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1712209) (lf 7674638245168773726220) (lf 1712209) (lf 1712209)) (node (lf 16577880279) (lf 1153055658985029712) (lf 16577880279) (lf 16577880279))) (node (node (lf 3020136461) (lf 954875282128011340) (lf 3020136461) (lf 3020136461)) (node (lf 11363716797751741530132) (lf 7822338320538517733428) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1843415) (lf 792716001010778134) (lf 1843415) (lf 1843415)) (lf 3211543)) (node (node (lf 10182981059645083369476) (lf 9297942725255005323292) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362592287) (lf 138551887888456) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 1062977062656868384) (lf 141302345490641) (lf 141302345490641)) (lf 3342663)) (node (node (lf 6509830175) (lf 109961766567966) (lf 6509830175) (lf 6509830175)) (node (lf 110514274869385) (lf 7674593206973476683784) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 9002947953457562779696) (lf 16577781927) (lf 16577781927)) (lf 3506557))) (node (node (node (lf 10000343173) (lf 819754099167117364) (lf 10000343173) (lf 10000343173)) (node (lf 11879686309) (lf 11543363628) (lf 11879686309) (lf 11879686309)) (node (lf 15034097868) (lf 1153051256375050252) (lf 15034097868) (lf 15034097868)) (lf 1711436586065756268)) (node (node (lf 3154370575) (lf 639043) (lf 3154370575) (lf 3154370575)) (node (lf 34638307581975) (lf 7527136373262611120182) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810635) (lf 828752495148040224) (lf 1810635) (lf 1810635)) (lf 3227941)) (node (node (lf 10256632915856606773254) (lf 7822284264148849655836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 581699) (lf 8265105231896812109908) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 7305703376888051138596) (lf 1925351) (lf 1925351)) (lf 3473751)) (node (node (lf 99517413531813) (lf 1008900885806055468) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638012041) (lf 1153022668803866632) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 1153030368606601272) (lf 1941613) (lf 1941613)) (lf 85767142006812))) (node (node (node (lf 4764852231) (lf 864791194952532022) (lf 4764852231) (lf 4764852231)) (node (lf 97318524477583) (lf 7896071250339426730030) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308438262509879316) (lf 7674584203072756809742) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16510730462)) (node (node (lf 3288457229) (lf 14362001475) (lf 3288457229) (lf 3288457229)) (node (lf 3825655861) (lf 138550679928886) (lf 3825655861) (lf 3825655861)) (node (lf 15101305037) (lf 936845484885409824) (lf 15101305037) (lf 15101305037)) (lf 3424565)) (node (node (lf 1237129) (lf 8265105201110486532124) (lf 1237129) (lf 1237129)) (node (lf 8412670172896167502018) (lf 1108015258624950299) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 9076861023945032040484) (lf 7315693605) (lf 7315693605)) (lf 3539297)) (node (node (lf 88859811120685952352403462) (lf 1008911880922333248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947084) (lf 8781587002582412951560) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503516619794991923246) (lf 8707800059272789360708) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 864780749256523806))) (node (node (node (lf 1188989884648439812) (lf 1008911876090257472) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 864788446912544936) (lf 7379517383576880857140) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12618104422856248672326) (lf 738671705165398036) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3514795)) (node (node (lf 5436219401) (lf 9297870667660967264284) (lf 5436219401) (lf 5436219401)) (node (lf 1007679) (lf 7896161332227578953792) (lf 1007679) (lf 1007679)) (node (lf 6375989279) (lf 1044942872669356064) (lf 6375989279) (lf 6375989279)) (lf 3440961)) (node (node (lf 120956816359564) (lf 810734799580200990) (lf 120956816359564) (lf 120956816359564)) (node (lf 1035945575395639430) (lf 738665108095631368) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 7231952435987167510576) (lf 7986815079) (lf 7986815079)) (lf 3482023)) (node (node (lf 101716168335497) (lf 6715398563727063498796) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707800064226900869260) (lf 738667307118886924) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564533) (lf 9003056051943247773766) (lf 7852564533) (lf 7852564533)) (lf 1134993975838007326))))) (node (node (node (node (node (lf 1106053) (lf 109962438402120) (lf 1106053) (lf 1106053)) (node (lf 128104984289445) (lf 8264925065921484406828) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535523106831) (lf 891789696731185164) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135041812513980628) (lf 1153055658313941062) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13490266249) (lf 1135012667535654947) (lf 13490266249) (lf 13490266249)) (node (lf 3691421747) (lf 9297978767246163886132) (lf 3691421747) (lf 3691421747)) (node (lf 14430134471) (lf 1062930883167911956) (lf 14430134471) (lf 14430134471)) (lf 3326217)) (node (node (lf 1204243) (lf 1134999475544096796) (lf 1204243) (lf 1204243)) (node (lf 1581213) (lf 117660629778496) (lf 1581213) (lf 1581213)) (node (lf 14967038111) (lf 936857579513495584) (lf 14967038111) (lf 14967038111)) (lf 3178821)) (node (node (lf 86441664369572614550798350) (lf 7084369466302363254814) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 57729796874311) (lf 936823494652723208) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 7674728336952530599984) (lf 7986798663) (lf 7986798663)) (lf 3408249))) (node (node (node (lf 872488965) (lf 963864889196724268) (lf 872488965) (lf 872488965)) (node (lf 7181017131) (lf 7822284272944942678060) (lf 7181017131) (lf 7181017131)) (node (lf 5436465225) (lf 7674737324360576057356) (lf 5436465225) (lf 5436465225)) (node (lf 1112522164304265398) (lf 1153055660864077932) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 112710479093893) (lf 1008918479804039244) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025301) (lf 12080234548) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843401) (lf 7674584207470803320854) (lf 1843401) (lf 1843401)) (lf 3440925)) (node (node (lf 12147990677) (lf 7822230220953321111580) (lf 12147990677) (lf 12147990677)) (node (lf 35737953509409) (lf 9298113888429124780108) (lf 35737953509409) (lf 35737953509409)) (node (lf 1153045214564942032) (lf 1099008059235991584) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3539277)) (node (node (lf 6510092321) (lf 10603839518) (lf 6510092321) (lf 6510092321)) (node (lf 13490512009) (lf 7305703361494888349704) (lf 13490512009) (lf 13490512009)) (node (lf 128108541542600) (lf 1153051258790969392) (lf 128108541542600) (lf 128108541542600)) (lf 92369916755996))) (node (node (node (lf 13221601413) (lf 954862087988478004) (lf 13221601413) (lf 13221601413)) (node (lf 11611185293) (lf 117659287601196) (lf 11611185293) (lf 11611185293)) (node (lf 7718215763) (lf 828740400520101902) (lf 7718215763) (lf 7718215763)) (lf 17249050861)) (node (node (lf 43433863667727) (lf 1008922875703066708) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107859607) (lf 109963377180726) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 1098968476816801824) (lf 6510321749) (lf 6510321749)) (lf 3211559)) (node (node (lf 14429642899) (lf 900805692616146972) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 138552827412566) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1153018272636338212) (lf 1925315) (lf 1925315)) (lf 3440987)) (node (node (lf 125906229436549) (lf 819754099502661684) (lf 125906229436549) (lf 125906229436549)) (node (lf 5302214667) (lf 9002893888271801679880) (lf 5302214667) (lf 5302214667)) (node (lf 13429720636300764741676) (lf 9076734934150581715000) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 1008895937198424092))) (node (node (node (lf 10134560903) (lf 12215148598) (lf 10134560903) (lf 10134560903)) (node (lf 130853696299174) (lf 112161863598126) (lf 130853696299174) (lf 130853696299174)) (node (lf 16443482325) (lf 7305739393590442262542) (lf 16443482325) (lf 16443482325)) (lf 3162371)) (node (node (lf 3288604687) (lf 15033172035) (lf 3288604687) (lf 3288604687)) (node (lf 12416639157) (lf 9298059838636526469184) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 882806686598234144) (lf 14832803997) (lf 14832803997)) (lf 3522871)) (node (node (lf 101165137297544) (lf 11275583518) (lf 101165137297544) (lf 101165137297544)) (node (lf 1630279) (lf 7674476113383164837896) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 1153018272770555942) (lf 16443580645) (lf 16443580645)) (lf 3178857)) (node (node (lf 8486322024707362447522) (lf 1135017068535447624) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912724082829) (lf 9003056017858387312648) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986913395) (lf 8707908145663846449220) (lf 7986913395) (lf 7986913395)) (lf 86866653634590)))) (node (node (node (node (lf 1597573) (lf 138549740724348) (lf 1597573) (lf 1597573)) (node (lf 101716705222793) (lf 810742496161595436) (lf 101716705222793) (lf 101716705222793)) (node (lf 61028197523471) (lf 1098955282677235724) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298262528114529304756) (lf 9076843033735778336848) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 80396297311661228071944203) (lf 109956397858883) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31339638579221) (lf 8265006135112823734324) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430036119) (lf 7674584206371291693076) (lf 14430036119) (lf 14430036119)) (lf 3408145)) (node (node (lf 14161207443) (lf 7822194192156302082076) (lf 14161207443) (lf 14161207443)) (node (lf 2072757) (lf 954873077803106376) (lf 2072757) (lf 2072757)) (node (lf 12986944728738600452128) (lf 1107994367903711264) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293509)) (node (node (lf 14899470486) (lf 864777995108745246) (lf 14899470486) (lf 14899470486)) (node (lf 44535120437257) (lf 1107960283042938888) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 7674737344151785357360) (lf 16577798375) (lf 16577798375)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 13087637548) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 9298023798844391161900) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510223437) (lf 8707800028486463782924) (lf 6510223437) (lf 6510223437)) (lf 7852597305)) (node (node (lf 918828891447050372) (lf 1135019269370642508) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098979476296204436) (lf 9298113875234985246772) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1007709) (lf 7674674279463350894614) (lf 1007709) (lf 1007709)) (lf 3359007)) (node (node (lf 14295670933) (lf 7084369465202851627036) (lf 14295670933) (lf 14295670933)) (node (lf 1441187619047604256) (lf 138552156323916) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 843843) (lf 140753461166112) (lf 843843) (lf 843843)) (lf 3244369)) (node (node (lf 417827) (lf 8265105202209998159902) (lf 417827) (lf 417827)) (node (lf 114912455598217) (lf 1153018270757289992) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541313192) (lf 7674728341350577111096) (lf 128108541313192) (lf 128108541313192)) (lf 819744752848519196))) (node (node (node (lf 1105927) (lf 1008905283517022260) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 7896017207143898185774) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 1062927584633028622) (lf 14430134419) (lf 14430134419)) (lf 17249001695)) (node (node (lf 86871016292486) (lf 14227767363) (lf 86871016292486) (lf 86871016292486)) (node (lf 101167352037526) (lf 12214452278) (lf 101167352037526) (lf 101167352037526)) (node (lf 6241820749) (lf 891803990382395424) (lf 6241820749) (lf 6241820749)) (lf 3391789)) (node (node (lf 14429905047) (lf 9298077833243826683932) (lf 14429905047) (lf 14429905047)) (node (lf 97926681079912863791333380) (lf 96760244731931) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 1153030367264423972) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3318163)) (node (node (lf 8412526040113556504708) (lf 1008905283852566580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 8560181037701221892104) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 7674737355146901635140) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 13087506460))) (node (node (node (lf 11208351879) (lf 918839882200670272) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622125) (lf 1135002771931119662) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443416725) (lf 9002902898769591320590) (lf 16443416725) (lf 16443416725)) (lf 3260675)) (node (node (lf 3288440841) (lf 16912769148) (lf 3288440841) (lf 3288440841)) (node (lf 12953526453) (lf 112163071557696) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976408625308) (lf 1062950674377408544) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3391803)) (node (node (lf 1286173) (lf 94568603549726) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 639585916024897544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 7674737338654227218470) (lf 15906676933) (lf 15906676933)) (lf 3342697)) (node (node (lf 97318121824421) (lf 138549740404814) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724033677) (lf 9076861008551869251592) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880275) (lf 8560226107782356140102) (lf 16577880275) (lf 16577880275)) (lf 1008893184392323102)))) (node (node (node (node (lf 1597575) (lf 819749701120606252) (lf 1597575) (lf 1597575)) (node (lf 6789194545579406164104) (lf 98967589650476) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100949364644900102929465358) (lf 9002749775282748817420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986798647) (lf 9076861048134287851600) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155085) (lf 13423370312) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 7822320306140008218676) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101255893) (lf 8707800032884510294036) (lf 15101255893) (lf 15101255893)) (lf 3277077)) (node (node (lf 29139004465157) (lf 7084333436405832597532) (lf 29139004465157) (lf 29139004465157)) (node (lf 1135012671294636188) (lf 9298113886230101524552) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 1585320401323032608) (lf 1098992666072973344) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3227975)) (node (node (lf 35736342749213) (lf 105563719991326) (lf 35736342749213) (lf 35736342749213)) (node (lf 114912455614661) (lf 7305649318299359805448) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 8560226095687728234544) (lf 16040911047) (lf 16040911047)) (lf 3416479))) (node (node (node (lf 4630683653) (lf 95668451000366) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 112161729380396) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159329734856) (lf 8707908114877520871436) (lf 123159329734856) (lf 123159329734856)) (lf 1007731)) (node (node (lf 1171471) (lf 123156241842254) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 9298167918430513791028) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608356753915930) (lf 9076734915458884042774) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522847)) (node (node (lf 47832446984211) (lf 9297978754052024352796) (lf 47832446984211) (lf 47832446984211)) (node (lf 141300197695665) (lf 14362001486) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990885) (lf 7674593222366639472676) (lf 1990885) (lf 1990885)) (lf 3359063)) (node (node (lf 10773348927599370608674) (lf 783720904437121068) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15638077641) (lf 8560117987306438590472) (lf 15638077641) (lf 15638077641)) (node (lf 15906726091) (lf 8560181064089500958776) (lf 15906726091) (lf 15906726091)) (lf 918820090991370268))) (node (node (node (lf 4764803079) (lf 13087703092) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 7896026214343152943150) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 6493992582353198022670) (lf 64327135043605) (lf 64327135043605)) (lf 17181884654)) (node (node (lf 783713206178758790) (lf 1135023662652096579) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135252212498582) (lf 117659958689846) (lf 135252212498582) (lf 135252212498582)) (node (lf 6241755165) (lf 828759092217905184) (lf 6241755165) (lf 6241755165)) (lf 3408175)) (node (node (lf 10134659209) (lf 1134992876326469660) (lf 10134659209) (lf 10134659209)) (node (lf 125907840344261) (lf 134148203479067) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 9002947946860493013028) (lf 7047258181) (lf 7047258181)) (lf 3473761)) (node (node (lf 10847144912193109418018) (lf 100066833055798) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 59928551661581) (lf 1153030365385375752) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 9076689904751377694788) (lf 1957999) (lf 1957999)) (lf 878296495940796446))) (node (node (node (lf 13356032135) (lf 954868679756505152) (lf 13356032135) (lf 13356032135)) (node (lf 97318524526761) (lf 117659421818926) (lf 97318524526761) (lf 97318524526761)) (node (lf 47834326425623) (lf 9002947934765865107470) (lf 47834326425623) (lf 47834326425623)) (lf 3350935)) (node (node (lf 5436219405) (lf 711654508266242076) (lf 5436219405) (lf 5436219405)) (node (lf 516147) (lf 1008911876090347584) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 140749836845088) (lf 6510338079) (lf 6510338079)) (lf 3350935)) (node (node (lf 10478164982626875817996) (lf 95668115193886) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 963880284776317062) (lf 666607513789169672) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15369543845) (lf 9076734924254977064998) (lf 15369543845) (lf 15369543845)) (lf 3162479)) (node (node (lf 101716705222823) (lf 15033761888) (lf 101716705222823) (lf 101716705222823)) (node (lf 130305886822541) (lf 7674485122781442850828) (lf 130305886822541) (lf 130305886822541)) (node (lf 64329148440629) (lf 9076734941847163109446) (lf 64329148440629) (lf 64329148440629)) (lf 10940039198)))) (node (node (node (node (lf 1335443) (lf 878307491996762156) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123400) (lf 7896026213243641315372) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535523156041) (lf 9002803818478277361676) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880247) (lf 9076861061328427384936) (lf 16577880247) (lf 16577880247))) (node (node (lf 5167620109) (lf 954875284275494988) (lf 5167620109) (lf 5167620109)) (node (lf 12416622757) (lf 7896125296833490157620) (lf 12416622757) (lf 12416622757)) (node (lf 1761481) (lf 891795194289324054) (lf 1761481) (lf 1761481)) (lf 3277079)) (node (node (lf 12147925139) (lf 6715425576528734748700) (lf 12147925139) (lf 12147925139)) (node (lf 4228309039) (lf 954875276826361932) (lf 4228309039) (lf 4228309039)) (node (lf 15101305041) (lf 1071984262045827104) (lf 15101305041) (lf 15101305041)) (lf 3457353)) (node (node (lf 53330676293663) (lf 9298059819944828796958) (lf 53330676293663) (lf 53330676293663)) (node (lf 14027399367) (lf 8707610875103090622472) (lf 14027399367) (lf 14027399367)) (node (lf 15503777959) (lf 9076734929752535203888) (lf 15503777959) (lf 15503777959)) (lf 3539325))) (node (node (node (lf 11074084997) (lf 864790095440904244) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 1135001672419491884) (lf 97318390243469) (lf 97318390243469)) (node (lf 15034097864) (lf 675618011578810382) (lf 15034097864) (lf 15034097864)) (lf 1711436586065756252)) (node (node (lf 5301854223) (lf 1597518) (lf 5301854223) (lf 5301854223)) (node (lf 65424633159703) (lf 864791189248278582) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 882795691481792544) (lf 1827019) (lf 1827019)) (lf 3260709)) (node (node (lf 10256777031044682629126) (lf 7896071240443822080028) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 614467) (lf 117661971955796) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 7674638258362913259556) (lf 1990887) (lf 1990887)) (lf 3490135)) (node (node (lf 95119098552453) (lf 11544100908) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560226109437932765320) (lf 7305793433487435923464) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 59930564993069) (lf 8560226100085774745656) (lf 59930564993069) (lf 59930564993069)) (lf 954848888547205148))) (node (node (node (lf 2617434119) (lf 100066497511478) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221927) (lf 8265006131814288850990) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916741) (lf 1153012773601722382) (lf 14295916741) (lf 14295916741)) (lf 17249050849)) (node (node (lf 5435940877) (lf 1135024764781297750) (lf 5435940877) (lf 5435940877)) (node (lf 4362543159) (lf 7527172407557188288576) (lf 4362543159) (lf 4362543159)) (node (lf 16980386013) (lf 1062946276330831904) (lf 16980386013) (lf 16980386013)) (lf 3522869)) (node (node (lf 1515671) (lf 117658213859356) (lf 1515671) (lf 1515671)) (node (lf 7822338331541218279556) (lf 1108015258960576620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 1153055656032239652) (lf 7852564549) (lf 7852564549)) (lf 3162467)) (node (node (lf 100617059377319) (lf 12886278208) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939107644646129676) (lf 9002947931467330224136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 8781587035567761784900) (lf 16040943791) (lf 16040943791)) (lf 864777994370547742))) (node (node (node (lf 11342520455) (lf 1008913531800387648) (lf 11342520455) (lf 11342520455)) (node (lf 97318457409704) (lf 7527091336166825705524) (lf 97318457409704) (lf 97318457409704)) (node (lf 12617996332616565440534) (lf 828743699054985236) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3547567)) (node (node (lf 5436219425) (lf 810740302372831260) (lf 5436219425) (lf 5436219425)) (node (lf 417835) (lf 8265096213702441074752) (lf 417835) (lf 417835)) (node (lf 15101321431) (lf 1062957271447273504) (lf 15101321431) (lf 15101321431)) (lf 3473729)) (node (node (lf 1302559) (lf 7822230222052832739358) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 792708304429383688) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 7305739412282139934768) (lf 7047274567) (lf 7047274567)) (lf 3539315)) (node (node (lf 128105521160359) (lf 7379481350381815316524) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854109071898132620) (lf 747674506507845644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852433461) (lf 9076843028238220197958) (lf 7852433461) (lf 7852433461)) (lf 94569275613228))))))
set_option maxRecDepth 524288 in
private def p25658 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4466180e118ba01bc0388bf71a9a3d247b74f7b80fa3de634386f70ede168a7bbce7b0e293cbe0d582b5027a3cbc0ed4f219a9601ac6a6806518ba01a469b8bf7009e3c827bac1651a913dce313859507c13dc63a786ca9e4306ac1c18f211edf0e0c2d14f6d800e00442a98f6c9ed709147b54f6d9aa6155c1228d4b1ed70fdc0574f699db21d9a7b3ccc30052323c7a7802501f2038469f8c5d1ecb090c7b1c17b1e353d8612881d89ebf17347aec5450c0d3d6e14b811c9eb30a2c3064f5780ee1ada7a6cf4b1e9a05027aac57308d63baa71ec3431c793d4e15f8f369ea3155c6a54f4f8056009c60a4f4d9e5a1c627a5c58708f60dc27a4c76d1e8f01f47a2c74f0d093d0e2cd806b06f53d0601d8f149e7f159c2d64ecd83523b3279bc1ab1e6d3cf6247837a9e7706ac0ec8f399dfa01f279bc58100be076a79ac34506e93cce0d58109056a076c798c1411e5f1b24796c7790d3d3cae03883788263070c09882ae9cf301dc73c4f29891a0dd25bbc3ad0c2315a42d3460b96ee2e3414c8b7c8bab184429b860a8ba3175429a85d09e4f0ee42934f258c6a13540508ec70b8608ec3cd86d18efa1b42791c5fb0bfe2c0a790c7670f1e3c7e362871303b203047814f1d8aee073a78dc09101553c3e2f5860898c31bdc3b74bf78afe16046b741b9835200c411b81b897eb2fd47878bf701e6318278cc09101a13c5e04880cc9e2b02440574f138bd61832788c509031d07b62ce81ec8deb0c0438286f48dc71e2c3714f0f81ce036c60e4f0d812202b2785c091019d3bb67768d9697eb03a407a80ff17e93c2615b81da9e0f09342f14f0581e2345a781c58b1e030cf41b74eff867a018c1b84efd9c721a02244c10f0912114235dc6bb1df71e443414ef988be130a77bc5a303b23bd671c87669de703cc6194ef181ee303a777c0130032033a22cc4590f321cce3c587329ddb36743148d9e9dd70d0c1d9804106c53ba62a785ef09853b9e1d885a69dcb25840ca89b29dc716342d44ee188522cda76fc3010df21e843764edd8c321e263cc86310cf319e43c44edb86760d3a5fdc03100722fea76cc78f0e253b5e0d481b88cdb1c243368ed58ed2168a31ec6350c793b4e07680fb01f2307231dc6350c753b462c685a69d9f0cec2ab838d069d17b62f684c29d9b0a4c2ac803503751ba6362878f0dd13b2e76580f701ba312a765cbf301d6302205ac5090cb502c6058800901693b0e76185109d9314143128658818f05ac19180c7030d181618d832e8c071814301854e9d8f170c3204ec58a263b0e1978ebf8eb21d6c38043e18a023afa1edc3db095a0f82760c4c70a193afe331865a9d7b120473a86b29d77012c1af4eb98032004c28380ce9d6f1a0c75ac0050cda19aa668c5b90799333e04983e7015d0df603a8345092a166c1be46998ad20d7206ac05300aa015c028804f01da03bc06a8c49193e336c667825d03663ac468486990b3a343c3168ce903ee0b1c0f246999d6234240d9869903da33a4166862d1a1d326e2ac81b881ab03bc076805300aa0144027834519a230fc64d8c9d04ba167c06a837d1d3b141c0c74cd181de03b4078805500a2013c74e8cdd1896334412e859f1d623a0434c8d13059a33ac3168d188d3306cc34c46c3868a1b0a34cc1f7058e07aa339c6c1023619cc34c4eb3891a0dea758c1b30b2607ec0f44eaf852e355a756c30f0626073a74ec04f068a3a72755c39f1d193aa61a181b1009a008a753c39b1d313a961f6843a8eef1e3c3bb4ea38aee01341b0470f8e9e1c3a750c7910d753a7e2f586269d3b123c1cf83769d370e8474cc5911d191b0e247839f06f519de33b86c29d2f02540674e95868a0dda746c34506f11ade1a28e8c8cff1adc289867f0eb93a2627b84fd14751abe74486ae9d27104c33d86b49d23097410e4e8f83da16642ce865c9d1b167c1bc4e8b836607b2394c4f5099a104c28987291d131e843a84e87824204b40114e85868a0df2741c3450b3e0df2740c1b30b3e07b273fc7a10e511c3608e870d0d2f1de434b47738f021dca73ec5eb0c0d1b7e33f86de9cf71e443844e798b3e07aa39bc7a10e6d1cb635287528cf719ec39646cf8f2e1b3a73bc7950ea51cfe3ad873e9ceb19e439d4e738e1e1d3c36046a78dba1e2c3534e718e121e443b44e6f8b6a17321f2c3e5098516c62c785a68b5f16bc29985b09cdb19f43ce4e6b8f2a3982734c0b704d5399e13a8a329ccb0f2c2614e438c6a390a731c065011200240674e618c6a136472fc5fb0c7d397618c8e449cb7391c1964e598df61a963cb86a49caf391c1954e5581960642729c6fb0db71e5c36d4e51868e0d242614e4f888a1172726c4450901392e0b484d902e90b2e165865c9c9318d417085fb065618f4723c7950df5306e0cd899c9747306c0768ba29c8b0a1c1624e4389b218fa720c14b031d38fe2b385a69c7b15cc1b14e3b8d7238e63c786c481a7034c00880d48ebf1be419547038cfe1c0a334c6690ebe14c236cc77d0db11b563d086d48217042c0114e37838608723cac7970f2938d637c8e338f421aba718c5310ece1e3c3af46ab863605a4137832f013a1c040bb867d8cfa1aaa717c169013a05dc08186a50f2e1a3a716c4f50a2538ae2a2853d031e05340a586268a2f05ac27b831d0309145628b84ab0a29) (q (ReplayFast.packedGroup 6 0x17627c4c08106fe35447e38f889f2308d42ad83d70b8d3e2669f8f839f822e6234ac05702121a52798c01901ad1a5615f847b1e623e3a2c3cd4d01020dfc6a885870d2a2e647c0c2130b5d1a566a680811aa20e146a58eaf0d2a3e02757c5691f051a566a68fb51a6e354404083851a9615a46a48f8900c60dfc6478f5b0a86163c6ac8f090d8e1e4434a8f910686011c04883630046114c23581071d5e04727adcd4d1eb635422c3cfb51fb22e640ae85869f8b140429345879f6a3f645cc8d371a92018c6a88ca71fa61b1c3c886951fba3f942b38d570ad2352c7e280370b0d3f767da8d3700c635246538fd91732162c7ee8d5908f63ccc7f2c161191d3f76040837f0b6235427ecc08106fe354403c82170b5d3ed66a8808106fe3ed45cc8fcb840216ba7dacd510b263d6e7ad80809f0f159c7da4f8388da3e0a7c2c5930b4d1bb63d086ed06013d6e1c28d4b1dcf15a4773458782123d6a040c587010201ac5cc8efd80e23e02384c5911f0d02062c38d5101023f2c6a887090b0d1d860d58f848e1302040af8d4d0ec234dc5cc8081009e3e2403e8163191e3e24653858b067a1a0c34386850f221bdc3a787090e3a1b2c7a583711ab211d42c78efd1f1e0ac474f86271aae14dc2d683b11fba352a7e2c5690ace3f146a54efd994e0cf434386f70e3a3d2c6ac858b0d0a1d3c36581ab042207647ec8d3e8ec301bc62e87611731020677e808100fe16ba77ecd4d173235240278efd00e601b469b8c5d1f12162c19e8f3b00fa093412b86870d0a355437b874f0b1a1c7436583711e123e3c23a8d5905623f8e2f185450c4d3bf67c48d49009e329c77e8d3700de3e027f0c583081e3c027efc5450bc53d3623d82b91e993f762af845706a13f6e6478d491aae0abc14b845713993bf603e8efd1fa70ad47c745879aa2161c5cc8fd71aa2161c5cc81651fa53f661288f7e9fa735341de8f991a9216bc0308201042634dc69f81ab0b160ad40ed86c90ef21a7c0b08cc3191e039c079810918ba30547e9813c9faf0d142c883a906f13f460d98e789f970ef47e3c2150b5d3f0e1a1836289cf139c0be4fb78a6a178a7dac62b1aad3e6e7cd8d529f570ef42d74f9f877a02227ccc15d194d3ac62c98201076a3ed2753c78f0d35161e6a88fc31d62161c7cc852d0a523e7c69b805500fa1a143a786cb03b23eac6a9855b1d4d3e7e2c881ff1f6e352c2ad8f9f1aa53f0e6a48cc30b0e3ac47cc80e101f2317469f8fcb1f9201f469b86850e9e1b2c7df8f09194e35647cc8591068a14b4294849506f60e6c6a5855f1aae17ac31382b1059a34dc02a8fd09f7f14b42948fa5856a076a790c343008e3e9278fc46d08de3efc6a542a7854e11bc3064eb19a9a3f0c7b380570b0e14a403e8f1f0d0e34dc37b8eb10e3a3c8278fc05700fa1a043c78f1f18ba3f1c0488f909f9701540288fcb1a6d3c260d58f088b8f16cc2e34fd5821205027e9c17f1e15161e2c3805500a234dc62e8fc91f853e4660a80ed1985176610885ae8b0f161c6a68f990bb235647c88d371fa63f346534fd38b1206ac15f8fd19e72076a7e7c68100f93f362c883451f993e662c88345005a3e627e6c3a51e793f2e62e8fc984ba3ac22c3cf670bb2356402b8f911a6e161c66180e101da317460a809100fa3f1e0d586850e9e1b2c0ec8f95849a03427b8cf710e353e467e18eb104ba3e0662e876181c2330a2eccf951f86163c7c085651f2234dc02a85d91f12015403e45d98d061a1c34287910dee1d3c3b0871d0d9617647814fa587ee0d827c0cf811f293e361fa83e909853e1e2b48fa49f033e3469b80551aa63e2403e86851f021d3c1588f869f8b115c6ab4f8d9f1a3e566a68eb3868a163c1d28eb29f1b06cc6a9858f00ae3f140f48f8d1f1201f27c6c24d00ae1a1c37b871d0ef63c8469f80e318ba098c7c64f219e423e546aa85831e013f160fd8fc39a7e3f0607c8cc29f7f157c6ab4fbd8b2216a23c2c6f70f093eee3c887610a613ee60d981ea9d4f3a9c6a54fb78b220e6c7dac5690b593ece1d885ae9f6311c4153860c9f5f057c6534fad82c6323a7d5c24d0b2215942d482111a7e09447c98d549f3f15947cf4fa983560154784c5891e113e9e2da85ce9f4b0e6c2d34fa3859207aa7d0c33b005a0d427c9c5b50bc53e1e3658f8e8bb3162c0d581d9049a0cf42ec4f8386863e1a2ecc58f1f0615142f285310bb23e4a7cfc1ff0b513e767ae85ca9f3717ac32186069f33352c1cd83789df73bec3844f978356162415f81da9f2b3c8412e8d55081e31727c3c04b1f0d3e4e2f18d549f2307ec2d44f8f8356162c0ed40c3827a00140bf808b0186035c62e4f8d9aaa16cc2c185da9f13009401680291f113e2e28486589f13323c6a5846d068615a47c3c3b106c53e062c78f809f0b093c0ec4f83867a06ac2c581db06e20ac423a86269f03162c0d5833d0d061a1c34287910dee1d3c3b0871d0d960dc40ec8475049a189c2a285e50bc614c42d98d549eff35547bac64d1ab53c8612f8eb097ef3c846618bf71eea03841c58c5d00e235325fbcf2117ee3dd65cc8f551aae18bc7ba4bf79986013c0708c5d00de01c40368d3717ee1b16362878f1efb1d9c2d146c583561b140ec824d1e22034a78fc1ab1e3d3d2600380170ae611ac1b14f21809e352c7908b99005a) (ReplayFast.packedGroup 6 0x191619e8f4c83d706cc0f581e9056209747b68c5d0e3206043bc869f02790d8e6a480811a7e0dd469b81b30186330c193862d1ab216744f281eb076612941588d4b0aae3f6c1b187790dd60b8c14585d51ab619844ef440f9ed2168a1bac0810afe030c362862f0d9a355c37b8f550ede352c2ab8f6e86c702042bf876b0b45022e64781091a9202046a6857f067a030c661836303f234dc0d586c50c5e3cbc3638d5702fe06043c88f5518ba19ac6a58037000a022c06743639a7e0d8c1ba8cc301ce31721bac13501223c440674363998603cc60a41ed83661a2a061cb990102030c1bf83910716352c6a6834303da013c02a80531a6e329c2cf8f3c83db2e6404080c30722352c1a1838b1a9a0dfc0f6846d00960d8c29985731aae0dd42468f8683db2e6404080c30722352c1c58d4d06fe07b424783431f8107b65cc8c8f081e0204061838b1a9a0dfc7c18d3f194e04243228475091a35640f681410d3e1de43648f371eae34da322c0811732030c1c88d4b06fe19147a48d570aaa2fda322c0811732030c1c58d4d06fe0e446a5834306ed15f62cd8f28881f35245cc80c306fe02041c88d4b0716103c6a6452d8f2e1cc2207c343010218bc3168d571ab23d24246859b06f50a9e0fb8fb0854317b4261810f08a107b615882bf1a6e07dc7e840c3810207b4061848d1ab218b46a486291ab6355c1508645093617520f6c0c31f0634fc5cc81ed054e01543a381f71a6d0dbe0d5825703b10a9e1538ca702be07b21a8c45705930cec1a842a786de35645cc81ed059202043148d5700fa103c014853f0a660a9c647436f8592030c2cd840e8593030c04086870d0a1bdc3a7876f0d960b2469b85811ea63cdc6ac82b10b363bea164c6870dee1dbc0f680c3068a3e0c69f8081036601dc2cf81f706f639e41cc82c91a9635642ab857c83db02046a48f331f0634fc5cc836f00aa014c0288d37194e317412e81ec86df030c2cd836f081f030c1a28f831a7e2e64040807d005a3d3c6a583990d360dea1b7cf831a7e2e64040840f00aa014c0288d37194e317412e836e881f030c04086850e9e1b2c2078f330b3602042968f7505620b346aa8d370af6076e0d581da881f030c2078ca68d8b06ac2c08fa4881f1a143a786cb0d0e1bdc3b78345010218b46ac859b0a5a3dd41588d551e6e15ec69b807706f60e646a581e78aae168a061cb991a9a015c06180810afe0cf40f38475081e0dc20f3cd4d01863ebc0f38d591a9a030c5cc8057067a3d2c207c7130f1e1a0403e80291f59079e6a681e702be030a0f3cf831a7e353406181e71a6e103c0618b9900ae02042bf807d005a00a46a58c8f1eb6355c2aa8cc301c21b1462e440f8d0e1bdc3b780c3010215fc2d185510aaa155c6ab8d4b0bd611ac150860c83cf329c6a681b303ee0b242ce81eb03ce01bc12f8c5d1aaa103c4f689d70276062c4b240c3818634dc6a48b9900ae3c7c3428d510e9e35643658f089e3f3d9c5cc4d51810215fc34386f70ede02043178d571e3e168c2358f50818735240408f33018635245cc80571f0634fc6a886f70d0e01f401680291e9e352c647846d010218bc6ab8d5b0bd615cc30382430cc20a126a8c59d03661c747b681e900de31747f08f7e81872e6402b80810afe0cf4061847506e21c4c3c786811ecd030e04085a1043a35245cc80571f0634fc0618d510dee1a1c7b3c0571ecd3f1e166852c9aa3020438e8f6d06df3ccc0f6c07303660b340f640c38102168410e8d491732015c061807d005a00a47a78d4b191e35447998f831a7e16741b7852c9edb097412f8c5d1fc2355234dcf6d17ed14b6040862f0c4e17ac6ab436f83be090c040862f1aae356c2f585730c0e198414040c38102168410e8b9900ae0cf465386870dee1c747a58d590b3a1dbc6a4857f0c5e355c2f586270562078c0ef80c31aa23c7a061cb9900ae1a1c37b871d010215fc19e836f0d021e3c34d876f0d061e443358ca7191e00a408480c30a5a168a7d8c1b31f613d9e7b3807c9ec306ac7b04fc180ea0dda7dac62f1aad1d1e02a8fb5036634da39dc73b0f161d1a7dac05500a634dc6538fb1858e39e27d1c5810ec13e6e2ab8f898af6168a7c3c6291ab13d6e2f585731f611a2e2ce8fa2882f105c047872b0f2e1a2a77dce9f1df53cce3168d589e3f02042d1862f0aa2154c6ab8f9b1ab53bf6014807c9df7355c2aa85a28afb15f42d14c6198c21a1a6a9c0291ef53546040838b067a114c2368f1f1a9600b41a886959df601f22ecc0751f99118e23184c2892b0d1403a849506f5161e02f8f3286f316441b9c34506f102061b98d510b2202041bf83450b0e0de603583788b0f2e641b98efd06e602041bf8e991aa10dce040837f1aa217645cc8fc71a9a161c2ec8b9900d234dc2c5806518ba019c653804f067a35446a48fd30d9a1bdc38e86950b1a163c6aa8d59081e11ec1b946959aa61a5469f4d538bb22e64040837f1f02354234acd491aa2354c6ac8f870d29354e2c3804f1a9a17645cc8067194e01a469b8fd30d9a1bdc3bd806518ba093c2c58d510d2a15946a98f7f081e16cc2ee469581020dfc2d38d508bb3161c6a6808106fe35441c28d4b1e923abc6ab8c8f1eb6164c2c78d371ab218ac6a485d91a7e1a54653806d01c631722c3c5871f1217666a8808106fe))) (q (ReplayFast.packedGroup 6 0x12f6109820f1c3e372c1c68f5f1bd5110675082dd0375090e0358fd6810b05946e5403d80ca1afc10981f9041e387c6bd8dcb0af21d1c6f580851eb602143a38deb0d7e08146ae82131c3e090c61d80310ab215e41078dcb097a3bdc01e84411c2d1d961e7843a810b1d1c6f586bf06fe021425e47478d7e083c6e582131ebe387a35fc0650d7e37ac02083b301111afe3a38025007e00f401d8d5d193230ec2b1867382ca05746e58d2919720a4c0b881090ce606ea34bc6970d7d1d1e032808906fe12f2362c041076a022225ec065097a387c1098f9e897b0cec1218557187600cc0b0816502ba32646e58cb9021212f46bd81ab00be1b143638e7b1d6a026e04d8eda897b15e41218765097a0ee470b45798af216043a38d7a8883326476686c10e1e3b6c1e784411e97149471442438486385c7a581f9041e08146bd8d5d0b023d9c6f5838d1ea13d9e6e58f5f9eaa3d3e3178e249e9700ec03280891e960ecc6f54f4b9e9e3574032803b01120dfc1218e171e963d446bd85790e8d3d3e032803b01120dfc1218e17012208fc05781cb0a660d5c3a38deb1e9635ea121c09100ca3d3c711857b00760ee43b280891af6083c1028dcb1aba3d7c6f583ef04863d027afc0651ea23d6e1c18e0302ba058474a8cb9193211d42c34f51807215642d187691cf63a8476d8ed7079e08ac7a04f4f84c203427a6cf431b493d2e2c08ef7097a024404481e70ece3cf41d38e029e87098478c4ef7807612f66ad8c3a8807160477b43fd87fa12f420142518b16018c12884050f2d3cf62c580631c723e540ec4ecf84c6166474541e984c607a26adcd5b1a6d11a62bf87690ece39ec76c8ecf08463c02231c46908c53cee084813c9a8b1b441804d398a221a343a945dd9a7218b46a2425384a6177279bc58d1f253cce2b28ee29e5f0f447674f2b82120ad409e4f29849a08ac13f4f218aa23b8a78fc24504fd3c7626f864a9e07017c3624efb8b2e3a1262ec05b18b93bde6ac8d4c881f103c7804ec79db23b1a77ac50903213b1e3b381e68247048c0884d37806634da75dc55f0591352615a8d489d5b080403480889d4713ac0be4e8f89820fea0c6c509031938f60fc80690f1d11c62388e3c9d0301ac74a4e798b1e16aa738c6710d95397e2b285aa9cbb1da40f34d5b9ce2079a6accef503cd355e73d82c89aab38cc0c24d518afe3c026a6c05b1f45352e2c081d89a93259469fcf7117ed34de1e98ece8f2f1e5c4b24c5d98ba162c127879699a3140c0c84cc38cc60ce264dc4e102f91e8626e85268f2f1c7434d81d88f1f097c0f4c59903d1046e08d80058d2e00123c5c59f06f51e0e2c8837a8f03133428842a19ca20a823bfc0551e7519162c086448efb154c2d1434f86760d3a3bcc1b31d1d1aae0d086aa81170d0c045476580de1d2a3b1c0550ec11d6e02f8fbe8eb3018c7e9474f8352326a3a6c6351d8d05d60b48174830f05ac0c341b7835206da0ddc1a9037505de0b4817682f305a40bc417382d205ca1a9c33b06a51d2616d8e5c831305ac0c4418582d606120c1c16b030507760d581dc83ab06ac0ea4371867a0dc20ecc1ab03b1075e0d581d68e0b18d472f463f8c6a18fa320c6350c811b9e38286e68d5b1c1435646938e0a1a4a392c75b0eb11bde3ad87248ceb1bdc33a46878dee1a1a338c74f0ce11c6e3a7871a8cdf1df433747238efa1c8a38fc77d0e3d1a463be86908dbb1e2c36e468d8f2e1a32344c7970d111c863cb87208ddf1e84377408f8f42023a370c7a10dc11d163bc87828e5f1e0439746678f1e199a2f4c77f0bd114c63b285308e871d8c29844b78e9a12da378c749096d1bbe3a184b68d1b1d1425b43018de20c02344c6ef0601023e344808e8cdf1a3404740058cde0012333c667000919c633880048ceb19d40024ca78c8615b47af4c8f8a8a173262ec58b00c6101c7804c158b2e3cd25fdc05d1fc12fde0318f8e97330d1479549ed83623c720dcc55d037112261a4848892cb018c7814791806a2fea3c2c34719a1031e27e80c68edf0d0c75d46c383623ab234cc3430d311a2e03a86c283d306cc0f443cd868e0f3228bc19f0a2d073e0d881ce839b06c40e641cb8362072a0f2c1b303c90d7e1a1835e86cb0d0c1b2437b868a0dea228c34908a107260d881c886c30d0c1b0435d86860d7224ac59b09290dde0378fc882b701dc74040c386863a8a045c3ef06c102061bb8d4d0116018c69b80810186056c3458d488ed7050c011474b83f202221bbc0c30102019e0338345074e123c1bb474780d206cc0fc825d03d102063a580c3010201a465380610e8e35323a5c0c3010201a404587478b3e0e9c746466b873a3a32040c66b01011a7e25b83010d3e1d2a040cca71a6e3524040805f0116030c3758f328e7700640554731874e1c4e03586f38b2e3a3235bc3a700d61ada375c3a7068a12347a146cd8b6a172a345c68b01011a862b78f208d3f1d6c379408b8116058406141ed80d207f40f6469b8dee1b32345c62d1ab216742488fc68d0b0f2c1ff434f806602841a7466b82ca030a322c1ab04a23bda1bacef50b45022e06181651a9202046a680c301160e0c6a58f551f690d8e3c286a08117030c0458f9883d712dc39d8480811735246478d4d018604243228d5906ea34dc034808b06c635342ce81eb1985) (q (ReplayFast.packedGroup 6 0xf45f7837f070a3d2c2d5468b805a01f2343c5591f1115e624783990f1514ae10182a5039910260268fc284a70f3c336405180a2054676a8c3a827f122c24384c280a31cc470f803d17de01441bf839307160e4470b8e031bd6011c1f78fd301860d7c2a885330ae63574229846d0d1638940158c9919720a6408481078d2e06ea028c03d17de15e4701813f00a6015465c8d7b00a20a9c7e44051807a2fbc09f805118f21cc470f81071aba15647ba8e230af6372c2d187691d421d3c766822b1932010c7b1413f8e62387c0838d5d0ab23dd4711857b007a3dec5f741079eea00f45f7810718f2014403e810718f215e47018e230e62387c2bd86811e8a3e0c3bb876d1b4a079c2d18deb0a5615441298fd30812385a083c04503623dd42bc8e03068a1cc470f803d17de02440388023020e3c2c0bf8e8300fa1a0471c8ea70d0e11d40a8813f19713a0e01e8bef00a6015465c8d7b02a23a0a343c07101a23a14126859f0d0d3e0e01e8bef00a201143988e1f1c461a0471c8f831af6095c6a54f758af2380c01e8bef005600b46ae8deb0aee3dd47e9c397011515e601e8bef00ae388c3988e1f0af615e401280471bd6155c7bd46879a9635ea2bcc03d17de1a1c2bc4f838e62387c11f81ef03960b8c2ba8f4f1b951a1e01e8bef1a523e0c70b8fd31c4600f45f780570e62387c2bd8d290d0e3c04206840b06e23e0c70b809716ba2d7c03e86831cf63f6c6f583ef1e1a0c4478a4fdb8aae3ed27ecc46d0edd1a1e7c18e17007a2fbc02b871d0d0e01f401e8bef1fa700ac0168d5d1bd63f362bb83ab01153f2e38e868700f9103e2bd8405081d1cc601e8bef0e623f266d28fc781f234a27e0c5631db63b5c1e7822b1e293efe2b483ad011511c602584708117011c0454fb585923b6c26784450de30f7439186f09ec316147b04fb1841615ac7d7c2a303993e6601680291f313e8e14a8fa29f5b01d474c4fa58ac63b6a1d0c59107413e8e2b081ba8e6300f45f787311d5b3ab461d45bb879216ea398cf750e623bda34bc69702393e7e2c281d88e63388c0fd8d7b0b0a00f45f78055040e35741088dcb0e6207647b6824d04ae32e47cf8c788e6300f45f7802b0d963d1403e837f0e623e8c7014731807a2fbc3988385008e37aa7d1c03d17de16445cc85798af231e27cfc06d1e313e666f58eaf19313e3e7c18d289f0f07446e58cb905aa0ad44ea4f83807a03ec5f74f75807a2fbc7afce1701f634a27a5c5691bd516b62b585ac9def0edc2d74ed5807a2fbc756c0ed1a510e861d08b989c53176465c435186a2389211ec03d17de0e241c28e1716ee37aa0e4c23d053e0722398c03d17de0dfc1c483851da91ba663c803d17de15e60708d2885c70a7c77b4085870e168a01ec03d010901862b484a31dd500f63988e1700c231e401e80eb1b49018603083bd0af200f46d280651c5200ec0448ead02c234a41068d7b02ba32641938d5d19720a4c15a8f6d0dd20b8a714c03d1b4a1cc470b80f718751cc67a58061077a10fa336c66d1db5018670f8e2900c2385c29283b9087d01863178e251eaa37ac01e8da50af20e340f38d5b0ece30ec39883a71c0601846bd840318f21ade03280911e7901861c68d5b1876079c3b38ed91ebe3c0403086b68e6318bc7128f551bd615e41c68d5b187600ec3988d5d1eea35ec0348f7f83e602227bac62f1c4a3d546f58579071a079c3b38e391eda1ada398c5790c5e38947aa8deb071a079c3b48ea11d9a058464c45798af2387c2bd857f1c461cc47014579877a15e47e58d7a8af30ef42c585789ee300c41188ed69edf00dc14981ba9edb017c15a81da9ecf149421f4f5f8afe01a420284071c4631e47a881e903e635727adc5750399051e0a38110897b083401f84bc9e7715ac0e54f2d8b3e19aa795c7110cee06ea77bc24703913b5670b8deb0ad2022a38cc5811ea11afe339874e897b15ac09ec1cd0616072a08dc577039900f601e8c79027a0dfc25e8d7b03f201a435f8089007630ec046803f1aba06a40c08deb067600940b08c9902ca05746e58d2919720a4c0b880590212046a35fc13d06fe12f46bd81f900d200f463c8e17011200ec06f8c3a827b04f461d803d0d7e31e20c0c041075e022209ec4bd1af607e4034803b01120ecc0c0813d0d6f057465c413d807a31e425e8d7b1c7a388c35b8e0317f61c6479681611932042409e41819bd612f46bd81f900d200f463c8e3d1c461adc7018bfb0e361db42c182b11f72164c0f38e1e827b01740c0813c8d6f12f435b8d7a931308fc0e54181830234a225ec4bd007a31e44c483a70772380c70b840702ca05746e58d491971262625e81d1007a31e40b28dcb02ba34a465c82d503020ad40c589888e8f1564339cea11da912f63398d5d097a37ac2b181651b96058464c8037052606ec35c8ea7007a31e402d815d1a5232e40c08f2a8ce7058464c84bd1bd600dc19d837f02ca372c01e8c7900b606ac01f8205011205740358cb91a52380c08482b503020e0c79d8e1f0d3a15ac75a81cb011a08fc61d44bd86fe12f470b803d18f219cc6ae80c307de30ec35fc0db1a5119ce0b08c9906fe12f470b81651b963d547128041006a15847af8e1f0ad219cc0458c3a8af30de470144bd86fe12f42bc85af1c3d15e61c68deb1eaa38940b2862f1b95) (ReplayFast.packedGroup 6 0x376c5ec83851bdd38a61c0838f17652fbe71885a289cf15d40e741298252139a3a6c4c917de1d3260dce2918362b9276ac1df05a938963128e2494fb0b8416f8a7c9da3077c1334c3b85c230ea767c4df0a02197c2934ebb8bf617fc58b4e299c522672756c4cb0e093a7611182711e4938a60ca8307129538960a782d29b9715c40e5417982f21804356879f1b95387e2f784509c2f1e247214e038cc63f126f5c1df04ce19341684dcb8b86135431d4da589aa1d32393c7030e4d35ee176821687bb0f0c1ee4d5d8ade3f0a6abc6e10c321d2239ace570c7d1b7e36f87348dbb180436e4d539c8e1902359c6e30d65318e0698c629a5311340884cb98d5a1cd264cc7030f191b7614e86dd0f3218fa61dc5ff0c612dd607c8b74952f17e42fd8a9697df1e74392850c96bf13443824b5d8a0639023bbc59b1e691cc63ca87048dd3134434bc5f90c7d19be2fc8e42890b3dcc2ca8fde878f170c4b1430188c2130a15ec369090905e626780a3023205e215dc4a3164908f633182f3067108b637b879c826f077c13240d780ea3a5204dc5631ee1014603e81a9067a1a0c3408ea11c723b6476b8bf71e020dc411682bd057604dc1808eb5078e19ba01ec0510dd2026c14f8e0301ae08f43bb86970b1a00f45f7807d0d0238e439885e30a6a169a11ec0510dd2026c14f8e0301ae163411e49d98ad63b423bbc0d7007a3e645f7410b80da042a04dc0d70762026a398c6970dd2014412682631af61bce2c581d882a3183418786068137035c04d85a506fe01442c686e9007a2fbc6f5802d0de636941308211040e372c6ae85630bc615140a886831cf63a841648fa30376114c7ac8e2482a31a5c0a846f3807a2fbc06b83b701fa385a34bc0d7007a2fbc02980571c51035e028803d17de035c027805300aa015c65c8d7b1c0616643bb40d781ae380c02885970dd201c4742849f053d035e01e8bef0d2e00940168029004e37ac64c8c3b02c6035c6ae85771c3e026c374803d1b9618bc71282ad039e08fc10f806f012215dc1a181b10046047c12381ce8daf01bc767469781ae357401e8bef013634a434b8d7b03de1b5a34bce1f007a2fbc1c580d71aba054434086971c72026c3ac8dcb04061b5e07c8da48d2f32e434b86d702be372a36cc06d1e62055236bc6e900da00f45f7809b00a20b6410f8f431d591a5e06b8d5d013607bc6d2803d1f8e2fba0a8c03d00fa2fba06bce1f01361ba405b80510bae00f45f78b5d16be06d401580d71c06015c1c5815100de35ec10d826d00fa156401586830d023a8471c874f0376352c111841682a3054401e81b501361ba402880911e86086c13180d081af06d404d86e900a200f42cb80711d0a3b5461d80911e86086c13186971d3a035a34bcecf04c6054c06b45ad8d823d1406ac0d500f9105e2c080551a96094c0ed42a38dae096a129c287063e096c36c8300839b15642d1409b80a21ba404d829f039a0e7c70b41cd8dd201c4028803d17de03c407e8f4d1875026e01e8bef1ebe380c20b809b0ece0a8c02886e903d235ec2c581cd076e168c70f409b9c06105c15180510dd207a46bd858b039a00f45f7809b1aba00ac02a8e3903b209340698f8f1c2e0edc1d58e1f1bd6142432c852504a610f220bc09b1aba156470f8f2100a10d462808658854727940e6c6e900a200f45f7837f053e380c1c581cd1c3d0a7e03886f2839b01442c686968137014401e8bef013607341bf86f31c060e2c70f858d0b59073604d8051039a380c2cb86f3093e3a120e6c051039a3dea114c4571d7507361148f750452014437481e91af6162c01e8bef00aa00a403e86830d0238e40ec824d053e00f45f780291cf60d4404d86e9039a0024068422980a21ba40f48d7b007a2fbc02a8dcb04523264014807d0d0639ec1a8862f1c4a0a8c2ab8deb009a0aa40e642a380a21ba40f48d7b0b16372c01e8bef00aa08a46a98c9884533d2c7a7409b8dd201b40388e03007a2fbc3988e1f0716276402881e91af6026c70b8229013600f45f786e900e2380c3988e1f0716001c02881e91af601540e685510aee15d46f583bf1c4a00b44e5807d0d0617fc6ab4229807a2fbc1c5858b00aa0a8c1528c991c4a00a42aa807d1e8a1db4042409b80a21ba40f48d7b00e2380c01e8bef00aa01b465c87311c3e0e2c7c386cb17ee08a404d802d075637aa04dc41d007a2fbc1c5858b067a01540d58b5d16be01f434186811cf63b644b2837108f204dc1d58eb51bd60f1c2ab809b1f6908a602886e903d235ec0388e030b1600f45f7805500da32e43988e1f07163e1c36581d917ee107419e81ab016e175c5ae89e11f9201f434186811db20dc423c81371d6a34a41e3822901da105a7e4c03d17de00b40138deb187615dc0454f87807a2fbc7a2807d005a009c6f58fcd1875276602886e903d235ec65c803d17de01546e582d51f0e1d6415a8d490d963d14253807d13b200b42148deb0756385a398c56b0e6107a603781e89ef73dec70f4f079e0e07627d8c53f1fbd0fd602383f506c13e261db85a69c5338a47014f779eee2592204c57708113e0e0248fb09ef715ac7714f7582c632627b1c577009a04f21a8c5510aee15d41a88dea9e9701242ba82ad03993a0e39c847c9c47011c1af4c798ab23dc23bbc48f1d091cc677180508d2f)))) (q (q (ReplayFast.packedGroup 6 0x23e2843ca070dee2462842c1431a51254e51d86f712a528c62138369082525264a486f71461420e0698c44a10338d40c2507d91f241444ae50578646061a792c0cb1e4941563328f8aa0a73694116865695ef02fc57b5051817a0c8c82050439cda390a81fc19101224182795c5091c81369e72c832e9a5f38d41974c8d9c6a061a32bc4d50b86410a154cab50552195a3bcc31b063a25d232bc35714f2181437d86a50616414a311c3cb20c116a63bc806f1de90d5e1398a78855714cc7db42a9a0ae2ad4185904d06ae199415482ab0b4a4142155c2ab0a66195c32d85050a6e189c2a8837f0ada15d42b985a9050a077c84045a99b4e3cac2e18a488553199432d84f1016a195c185904d06fe0aa42c785a9207e09340ef82671a5e335410382130b0a332c5c8802b0efd0aa6332830b05520aae67b8d330c5e3492154c65b09e202d432b904d0552188c81f42a98cae17ac32d8505049a189c15882a9055633946978cf71a4a332c64682850af63b340ef86b919aa075e71c81d69e4b03240114357956a415c1858f250cca41f482a83570cca12945a085f91a650d5e1ab8551079e41341bf85750ace3cac142825f2103021c10e50558bbe1784185907b0c3e2b6416f9054a0fb1994185904d1f161964278907d207d41fe51d80bf12d941f683e82d0a07f41dc19786f91c6640fa83ec25f19c93cae6a38d8d1f4a00e4795507b91d223942a74f25861641345968f25149140fe59c903f1365415e82b8ab4a0f3136437b8e6d0c8141163119044a0ef0c7418c898aa0eb09cc13a8a069e77011479d42cb8a120b2c0c75073808a3c6a632c0d320c63192835c31b20d541c637d906f8f2a1ba2836ce5906613b2e7658c0119ba037c622506b86322962834c0f11801419e29b85330c4d41960698c5520c7418c53580bf12e9418e05e80c1134941860c7819100da034282fc27319c941760238364a0b709cc4e15057a0ae2c2271dce3b0375416621e8da0a0af0b641859055a09a0cc437d86a520a7292437b830d12c141461428ce4a09f02fc27e8186a09b09d4524504b8a121972824c5e10a9d411e1398604a08b187c2a7504381420f7621183dc8477170c11d504189f6061a2ddc5df0b7540fe05f81869e4b3694792879f05f21c0c1974989808a262281ec4fb030940ee26083f8838b071411046f789b23c8211dc0a104751b4e37b86d288d306f411041f1870211a20e4c1f1039140a67c3903ca04313a481d501f870e407a3bec5810ef93d3e27a8f4e8b5b00c42d6440f870e103a042c57f0109356e1c68d5a88070e342014e4d89e639327e3c56120413c0602b8f009ed710847e34761808e3daa2f4c05b0ec105b631b85e8811f05b4047502780d6409a7d2c0391f491bce03186f2845300dc11442e3808a0b8a2bcc0750af115f61a2857c9ecb010c7b245718ae240a23c5c0770f1527b602689eca07b142405a8f8b1c821654313503b87c6130a37ec4d70df940e60ef82cea06f09d4194503589a63c82816c4d720593af60a582e72066063413187818cca02d2046c4f30f0100be75e8184800b02340178004a067052c167503189b205da817c53f091140b604f8176a05729941398ae48e9701a43a54dcb807e08146e55029808a09240e74f8f89f211147c7847e9a9701546a5502787463ffa812c3b506f1408e01c85630591408614c81baa03f018c2074fef8ade3fba1bac37503b14076115874ea0370bcc10b4e738ac639ca80bc5630072405a80cc08902ca08623cbc0630f2d39ce01c8e72a02f08a414c8f2a9e0f162c0318e391e0d3e7601c85631f4a0b241e784531f39405601c85631dad39ce76d8e731dad3fa61d68fe89e8f3dbc7a386c08f2f162c3cb4f6f8ac63dba809c6b91d4e0502808c5571db51d8e2c58762a01f0e5c7f4500d848a0fcc05842d78c4a0b5a805c5991f251fd63fa8197033e1f223fac7b3033221fa3d2c7e10f4a06943fa5009a0121f840d087a4a01306540cd87b2a00f16542f14dcb8482372a295c5750a55041e2b08299020d40161058fbc8b5715ac10385aa8d771aec7664fed8ae63fb2780c3851e01400e1088ef6a00311ac3064fff80760222163c26101a5079616381e49ffb129c24e8f349ff738d41964ff98df60ca208ec4d90c810016002811c9feb165c7c9409b8072158c7fa809a9fc315bc02083af1fc13fde1dd85ae9feb39cc76d47478e8e31e27f6c3ab1fd93fce2c7865c9fe3082c77b42ad80920ab27f7c3ab07da3fb6235835c81ab0b1c1104027804e03527f5c0630c890dc602b83709fd315bc7f04fe78a7a173a7f2c7ff013a1e9a7f0c3ed06c13f7e3f8819710f516b62d681b89d57165c75544378a4a10da5bbc58d16ed3f763ba870f1db53d0e27b8f429fab11d415880531fa9318663081e69fb70c741964fd3846620ba47ac1a711e91bf6051817685830c64160832d0dc71b8c37e44e783660992156c2ad09cd3f261a1834707f13f1e26483dc97df17042df8bee9f8b14fc299860c9f6b13340d18f209f33052c0c54f8f88261cf633d873c9f0f141c0a6818e8e5b13340d18f210e5a14427bdc42909ea3dd626681a31ebf3c847acc72d0a253d3e0ce80bf0852061c35785149e9b145408186930eb93d0e0c38f318d5e1442790c09d02ed23d60d1819d11e938c60d187b097b3) (q (ReplayFast.packedGroup 6 0x1a947908173095a12ac2578115022e2b6418c8287051e06b411280bb031a02dc081810116360dfc36a86132096175c1518eb700aa014c16042a3867a106c45c40bb850e0cc437c86e1049a04d40a681490e920b04309904b0bc23a1405d8ef504c2336a05dc33d145502e61548ab504b239c415181df0d2241343bc82ed01720c7419786f90df638cc3528f210956061c0c280b7026a09ac3268ed4817339c4158809d04b209343f787f305fe0cc46018ccd0df61a9485f89a502e6311c05d80b9022a045c75a86c703a91a4673882a90ef22ad4826809d11451a3e34786910d4a1b3c37f8173065e0cc414990f291470b8419886fb0dfe1a94348908d0296063405b8103094a2c6a3bcce7116110a8e4fb896105460274058909c854739c415187788dab027418c90370df61a940b980290df21b841438b4d0e92045416181ad044a014c03e86830d023ad471c852f03b10a8e36a809d1ce209b41518b0920ee2b6487882db206e1bec5a68c1319ee42fc107820318aa2e4466580e5045e346c1f98d2a8dab39c436a8779a09a339236ac2a9156a39c4151809d18260bb467b90bf18aa0b8457b899485ff0b844ca42a384b2096e05a82611de9096652482590552096c1518a5f12ea294418e8a6b209e38cc17f428f813a05a414742a384b6096415142ff8df20b8481b42a3a0ea0a04151908b21050a8e83a8b51169e088c154809d18023c5c62280bd130226543bc828f94761bec81b82ff051d096e151825b12c10a8e8598a7884b70aa455a825b14f10a7608c85ff0539096e12c88a30cc2096c19189b284b7418c1118b4d04b61ac42eb89b30cb613c40c3425984b2292212dc223169a0a8a12cce7120ea0aa4140850904b2240c49489191282088c18d82e1206e335c37c8ef50daa1b8405b825b0bae412c30982ed1266428c3a442598552096455a4e8985be2a0a12cc25914f13516170832884b339c412c8d4506360c7c4ee82ed1581351616c822320ea2d3437d832916112d3604e86a5147612bc79042599ce20a0483a825906362c2212cc223013a05a466b828f0d4a1bec19789dd04b23bd2147c09d02d23c840b984af051d096611186a305fe1b545a680b71e360964022803b21610a3e149828f1a8a08e2738c309114528ee0b486a50d9e1a240b98291852208e2451c8a3169128ae0318e710de5228e4b090f71dba25b44518a21055228541908e6b0d624252451cedd21ee25b41548a151146281e18e90fc91473b7487b88a3140e28ac1548a151cd61ac4174896d1d1241fc8689038940f43dc5038edd12da0aa450a8e6b0d62031c51d50fd9cd61bec87dc2e1065943e613082809dbb3b745a442ff8d461aa437686d105fd3b767958edca1ef1bdc356879f1cc243c217fc2ff051a08e285ace2b200d3b7685a82a9142a288448885fb05ba3e1c76e8a44a1eb09e419c4675822a045c33a50b5a1e217ec85a49bd9cc2273a451c8a3137943ce17c8238a1e30aa455a50ef8ad6092a876c6a50f2a392c14b8e42a1d71d243718328914727e415489cf0bf6228a874c4d3023205d2873ce6b0df51b7626c81190db9439637d90e386320cb2870c9b321962ce286fc6a502e9046e026811a8d6704ec27d82c50d660612729c3291ca60a6a86ec5670c111a9e353829ca153136485490309eb701147ad509d887a427460450db81ca2dfa824c5df20913af61788ebca13b427459650d98022001c05750d7803a003c05550bfa17e3c2a86ac03b0e95434e2718401098211ca58dcb1b16710aa618182a8a1a304d40c1463d845e18f2826d04d161114f62a2853d0c4d2c6e2138b1aa19f15b42e6478d8dce1e32866c5050cb9139e06784e6a1970c8482750c98086011415748a3914627e2863c2812141431600380d09147410c48147939146229c01146938f261ba2082c693020941d683a8a5f04e609c45155091825e424284bc12b212d430e0238f1aa183391c1974f179e2e42fe0038f1aa17b391c72150bb87a23e9285cc4e307f142de30c84450276120285ad0b516913ade75b807ca16b410c4b050b384e22922821d0430ded42c60e88216a1531ab485450af8a1239427f9c58d1fe5396672c832ca15b1864222802f89f600ba82dd05b13b942ae1c18bcca10f136484350a98f3e18ea0c8c18f00da064276ecedd1c85429e22884c2987f01bc0398c3e85532c2419282a8a14b054c16950a3826a063a850c66519c916a628485a8a13f04bc1574fb78b2a3eda84ec42316710aa6154830f1691426e1ab8ce49b4f369c8165099813a300284bc1c3055d16762f082670b3a412a846ca49206a2d0275ec1df20650aa615482f113ed254e0af818e85530c3415443db863a413a154c63907b60c2c82682a91d7a0c7419786f90df638cc352904f12a50f6e185904d15b20c6419786fb0d4a42321a6c42d069a0f6a84ad04f1475424e3528275211142160979084a12306d4157508f8a121e041308190a10f190483ece6d20613af675e89b28ed705243b55071a0e20cba4a4c06501110aa618582a91c4a0d5c7958779065e0c3437d86a520fa421a154c30d06160a0431c828b05522522846ca490dee25824a4d06b06ae0cbc37d86a5129210fc4a9842719b9422e47c80bd1231422637d832ea0fb1be437d8e330d4a422483e90510dee2912844c96d0dee) (ReplayFast.packedGroup 6 0xa961528f5a9e63081c11f8f3a9dff162c77f4f1787ae00cc7ee8f908b07160c3344ee9846e2e2a70ec4e3080117262d985c89b93020470e82951b913b7626c850d1cee390a769c7890c7d3b2e2848ef5031e050c7924eb785b60caa6c4c5911e6936166c483910716361275ac4fb216d2fd65fa8eca8fdf0bb43f74e8985e2425a738c0351f8d39ae01580809cb300e47e04ba38ada3e725bfcb7f1745337672c8176828f047c0a34c4b8f8217e43e84691817a1a425f9c0bd20ad2dbe008800701552d9627b86a30d4a38cc3a9818701d6144a4d2c9a516ca2dbc0778bf296cf0fdc5b34b4d969a33745b780fd189536465d88383176536266c483851b2136c66d883851b6d2eae5d58ba507062e9a48bc5151d7e0cc2227c3d71811048e2268122828f113c0a34909922e24341398908922f09d413889169cb708cc1188c2e9ca715b47ae85d296c7155c7f54a2b8ad23f0a497c1a3125d26f64de89c394563b4c07a80ff16c526f64e189bc9b9b13a41fc4cf786323b0a0c1c4f71e62060a66ecb4d01c603ac5c3494f9a26345c3178cea88cf132c26684c9129d0c0623383009927069c0d1893898cb069c0d189009843412c24a818e97471f740cc87b096ff067c0d287a296db132c26684c712b515be65e823719dd0d762b7835c96cf15bc82e461f8c3e0b425b2c0e301ba2d825a7cb4f16ca302406c8b8696cb037c0728b6096a301ac01f8088969f312c5f980f116dd2d3662290db19b92c6e27b8f3103092bfe18e8c8c95ef419c73e4a5f94361cb44974a5989e614424e1c9c3181203bc5c349c381ee03f45b049bd99ba41a45bf4111823e0442254c48f0951244629f85330c0d23e6860863e8f93396c37446af89ee0c7428986af030d1a461918f428b0f16142c34689899613242638b2684a71c9428a412789e611f2081c6a50f2a40c408e80970d2102e62ff8102805327dc05c802904a623e2014c25300521f2448840298562094c4de87c90172270c1bf808705da2ebc6c18c65049a077c6b3805503aa1b2c7a2807d0052324c0938688937b296452f87c904f20bb4488cb09122226f2535c5e10c4d296652f82790f92296448882a894b3297c13c868914b1297e05c830706220a0252cc0b9060e1f244888cf6944300b47a349c3887e2c6c6d049119612066c4d947c993ee02e418387c911f30c4482647c99e5614240c78ef501721f247c580b50b2a23a46728f87028638ac313854d12da05f40418baf01f641623e4c25301720c444884253860e02e605c89c311f2288405c89c310fe1f2437f8509031e050c72080b51dea1b5c7c38f8b0b2a094c715862712da14dc0df8a3b92a62502515ced316ce03cc5d44a218172270c37f85091f1602d412d90b493bb277407a80fb16c927e60768bde93bb308c0768bb490ff1f1c0d0887a8f931f240d0887e93870c1412949a598022dfc06c8c44932b002486249758012001c06749039ca23ba2361c01b019d094e48180b911f2240c05c86ff12223bd405a85091c821b5c7c38f8b0b2a413412986270a6e0c3c34789530d8525b679290068d8725043618083008a2e8a4a0c219042e021c2d3491184b60a02481c30904a523e64ee81a112051a263448b0884a7094c05c88a3961206844b0425386062ad45a489f701720bcc12988a31f1614247208a21205217ac2fd82dd1b99094e05c82f3067209e4136863512c23b9453c8169016a142477a82230bae390405b825315b11ace19086b2831703440c548a3922206544b6417d89d604940be47ef828a40e237fc6ff0342066c47c46ff928206544ca468985c22ad2311c1350e9105f6053817c897f12fc311425984461a2205cc9f70fde096405c86ff114626944ba44e78036005427349a5934a0aa455a89bd05c20bb467b49bda0ee0aa455a89b316722b6482782db1c6a438a4d2c27705522a3c4a08e6119ca0a8c3ce8aff0cfa40c407b8d1b094a10fa4bac3131691228e8788f8b1146184c284818f1e5604d456c874905b61b8c871491983be0bb481942598dfe09644ee89c30636240c154905b01720cbc37d8795137a0c4c4fc425992c21bfc05c891904b2419248cc3130cc9096612c87ef81720c4c37f86648ef339ac37d86a785c20cc212cc6ff05521de412c8a5120be2a3a12cc77901721bfc84d831316160aa412c85fb0d4d1de61548ab501720c4c37f87790a12063c09a826d0cb2184c720906b12321fbc56d47798172142432d86590b2a0c4c37f8b0b0ef23e1c31385eb0bf634ca494c11919110f261e4900692330b6c875435589c610041aa83fe8207040c87446318c3218c2451c6ff16111fbe8738a590c0a2b023bcc6ff016a3e2c30f82ed0ef22d221aac355087d1de615485fb0ef237341708b088ef33edc30446ff860a02e236ac5ff1c9d1a9e05a8f8b1b5616542f585e30a6a1822348c5bd04951a3e3478e89151d1a3e17082dd15810a6e143829a895b09dc768441b88362ebc61080f11b41106e20d80f701fa2db220dcc3501de2f8a17fc5fb21510b0614382db1ca50a8e8748e6d16bd0a3e0d881b3043109661ab8b08820704643534101807602b205cc0b9149102ee12d8ce4817325844fb8e71017202ec8268b0920ee0cbc37c8e3321c22b6205dc0b904b20aa43bc8ab505c2027413a868f049a0cc437c86fb1cfe))) (q (q (ReplayFast.packedGroup 6 0x7426e851f069230bc06780db18e5008600780211f82151c29c85cd0a9642bc26e851f069230bc3038c971c2a05c462547d18692386225cc3070971193e41990350fa1028e18380a30973198c25c411d8f9e23cc723811c8973118c47487cf117e3dec41743498c9e23ca051c4b906920c1c23185470a72173486b8e1d0146128c47440a38e1a028a70ec34706863872386c54b2052391a25cc30708c6151c29c84b90a12194428088e9061217341a3834321ae391c200870c915f003c1a38343003a02ac200470d8612028a231c31108c5148e2848da488c71f3c23188e90346047418988f288c7420c2a38539001e0d0c00e84dd09be147c05688ab0b961c34227ccfb089e3452051c0a30a450d261a383430692118c18088ae89db194427686648fc3069c3f043fb8a8e14e41a3834321ae0fec1fe8f9d89d2173275fc8a7068a0d0c67d8d070706344a736c4cd1f39395e2658f9c8fc306743f04e478ff606643e747c1899a131c3e04def868a0d0c6f78bd9070638be1c58bc09bdf0d141a18dcf094237ba6d8cebf065936967c588d99c822362398c50d0e621d4a6c8c4cd034638ba676c509003a418265cc4eb1ca1321627184728dab134c36a445da1d232e422e48cb919636c45db4c818c1217ec6704c3d8cc20ce2612ce471fb52eae2f1904a91b315042a58f870c4d232e6c8838b072236b2457c4e508e51ace14382dd0c321aca3dcc5a717551ea672b8b5e89db13b472845d39bca0f5c61a45238f721f442a38539001e0d0c00e80b30ba61ea46d285c30f3a37b461e872507a61452051c11d115e151c29c800f0686007405985d31066028c37e8c25187a1a941e88522916b10843a648b191b204743e0489f885222fa429c79516bd1e4e26f90828e1b1f3c0d083051109193e45585c3105d18b611990148a3b137484144f18b0a3db224cc4dd1f910fc62709082823b047424c90770a3a0fc224cc11d068a0d0c44f84f1093233e467e838b170618b428a87530f2a390c0b2862f19cd18b6429849906860d1467c811d09e233f41c58b830c720584640862d02ca339a316c28b0a72152c1a182970c12340224cc11d113e13c4316838507062e240b28ced0932025c81881610d4a1ab464287530f3e1454721829710a5126608e862d0706227c27883851712059467686390042005c007801d181600cc327816102ba321465181090e1a1d4c28a88530f260a2c151849911951c3684590ed0e1a1e548458e430abe0d4a327c5470a720f3c1eb85cb1a3918b608e84f1068a34241c88b850c5a0594674462d823a0d142788d091a2218e429c83470a9622c430383010c5a193c68748b1823a0d142788d090c5e343244fc11d113e229e1a28343114e33e41c38cfc914f0e041c68d08913f13c408e451d868a0d0c68283811a2113c61bf84ef8a8214e42d344a1872242aa24cc6390a72152c304834706860d2427184730802044c2de8e6d1c95047608e88b509320fc683f90771a35047624c851509de12841f883430ea61a943ca908b1c9640c4721811d0226025c2f885bd21a62342277c3f109de1d4c352879520620f5c08e44ef89321452250c4990a2a0fc444b87532116129444f43f189320d0c67d83f10932128445a88a720610fc604b8499094222d41f8809f09dd0fc624c84d90c72151c29c85bd023a172c3ce83f10e4a144c2788e5089df126425088b50a3a13bc27185150ea61e5437488d089df126425088b50a3a225c0b78639094a13ba28ec3470686100428e81131c96229e35285238ea6145228ec51d04a7094c3ce451d86860d2472186e90be211cc44f44a1894241d428e85231ca112861a18cfa8933225c4538499068622c425088cb1a0a41de290851b1ca1128624c84a1116b151c2a085390a9641ea458c6390a72152c2298607068617e4680449989b222c43a99097093122c63528795083a0d0c45848a7912e107426c8343210e426c83b88a709321d4c3528795116340c408e80970b7a0ff484644998a2222d427a8499116141de20e84a1212a227a453c8cb114e138c83b509b912e422c3a99097894e127c26c9097116b22d428850978546214a84ac4dd20ed214e154885287ab0f5467f48b589ea13cc45a508d917e1084455508787a60f448434e6d9cda0472845c6a50f2a392c22b8e42a1071404728507f8a32147c7285077868e0d0c7e483fb0b7a025c843507586863412835c4c121713f9e22b83529dfb0e442ab8efc9fbb14cc7f34d8580a600ac03e4bab9b0a2eaa04dc3d301353e862ad8fa08feb15747ee47a58fea1e927bbc3811eee42ea82dc55901093ebe280843e880f01541ba405d80ba101c6a84fa18066416a77ec7690ece1db473d8ed91e8a15fc0168fa120d20dc47808edb088a13e40f5c3c3099e07aa298c0571df901260248fae83bb06ac2f382bf0a621a6c0ee506980a64162832c02d1e5d418e2ab83911f412a26314803c94fb29f455d82dd151134fe69f8efea0bf011411f8f14a0bb1db47a29058a0b70f5c76d505987221a2a82bc49d1d011bfe47a86fea09b123c06b500780d207f40444fdd84663b5a7e3c05b049e0dd27bfc069007e3dfa7e0c30302653a3e2718e8f08e50dd62c083749f6f06848164f9d863a13dc7624f5d817e10a43574f5b85be438a7a3c503031d3cee016855b0591) (ReplayFast.packedGroup 6 0x210c300889c8ff706cc7518157059d1f8614a87d78bf2211a3e8c097061a14ec2a683150252183c2a481b1198e08dc2e68d268f9f06cc81947c18036003418680ab05ce300a3d9c083037e085a3d2c4ed1de91e4e2148a3c8ed71c9437240ad8852269a008c011000e02b2399c13b05ba18641908e448d7f3fec0c244d78342135c04f8cdc8d2f18d4268868c8b070c741398d2f17e5106627c842706d210622afc697159e157c56c83071586069c0e584cb0b051a5e34b87530f2a0c34542831502521afc56e46978abe2b641838ac3034e1ccc2af8ad90d2e263404b8acf08523bd405b8f4c8e670c1c56182750622288a386c50920c11a5e1888a23060e2b0c13a855f15b2067c18e8697065d1afe5af8ad08d2f1be4719904f159d19ae71a80c68abf157c2c1c31515b9157e2518ad1060e2b0c268830d150a157c30985010b06196232acb5f1cee3b02329c5671cf9194627b864f8a8241bc3a9460789e61502301cd53065d17de04e909302ed174e28086630cb1044e08986a51c95173e2818e548b07219c32f86630a022b7456184d10c022d7c17087990f361e7c39986d10e06160c4c6818f19a206447c3814315ae393c0898119126a0c4464d8a230122008c13a817d0e6a2b2c17c823a8b07066c7ed45058a0a19522afc5fb05c23b4a22ec4d302321172007c0910086003a2a7c27520da3c822a5c0711d29151e68c8c5301ca2e3a2a0c4c70a2100167258005206114e62af833b202a06ec2fb8bee8217155c2bd83d70cd9003e007810a8a47003c765451d801e25b228bc00f0ed513be007904889db003c79244b9801e411224cc00f1d0d118e00786028883003c2a74023801e008a215c38f21750fc619e85828247160402a802b0246076c03e855908821a0a091c05500563ce208dc2451e29030e06183cb07c60fa4204811b07e205740918ea900d601946838c0701be31221f8c5af081211ac1f8904d02be0fee6848d0d0c5e33a21f8c11b0812030c1e583e307d2048c75483f100e22d3a1f8cd07180e03c45c2434980d619aa0f7c1ef1ec507c62c5806303e207321a2c04106bd0d0e55c8a170b862a8a0f2c25d03c90cde2bf81cc840b156c01c82330d7d07b64e382df1391073e75d8a971535072e2148e2c83170c740d084cd02ee1a945b290888043003c30f9048802f33fc22b8d26801f005c3fd800f063a00844748f4f117d05e613a832e804341dc01081718a02196a08ec4cb1d85036e2808654801f003c44240b388f6336a007c305001d00766698d2d04ae314a007c00f1019005e010904b0a122362007c3070612003c1f888e919da0472007c00f002e150429c8f88801f09e41798539001e00741108303039d007600b83f1010e10fa00bc017060e0fea00bc3f111d202cc0bc80db0a8e14e42e7801701660d141a18df11bba382c1c18896802f02cc1f888e9002e007406d8349112e37bc406817104f2057418a8ebf0316391a0b8c0db01660d2444b83f111d214e400788ab02e23f4c040830f039d036e27780b38a8e14e41a2800f068600741bf80db0b9e118c1df80b30102072c0f98205015e07b419b84991bb630b42158d96866f00846188d9b046a0cda24cc553001e00740578345115620bc0508c27183a3fac60c41ed80420d141a18df11c2637747058d7316c63662059c5470a72173c06d81ed016619840f6433780420d0c6ef800f003a20841eb80af186107b61a1834508c60efc2a385390b9e036c1bf80210a960d2424c8df11c263774705856303da3854252860683db18bc3148dc1007a0cdc0f68d991fd635ca1fcc23704623662059c00f0686007418a8e190166174c1fc8c3488c7036c23183090933151c29c85cf0fa1118e007801d015e0ef42a385390b9e036c3308349185e2f6c0768d148857156c78b40db87e2036a1fcc23710410fc601083e0868f0e1c1c98bbe82f305e444d842b112105e62108425111905c61a283430856365c6c383831b1d028e1e983d118190086051802102e2150429c84a7112e169c45341718042028c280817120ee36920b8c41d2106136c767817109320fc48048303060a1f3c479882f115623440bc885682e3151c29c851d0b95028e051802081b7423447440a3913e23a2010c4630042028c27680db02e21f8447441718a8214e41a283430a021e4c25385a71836394426e851f069237c46ee83831c15036e23181710f26036a0b8c4ed0146118c4748171105e047425c84e9115d05c60b880a308c614e41a3854b06860c5428b84eb07f232e43298faf076e12943038d351a4a18a46994517862a0d2469544ed8a4605c601084630c9a1944728852111d213b433284e90a2e05c40d381a30f6505c628a87530eba1a9438181710c9e3ed43e7464f9eb6390440c451791d21e9428a87510ea61d7471986a50e0605c425c87d71eb6145c7ed8819026a0b6416944b98a2a1d4c35287cf0dfa22aa0b8c7b3103e1bf443840a388c6028c0b886511ca105c601084630a8e14e42e680a30b9e42bc3c988e9002e00743f08d1b1ca20fcc7d78c130772033c5c880d918a9028e2a385391f3a173a010c463060e028c25c83090042036c47487c1116214543a986a50f2a1a5c32740db8a8e14e42e685011ca2137428f83491a29008686b870d11d214040108e510a8e14e42e690d7002e)) (q (ReplayFast.packedGroup 6 0x1bec3a98331065e072c159885e8f5b133404e87ad10461e4c18c84f51d89201618e84f71cda0cbc06f8c8c900713dc2c148018fe2031c45b47ff8592150c2a6853b0a9241ea3fdc87f034e38c23f4c7e306611f9613880c11b211f6e2668f5e8fb31f2c7da882a8f5f1ec440d8f7b10e51eb63d7809d102d196618c831b10ca246441c42c9862a0c24280865f0cb21eb42a1854d05920c4c066849d0c4d1f3e184831305fd1eb67678f470a4a3e2c24887d88f4f1e9c3ee81a70fe11e9e0ce819b10f51e463e9888082a7054c41f460f86160c0c40d41538fa6213c42c87cb0f5a12ac26687ab0f3a1e7c392870314b23d6c425883d02a61e443ed41338fa61f2c32481330f5a213c42c8847099a1eac3ce879f0e4a1c0c52c85411eb6212c27b883d02a61f6a099c01f001a04cc3e987cb0c1e23ac46382e105461b740cb82870fe23cac432460f8c9214ec2a6860f034a24a417084cd034a235473087cf0f4e1e743f483190e4a218452c815311851f4e24e87d28fc70b8416f883c82271364197811311f11f4e3e581a111de1f4c3e547e18d6238cc08186f904da0cba3ecc5430a9a2d743138f8a8fa71f643e984d90a9e20aa3ecc7d30fb20c7418c87f716ba219a3ecc7a7061612aa3e9c2d905be0b843ec87d30456202c19285430a7606cc0d8828112811f4e3ec85430a7606cc0d887e1128209b43f18811104e205c18d8605059e2d7437c81350fa638cc81e47e3861621523f0c80306161ffa3ecc7d910561f8418588028fc3150c29d81b3036209dc4a047d989b2202c42a88671d7a17dc18e87f68faf111422e41138be21bec08982ae8fa313442fc8ed28f9f132c0cf82e1184a1c123e3ce7714b11f0e006801b01561ebc3e09099102d1eb63d681a5109d1f060d087ae8f771f445fe823318011eae265863e8f4f42f419642d7827642b20a9c1b302a60b5a3d1c7951d591e4627b86c3899614422b0c8db10963ab446f42ff85962202147c4f7033a2fca11ac309046a05942b0423590560bfc18183071016153414790dd001a06c400d84ab01561b0c11b82351a851b0e60b8233183d15862b0880a8c9320342fd87d689cf0e3433642ff89ce0bfa2b0c1b30362406a17fc307060615847f287a710060bfc4074561860e003400d80ab06061584179828f0a9a06c46068cef198a1f8486e8813052a349a273c303060e003400d80ab0a761534304856109ce03cc2558c388ac3152429d85cc89cf14ec2a686091b4612ae42a85fb11dd11be5bf8fdf0f8d0b260bd82c90fb90ba67ed87f6859709d441542c983421e8a14cc7f7032a1f2a13ec10321c905ee0cd81950f61054626783c30de10336066815d05961922066c1b104fa06cc165821d02a2033400a82b102f62ff45ff8c0316c2158414a802b03761ae471c8bf71f52301c7598c1082f709f41658151001a006c055830d10aa06c40d98217001a006c055831502f60c1c164417b8bf606c413c888905c232f414c817b18fd0b260d981b10502085a0a8c2e90596033429d81b3001a15340d8801b05620b4416784ab01562ff45ff8c0302a2114c237846b17f230143c885631ede1ae43608e390e1e2fdc1648c0706fe1252255c1b305960b4429d830d062a3c3a174c2cb019a00340d8801b181e33cc66380ab060e0c341748ce102f63224149881304ea20fa174c00d0036033460780ab062a09b400d800d0596033460780ab0f9e0c3418381b1198e33cc0d982cf026a05ec6448293107e21643ed831d065e23e437c84ab1aa90b2e176827d9056033413e82e9100a0c2418182ca85d3033413e832509cd09f613e853b036600340d8801b01560ba465e82d1061a05ec18a880318fe0a647878cf285d3003400d80ab060e201418682e1100509f6066827d05d20c2440284e784ea0a1460042e9819a0b643e080cd04fa0b2e401880f0a76153430485fb181d09f629d800d0a9a006c0558307062a0c34402880f100609d430485fb050a3382066c1b110560b2c0668fe510020c54183830d04e2203c13e880510061f4418d8e48819b0b2c415809d019a0ba43d58307106a139c77a87d9063a40dc37c8e33209e20da174c0cd059620ac04e80a104e2139c77a87bb05d21b0c05e80c10fc91eee77a8097188e036405e8b810f461fec3f144e7802a006c06842cb85963cac27342cb9056027406685490a7606c440f82cb016e036477a82850f760c542e6856f041e1f0a165c0cd10560b2c2a4853b1042173441782ed188d20be00a801b019e191c12d42cb802a06c400d856f105e033c13082ca905f310c11b8c4e90430a1440fc279060e3f9240ccaff06610336066882a8fc31f44662823119bd1f4611b823519751f0e7748b7c8f771e8c05f87ba8d870a0462240cd85b206cc3e880cd059e02740d990330f4604d40a787c309f6027418187b1063a09d46978184819b03340ae82d90c9306cc16740cd8fa23f9404e87ad019a06cc16c90330a921f8411b8649171a2e2c86786431721192606c85490a761b0c6288c4f0c921732361c0150d851f8600a81b100362062066c1b103660b64819801500360a5414b8b7d18fa036462180cd02b240e23e8c097061a04a418a87d10fc2203642c85ff11a91f8604b8129061a0b640d99033014200540d8801b0fc220343fd881996fa03640678c42901b) (ReplayFast.packedGroup 6 0xebc04583e884d309b41a4859704d20e6c67a806d0136348a1cdc2091389041e0718b8e80db041c671806d18a60e6c68c8fbf07d30374608439b80da041c67180eb18a5041e1d881071f022e3a083c06d020e3464149c0e518a5041e6298827171e3efc06c8c1080db041c032806f171e334c0368cc90736338c1038fb2820f041c66483b10526338c7d9820d171e0e6e3b1884286f3059467a4293840e16ba083c10719a60ddc67182931a323efc6088eb101de2e3a149c10719a60ddc6718eb101fa2e3a083c1071a1e0e841498d1882a3123c65241078ad20a4c68c8fbf075a3044083803d03721ae471c86f3049a10fc068851900120faa083c3ad1d4901b601d8ce302a22e3c0158569000e01b465283b11d5e3d247e18c8b1a62114c08342938076338c0288d2302a22e3c1bc821119ea0a4c1bf83891a1e1e0c14f8eaf091e11d46968c8b0b0e3292149c0511a4600ec6718151171e0de41088cf50056015403e86830d023a8471c8ed91f4634c41498c8b08e20e6c6878f3d0de6259404883e885270144691803b19c60de41088cf502a22e3c015805500fa1a0476c86831d420a4c0dd85290aba1dfc01e824d0e12343c4b284050c210de60288d2307620de21f4c24d080a304469685ad1e6e00f21bcc0511a4600ec6718151171e0de42b4880701e23044023809107ea3f0c1b0802307d211342618eb90f06343c79e86b91d5e11ac64583a99ce234c21bcc56907123ef4687415180ca084c36240518076338c1bc8c11008e0ea45c7806500a20dfc0a8440780d633d2028c0650076338c02385810ab2168c3b487671d4238e435b8d0f073a02241078cf51d9a3db402843a986f2304401d8ce301221d8401e8559016e2d645ad802b07261df420387690ece09347508e390e9e06ec1178417203e343c0388f1886f30de40788b8e86f301941d980410076338c0a8c089041e33d404dcf5500d718bc69840519916055c652403b82a22e3c0288d0f0076340c8128041073a01ac13681b503a2406201dc03b0f5e346201dc03b18a605445c780511a1e0de4696829f06fe0ea404d8d230e3230421bcc03b18a605445c780511a1e1614425809b18223d4469183a906f1212e0288d0f02a22e3c035837f071a3a6469147af8076314c01c8151171e014468783a10d5e348c425874f0d7238e43d7806780ce3292425c22b046608c401e8c1107e63d0201dc0511a1e05445c7806b04da06d40e880dd182200ec0758d1907463a6c80c48478d5e34b223ccd1907420d9e0718c5282a3054469180511a1e038c62983a1108505461b38d030ac601540288d0f0b020e4410281510c8a00f41268ff51a590d9e02a80511a1e0d9c691858108f23d846a68d2d18a60a7c1cb884381fa346223cc02b0d8e38e4750847918f21fd41bf8c110d4200f21b3c0510e12343a0a8c5810722352c71c847880a301440a88367171e0e241c28d191a061d8e7df874686cf05441bf80510b160d9c68180390ac60e0468c816519ea1d8c3638ea11ee21fd480a8fa3182200f41158d3107e63f7471f47639eda17a60ae8ca486cf01442b4815106fe01047e1845302ba3d547578ca51a62322c0dbc035020f0424083415180a209b40da85e9171e06dc68c83bb02a2340c7f08fbf007a092c3dd8a3282a317a45c7836702a117a607e8d190bd21d1e0778c108c233cdc69645e9805601447df8d030ac617a435c87070fea3b5c7d2803d04560f3c41e45e98b16018c71c81d90bd20934629809101a63cf423bc06d1e210146691861108ee2e3c077805088ef348c308858b036e34643a384768c23348c2c5826d036a07441bf838b070e0e0c5c78d191a0611dc020901918f2019435c8c531c7217a223bcd2304da06d40e88c1100a20dfc1c58383171e340c01d83ef2032004418890d880a330442ac858b00c62d645ad8477171e00ac23c8e390ec6352c629824d012203440368051194911e62ac8f7c88ef15642c58f7d04a338e435b8d4d18a506de2c58c5d18a606dc6918559010a1d1c3b386b7182106de62e8c5300ca0944608803b0d6e1ae43838e591a060ed435086c5007a08542ae87f5046633d401a81b719160a542388d3084a30944696809b1a060ed42c587471a46163404d86111a050de61bc815182ba343c0b28ca50ac62d645ad8cf50eb2352415a86c71a7e39ec750847708f2408c7d2862d1ee2108c0a8483d8ba220de18a80b0906b18bc67a4785800e3a521f3c09307ce1e123c4c4cb0bf61e2438243eb86c23f0c1f583e31df1050608482b9028120ce17087ce87f30fe460e47e588521f9216bc32105ad1b5608c86d4905f00dc7f345c78aa6171a250c38d0941209e1098ff680bb0e1c02e47138abe24d2357c3a30e250b0618c82c0833f067c357482389f228c2410c5091841207e1708818902f0c1c482481385c2245a408c31d02f1203e3328ec8901b40fc09447ff899627ea3e7cdb10a210ba616482e910560c143c8c3110ff60c443c842e990560c14174888104e620ea174c2e910560c1444042e9905606c413683110f9e1f2c47781030df61ffc16c827d05d2202c48c88668fff09b42a1853b036606c44a0880a8f5f017c7b08d2d1ea6347a3d6c30504690b2618a87cb05920c243fd8313019a003400d80ab0ffe1f3c0d984cd0f5e1eb45ff81770d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x24681837f071e00d61a48d18801f00246818035040207ec5c78ce3001e0e141c784791a1d003e0458c8b006a07d46648201171e07ec67181b301de304400786831d42026c036400f81c63614007409b8012340c01a81f5199207ec6718201171e03bc608802d0fea405401e822b07e620f2045c0091a0600d41008b8f03fe33d40fd8ce303ea33247b786c11e8a038c629808b1a1e0e84036408b870a14c201acef7006a01b668c8b8f01fa151c1bb8ce2806b01b4608803518a6022c06f8d188117209c06e8ce2806b01b460880091a0612f466485630b2600d4645837703d2338c69680f71a320eec72f803d07ae3e443ba870f1e7e20bc698406d80d201b41dd8ffe80db01a468c806d1fae343a036c4bd199200d4645859300da0ef479f8d3080db00246818381202d014671e8d2c806b00d477b8d1901ca314c1bb8076806b05845c74009801200d4028404984260834671803b199100d601a804907662e3a024c009009201467578d2280930124669807900a201b4037854680ef03f46714051875600d2024c03500f2012466483ab1a3201442a3404980ee00242bb8049040609a46714077806a0dfc0048cf500ee048c6718cc90736304411f82ad00d501de01a837f19ea168403c800904da01dc036806f06cd01de669821f024633247a5806a801f32940078c5280db01b467180350756210a036c03500da34b412f83ab1a32039462980f11e323042036c06d1a1e015c01a800908da0eac68c840f01e2154c6088b67007901b61cc8035801211c4698862f19ea058c004c00919ea01b4691806b006a01dc687800919ea01b46918c8b1eaa11ac5c78409071614c435d8cc8806b01dc6878035001233d406a8ce300da348c645837f07662e3c29886831e8a3a843b68ecd0c5e33246988d3508d6168c2a9803d0482329a03bc00919ea01b4691839900ee3324204846b00d501de0048cf500da348c03b809b171d01de01a800919ea01b4691807719a6022c091407787323d5a01ac00919ea0354671806d1a46322c2bf85810af6343c6698d2d073207bc2bc878b1c7a097c6648ca508ea2e3c0ad8ecd00a60424158901280130354671806d1a460024013c57f066e343a004c0d519c600246698027199201340e440278012334c06a8ce303ee05945c7806d1a4615640138c1100ee1e3c69680c3006a0e641d58d0f1a32015c20740c380da348c06a8ce302ca2e3c64580c307261a7468c8ea107de39c47f68d30806b0354671800919a607dc0b28b8f00ee1e3c696806d1a46009c60886a1007a16cc2ac8c8b006a06a440481cd0ed23a847dd8e7103761794698828b0ae6400203bc06d1a46322c037807700e6314c6878ca5071603946c28d190d060eac7508f490751009e06a8ce30012334c0fb80271a623d545c780d106c2361406c8ca518a630fc0f240d181aa338c0368d231916030c1c9869d1a323a8409f402781aa338c0048cd300da348c6458e710d723a9c013839701870dfc0fb838b1a1e0a9c7e8878b1faa3292013cc8b1ce21b047a28165004e2e3a004cc8b018633240b28b8f00aa093c0048007008e304411b8d311ce21ae471c81d901b209340688c52846f093c0238c110186332411b8165171e0d846c2815f19490d86235806d1a46322c01a86831d421d3c0dc822b007a329c69a424f82ca2e3c127836118210e6e1d5836581e234621b0c0f11a320eac1a4cf671a69093e0618cc900da348c11b8165171e1564645824f1a6219cc738424f80da348c2b9846b06ca0fbc68c8051052508de0618cc9072e022e1bf806d1a46074402a838b0726343c68c808b0012001c0238eab182204fc35c8e3903b20934068801c827f322c73881b91a623fbc01e408ba01e00f4127822b046e304404583ef0a66388c86c8ccf08ca04fc1bd424fa01e00f40368d23191600d40e8874f0d721af471c877303b209341a48d2d003a171c12783cf0a660d821a4c5970bc63cd429a848b07d5030e06a8ce300da348c2bb8203131230441a4837f081211940b28b8f0716343c061813f0a960364629439782ca2e3a1a4c0d519c601342bb8203131230442958d3100da348c1a48b8f076627921a4c5551ef2009a19bc5810af6334c696807703ee1e3a083cf5719a5035606a8cc9066e0ecc0838c5300ca0134044806d1a460cdc7aa8d3101aa33241048834866f2e3c06a8cc904d303f40778d191f9a3042127c397173106d6131900a81ab041c629806d1a46322c01a824f01aa00f40da87691d4231e43a78c110456011c1fb8f14836b2e3c69181b5066e343a0dac03b19a6348c2cf834904d2167c1318f9281ab2e3c01d8cd31a4600d40da826d0fea1b047508f450ed20cdc687859f069207346c2857b194a34b40f480d50dad0d261bf8b98866f0e2c19b424f8076334c6918041049e3a843b483491a1e15fc04d81cd19ea0dfc0fe8948869301bc796424f98f21d3c3fa8c11045600f41fb8f40820f01b4691824f1992156408380e3171e0e741d78d0f1a3201747b4808484d31a1c6964107849e33240368d23191600d4083803b19a6037460882691eae343a134c0410076334c350803d0fea1ae476c805d1a32022c8038573080d093e2bb804d01c62e3c12781f30279093e0718b8f0aee02dc0368d2319a6093c6a686cb0e3609a4687805d1a32) (q (ReplayFast.packedGroup 6 0x314c2b88249061a3c6a000c00f1a4600cc66985810092338c00e80091a06155c2d18fc70ed21d9c6298e7b00ca3e8460886b70122343c1d18d191e5e00047ca8374806700740078d23006615fc0334033806600740048d03001e348c2ab85a30cda1d9c1e78ed900da34641e88d5b007a30441d38d0f00ba314c7a88f4104923322019c00f1a4600246818033006e00e46088c8b199207cc7a58d3105c620d2024c0091a06003c6918557009200f40368d1907a20144273803702c2322a028c00f1a4616042bd805119a5012600e80431b96332403b8d2d1c7a334c024800f1a460024681801d010a34c480b8c8b074e343c02e815718a63c4416340858b6a0024681856d1a6a190c73785cb04560f3c73940778012340c6e58cc9003a003c69185570af6168c3b38ed900da34646ad8c111ea2314c5fd806680db0ee400e4067874e343a021c3b91a3100d60048d03001e348c0219058803b00745c780091a06003c6918557006a39ec831845300da343c03380770b461db47a290691a6a329429284a880ef003c03b8d2280cf019c69a40778b02041a033c01d171e0024681800f1a4600b401a8e7b202234641e98c111e5e00f41e7906301ca314c0338cc920be01da033cea10012340c0078d230aae06ec2ff8d310c86019a036c00f1a460024681801d171e00b401a8e7b20220f3c2ab806d010a346421b8d3480db015c82e404380aa014c66982a7194900d601a8d34804f003c0138d22806b1da40048d03001e348c2ab85a30afe15ec6878d2d003a2e3c14f8c5301ca3d9c68c401d8012340c0078d23003a334c034803500861da47cd8d2d0b323ee40b2815d05a5010e0048d03006a05846458e7b1d4208a46988379001e348c7668cc9007e15d409e4035803a334c01a8d0f0086338c0078d230afe002468181f31992081401e81fd19ea18bc6988d350ada190c033876920b63e6c68c8d2d0a4a39bc182866480cf39ec7508fa5204640541e784530456394a021c0091a06003c691801d19a638f469690d5182200cc085803d1efe33240b08c8b202e34c40b2806d19e900d6083801d808600f400e8cc91b96338c0338d0f006a003c69185810012340c2ab80850ece356c1288c1080cf00746648043007a372c671808b00ce314a045c0091a06003c69185570806016c68c8645108d019e00e8cc9008600f46e58ce3001e348c0048d030aae0a7c696864500be019a021c01d1992003c69185810012340c2ab85a30ece38e40458d0f16a208240218cf481170024681800f1a4616042ab85a30ed239ec7d08c110ece3b6471c80630de6354435b80c118a500760078d230b020024681801d1cb901b60078d230012340c7668d350d82190c3878ba2803b007468780091a0600e40078d231cf63a84808874f079e08ac03687671c72022c01e85d11fba026c68c8d37106e304204dc1d10d5e2e64629805b0185022e0078d230012340c2ab80391d4206ec3a78e7b2046404401d8581035601e419d8f2f17de0f5c29c8447051204140b6406d801e348c2c0800903ce340a024c0091a06003c69185811d8d00760078d230076338c0048d03003a083c67a85811ab2003c69180439e0617a200ec0630076338c0048d030072003c691807916b22d6c00e8d190086354477f80490d8e1bcc126827f01164072024c4f90072155c73d8ea12022408c3a783c3099e11141a78105096d010e01c87150e3a3a8434d874f1e521bca00ec0091a0600e400781f11a45003e00e8b8f077a16bc00e8b8f001e0124669401d801e334c0048d03003a33d40218385071e343c68c900319c600ec664856b2009010e00e8cf5001e334c0048d030086332401d8ce30422400c68c80f1182201b4696809b1f7a343c20287971eee093478f803c8137003c66985850012340c2b1802d03560cec2b28567007a34c421583d10b661c1c38587110cd21dcc33b85c50bea06ea036c01d19ea003c6698043199200ec67190031a3208440048d030b1a3ccc771803d0b5e14d421583a50e0e3c1c6874043803a33d40078cd300aa0024681802d1f06082c645804319c601f43418e7b045234c415287468087007467a8f3120060d94608401d801e334c02a80091a0600b40218f390039010e0218cc90012340c1bf8385071e343c68c8591074216ac036401d801e334c02a80091a0600b434a801d1a1e026c2ec8ca48137007468780431992003c66980550012340c01682b51eda1d6c0ea85851db609346968f37007a3e841e88c111a323cc41d0806d86ce338a00ec00f19a601540048d03005a3f2c0078cd317ee0ac4379824d0eb2329477f896508ea01b401e8f37003a412c36c406d89f20024681802d16b22d6c2ad8f3b1db611140f54043801e334c02a80091a0600b45ac8b5b0ac601b45108c8b01361a0c3408e7b1d4238e476c8fa5204640540dd8fa3099e0a340218d1901a20e8468786f317ee3bfc4b282230566111427c83c30d3d03466988567045600246818fa5079e408c76c8e39001e334c2b181ab06762d645ad8c5301863e9c01e8fa1045e16fc60890d91d36343c2c586f31dfe19a412a84450dea05b2061ccd31a5a00747cf40438012340c7d283cf001e334c01d8ce301e210ac608803d0086046c149409b801e334c02a80091a0601b4345408b8d821c3c3b28fa480db) (ReplayFast.packedGroup 6 0x34420dac33b1d9e197c189882d013a068460983ef1a0906ce2538894836313e444741ab884e06aa081c7fd020623020d5c31d0205064e19d834116be180422c4103817e040a0bdc61308f9028e0518e8282db3c443fc415b832e0b5a0a9c4a301a104fe25184a7079e04fc06841518bf60b8426a8734827f10ec767413d8f0a0d7a068c0d111e104ce2ff845c81a30344467412385ce389208dc4d909a6235a085c0a30e7211fa083c79b0e460f7a082c52d08b5040e19e833f09fa3a4c0c340e38bf223e206fc6ef0d25035626a88a881a30cec1a085f909a2116437440cd819a030405e89a6819b29b405f89768187193413540ab8092064a051c33f06821a3201dce5b07f100de01b803a813709dc09b408b89be0214325830f0ae63c4c1a8408587da0d7203ec639051617ec2ea8cf280ef199468d406d84e2088c32b86d30475003600687a480430034010406b801a148a033c00d0a390176006890280a7003428b4051801a13ba024c00d09d900ce00684b88047003424c401f801a118a00ec00d0881006e0068022802b017c7cb400d801a0b2400a801f060e142c00e90a10036069c00a401b801a0054164801f0a160c1c444801d0a7615341868609003619946d5401f860e0ba411582fe802b239440580150a0600742a1853b036606c451d4015901600340198307003a150c29d81b30a9a06c418882c91282199418682ed0c12128c32482ff10ce12740d9801d1aca150c00a801f0a9a05543138cad057e36a2019c2c900660c4429d83070a92173402484a30f4d00ce29d854d061a182400e85490362192418885cd1c4e357c0198daa809300740d88d2b19ca332c019c23305d1006e2fd883e801b00743d6800d00360b243e9401b85921ec400d880b03622224019809720621ab43cf8e611c861ba40a985f110ea0bc484f4033911200740d880330c1e1eec83c40339112007429d854d036220fc30485fb19c2331c607823105d10036019801b101600343d8887b0fba13dc02482d905da0bc442e883f050e1acc05c8879093621d2024c87b003a06cc0d88217010e21b4164843111121f6c28a881b02061d4a006c03300360034405801d0a8614ec0d981b112821f2c16c80490fe200740d9832d0df238cc40088b7107213f40c380b704c9012617882d9099a0cb437d87010f2a1c9452c82c90266126c2b0403380360034405801d0a8614ec0d9854d0362250416c82ed05e200cc7c386270002219c19686fb0f2a186416485608067150c2a6885d1f0e21e431386190001006e164880b0036014c00e85430a7606cc0d889411c6221ec028885d0f620bc441f828711120bc441f82d90dba128c43a401b864a00ca006c01d009208d4006801b00a200ce164803280a305ec71887dd16ba21ea00dc01d046a220418c87c0801b0074066800d06320b2c3e1400d803a08d4006801b10361ec417f80ab21310126405805300a2014c024801d05922224115853b0a9a0ba41858c8102a5014e00e87ac80a30b243c8404985920c943e587d3009211bc0d286588093007416487d3064a08ac17490a080870c3c306403f8cd6181201dc0a3180900de22780a307a900d626581ca803b0b2413688ef003a00d444081a70342066c47287cb0fee0c345ae885510ce1f8c18c87a90946233201ac01d0a9a00d447283070532140c7a38e41029a3dcc2e9403583460c1c3e5401d859209b401a88e5006e22043e988ef0c6a152429d854d03620c341888855095618242e680cd10562d5c6638d2710ce08bc3f48319003900de164853b001a153400d8303060e0c1425586090f9602ac415809d181d00d601a8881060e1f2c0b4803511020b2447786350a9214ec0d9800d0362006c1998303060a21542e680ab019a20ac3ec8867013a1a8c1438c0d17fa300c5ff822f05661bb201ac2c911de132c1368035065e1c0439281cb117500d6192850b06360c7441d908f0fed00ce3e987fa804f0b8439a401d850e3b7a007c21f007e0862004c6370c3500060078d230012340c0008391171e0e3468c83831a1e0dfc35790cd1d0100060048d03001e348c0008b8f005a00cc67180371a32009c67a801d0d0639ec80890651a6e0f3c01e8c111a6a09142e8864300d5007600780090002007401b83bf1a322e3c0728c5300e200d402a8cd30b3e00ea01ac00900022e3c3458d02804f003c00e8009000200dc1df803319c62e3c013876d1e8a00d2013c00f001200cc67180271a06079c69140378012340c0008b8f005a00dc687805700fa003c69180371a1e15fc0048c611a0500de1cf801c806700045c7884300022e3c0048d03005a010c0718c53001e348c3b48e7b20220f3c75080331f4218b46088cc9012201147868311015d00ce01e841d0066334c0008b8f0012340c016804301c6314c0078d230ed239ec80890630ece3b6400e8b5916b606d4696857b006e133c7808371081a102c22280ef0de1010e0078d230012340c0008b8f003a155c2d1857f1a1e0e7c421403b80a60544742403380022e3c00e80fd1a3200cc01bc39f1a1d00ce0008b8f001e348c0048d0316b22d6c77e803b199200045c7800f1a4603f468c877d007a03bc0718c1118a6011412483f31e29000600e8043000200f40248ce30066334c01d8cc9007e003c69185810012340c6ad84031822))) (q (q (ReplayFast.packedGroup 6 0x2b541888a451d3a2ca4186800d05be2ac43d48b3c81470aa45588a75063614241188e4112ba2b5416d83290df61e5481f8b5f014508c618d84d90552009c55842298032069c11490c683270c6c0c94229861600640d3831112be083e3bc8ab284132c140ce81a3132624fc57a83111452414c576820582fa01aa101c1a300db0c1c4af401983fa2c1452e819d0346264c49f8203145201b4576830d151a2bd427a84290e1a0064006865515f9080e0fe8b0503460c4449f41fd960e2d14182830703ef132c59b81cb12be3dec3a987950e0a0c0c50941e59c3e130a0e4c1c903c907d6284880c836b06d44b980c1134501b60368af483e313dc33f828e83df14fc2a28baa83d70cbc37c8e3302172cdc82789b0806700cc7c5400582163f0a001c0030009077600181dc83d3000c33a41e78006199a0f2c0030e85073600186688393000c3384037806e113a0dac0bd017e29a20d8ce230ede326a0cfc5251a09064e18c8a5683172cdc7bd8a4682831be4719904f166904fe7ae8b3681ef062c40280dd01ee067a08dc7051565009e2fd8026809333440c781430091042e005845081a316547f140a382522cf2004c59b0325000e00480030a12042c05180d1099a22f427a813f05be390443440098012220a081c0b70e51000e00187f8801306c408580a301a213340b48341067e18d469c84f309ea00247c388b28013034405184cd06820cfc31a810b02d2040c69c40038006042c05180d1099a046c31a88f08007000c08580a301a2133417e811a800706d406884f70216028c266833d023614447a18b1b0ea61a940bb817516aa1234085847516b6000c5a9816501b22d2a001c0030a5e0ae40a08363001106d646e830901a213dc08580a3099a046c17e8a590eba1c0c3a986a502ee3d0c18781b521f6220a0dac2fd0216028c06884cd10820374761410b814603440cc87f901a2028c0d288831f0e2374788813501a213cc08581b1861223c20c9ce8506fa01c6038818c82ff065c09d84fb0d7d042e05184d90c6a05a40854149863a1f22083c6650051029e04187ef00fe006a052c0a5014e006a006cf111dea0524094817d001a3c62081c4f709ea1f9a051c0a30206041c478411b86820cfc0b584f71a71041e18a87cc8207040c46e410589ea22d2081c0d1020613dc08d41039f0e1fe206ac6252149028e3e68103062a041418380a309e60354083886f085e1d34188881c820f13cc1a0833d034e1b0c09f87510ea61cdc3ca81270c561eaa051c10501aa028c45280a30326041c2e1817e820f0cec19f81070c81064e05180a102ff0c444144105915a028c47684c909e610bc19d833f060e222c0d3850f0ea61c841ec80a1062220c2081c315036a13cc0828103023705ac0e44103820a05fc18381b51116067418e88c10852040a082c1050326046c3fe4193820a0c4418381b509e6046c3ef81cd0fa9046e0be81b1025104160da84f3020a046c0c98311104a07341838876839b132c31a8341067e069c13a8d3905f63b0a0c9c1b509e6041408d84f306220c340c981cd060e21020c9c4cb0c6a0d0419f81a70d86064c69c875d102a0bec381817882371ff446b84c7062220c408d886b060e222c0d3827519ed046e263833d067e3e6446080b70852104c33d87570a1e069c08d4105836a079446b819d098e05ac27981e705fa04143a88e33209e2302082c1050a1d079e26384f306820cfc69c41e582d613cc0e4c19d067e0d0431a84cb1a7106d605188ed036a1fcc0518307062221f44148275063a066c19786f91c66413c45c41b5836a028c186817d039221420e6c4d1032507260518341067a1424788806b026a40fc23f81290e72214c46441b5814613e445c41b1814a014c78841ab89961f1c382413f86820cfc3e782fb05fa34e208dc3071115041621488c081a3239c051c1ab093a028c06883070f8903460d5830703560f842eb811b0ba6184c0da87bd0147028c0d880d109a60cec1a08105027d06c60d580d1093a0464181884c827f04fc051849d03560f842eb811b0e5622cc19e833f082a13f405b8ef50fd904fe051849d03560c2447083e10bae05a408d80d106820cf419f86970e56104445940a3827e13ec06884d302d206ac19d8341067a0c242e9861308fa028c39c86350a5a116c181811910b504fe08d81ab027e06ac66880b701a20cf408d833f1e8e04d47c784d306760d042e9861309061ce4296845b02320c0c422413f87c2174c2eb8613036a1f9a08dc1ab083a046c2628e0282371274253811b112610740d583090ba6380c44c861309c218d43da81690362028a08dc41d0356380c27084dd0236137c0d5813f117a13e420f88ad0ba618d430980a2827f1274450841f1165046e0b487b7083e04fa068c0d11106128c08d41b586820cf419f84f908221cf423e40a386820cf4051411b8612174c30983070f7e046c0b483031092235c31a849d118a0d0419e85d50bf606d43f584fb014506d62538501067a054c5ae886312a60b746dd41b3810a3fb432541ab81a2220a09fc1690f79042e1a0833d02150346068813f115105b67f985a682a73bd414f882081a306cc45e80d102a606ac0b6415382a6129c19e81c901a306d43e68501033605f43fc806b207e0c5409480d082a73b3c0a941b5836a054a0e4c525209a) (ReplayFast.packedGroup 6 0x23608e80e3011a0c54495408d834e07d482380a30e021c9404641f5834e0b920e5c6190fa104760d38273023a1d743818604823b038c08e81cb0996131c0fa8aae8397069c1928a591f0e009a08ec1a7023a028c82387010e4a072c26584cd1259072e0d381cb124a1aac507411d89e609cc0d3831b0536047449642e994b2003208dc42912a9038e187830d04e6069c18d80e3014613cc08e84f304e6069c18d829b12c5038e13981a706360cbc37d87010d4a1c9408d84cb006a038c1748a390dee2542174c325034e09cc18d832f0e021c9437d86a50236132c52c849b004d046e08d8a3f1f6a255a172c4cd0d56411c38087250396283a06ac0d5004d0a6e2668ec282ab0a1c37d81550db60a6a171c7330f1a18c20aac6350df21bec37687950c79037e26880de8017002c003815485af2ee46e083891b7100762ca801c82430484694429d8daa1b7c14e42d587fa0ffc1ad83cb0035043e352817702e612bc08741af89f613f459a412b85c2273a08fc11f0256006a0bfc2df02fd04ce2228132835b06b40d786ec81bf111406f422d89aa17e41a6822d0c75042618a81068007042400142d38dc61d22165c6190f110b26265864083930dac1b681c8805f0c8430c802e858f10a458f42b9944a1bf449c42b3957e0da455d42ad85ca0b3a153c7a30ea509f64b785c3136907c60ef821c83bb06740f8417f864205fa02fc05f03b909a6134827c846b068c11a42a5833a200a14fc19b07b5028e03b80a285330c7435f41dd8b120772149c1a10a9d0a460cd8582851b06842fb428986360c744bb426f863609bc197427d94c209c4516426984e609d4504425f81de2e0203bc30500ed09662ff89ac84ab15948774253885210c44f0421f843e3fcc104c21f0412085a111c21f13b2085a0a6c2231a4902ae283814d015509462148af88437094410d898e84a302fc0608970849f12ec81d424984e62712122c31906362952120c273123508fe27a83c30842104a11dc4c721d21a943a985110bfe12cc22e423788522a9a03bc49f00ed05f6129866e81ef189416a407789363e1c188817d00ee10a42188ae1161e266c4a384c701ed08d626680f680ef0c4c03b4231899a131c4ac40778a1605f403b4229899613344a242238706344210dc0bd14b5083e2608dcc841315ac2d34077887e01da101c27314e107f62148431162107de18e90fa83d716e404a83cc837b09cc4bb41b59e462a4c2fc8a8a832710a42178b2083232f642508e2f1b9d062e214842f15d105f60d1817d1f0e067447d417d860e069c7c3819d132d055e0138153861200320a8c0270cc20032089c1e1043502e67708b44804f02e40138b07033626c2013c0b90032044c085800d0146129c0138b5d15c6197c7678f8b016a3bd478881530946419c2ca90f902ba022c3dc40b9960e00340858313062a009c523895f061e2acc05c84a3167d02e6170903501721a9417b8ff8827f02fc40c411b88521452087c6cf0636088c148825882172d1400c895f0316028e189800c807f17bc087845080330c54006cb47001a00fc00c802704da08f44fa4027804e291a00cc305003200fc00689f501462c1c4d8819b063a0c444af810b09b21ac43f08795037a046a051c31101462c1c089c1a112bd028e6688503031e032402989f5037e0c445ae826d160e2b5c4af82df04f901b614382dd0171006600c800c807f2d1401f806d0146257c0d181f681470c1c01f406d860a00fe01f8b07168a26c426581a7027d00fe0068019004e291c1888b07168a257c4fa81a7007e00d459b403f8ea61d74381830b12322acc56b90ed21c5009e13a8b06803329dc1398b06801b2d1c036800d007e009c00c81510606128c08980a282a309e44fa41418a6e323a089c195136100460088f0a80db003400c803f0a06198c026c25b12a60ce201fc00d00320134331830301a606d4251803f00d90136006804d003102966198c0f01f62daa036c5d518f5013628183e1216a174a013c06d001b00640068027160e01340d089b1063a07aa026c95f061a2cdc4d88ab3017e13f40cd881e804f2d74583802706322b5a013cb5d00d6050405281a10176140419786fb0d4a40c404b84d90c0616f45ae84a30a4a254c01383fd009a044a052cad70632128c052414180d605040be895e82832cac5ae8b3720a6050418c89310622287a0a0c95f061a0c440a88a12814b068426c8da711f217e45914027807e1cd401382df150100360068b0714ee257c18d84d9034217dc107830b148d003600c814106220a04583819b136214041868b5d1e22064c0c8814303fa02940068c9b0baa00fc0ab8c1f01da2eb20fec1fd004e1354595415182a228d20feca4f153e3a7450941418032140418683110502028c094903f01a606d462240a38baa00fc670401980322d1201fc5fb0bf22aa200cc019064a080c0fe4019814600fc00c89af03360c740a0832e803300fc051801904120684035895d166a0c440be8a4520a62ca2104c20912ba0aa43bc8ab084130aa455885091c8201ac59a8ad5062205f418c82db148a2ca419487270cad00fe10480a3034e00fa104c0190146069c33280ba8147006410481fc807f26c47708e56803300641148a75014626bc0cd803f1669028e1148019014606844ae8a75063614247888e410286)) (q (ReplayFast.packedGroup 6 0x12944a9843f19d616c40c88a7c839301ac1ad81c78a1602ac2528c93087e16c40c8412d804a142c7c58509025a0414830412d9f16412c271806b0bc2177c096835b003e12942398647087e083a082c3cb207e191c1aa40c79b8208cc6c0408f89e61cc449b40599aae1be2012c1cb00b23e1c00c850b04a6031c7958025011e0414137408f9e2204d418a81c6804b072c02c8f87003213cc18a850b04a61a240638f11026a3bd405b8f2b00d6009404781930e61023e279868911a6290c5998b2715a608c405083c3050e186416e850d0ea21d4c73f86e10e6e1c8411f82c509023dac17c8449089616fc2e0808f0391072e063850b00b2094c18a8051039504160a3810484df051c56441c78d12071c5934105959a041450e40c78a1601641298f11026a3e1c18a8019060e13cc263850b20aa184c7268e750eaa181c063850c84a73c440a185091f0e0c542758205097e130c1838e1f20a908c621782c683eb414c57941cb94222a9454e9053155d01667c3805882470b84149405980b2055c4ac8123148102e60288a1680b33e1c02c805103ea02e40ab84f30c0e1d4c352879521d2094c184866f039502e60fa8943098e14241848f2b031e003409a80b8830f17fc0c341f580b2014419280270c0e1d4c352823121d207d2118c059064a009c303875d0e0608c401a89090d4d08c602c8325004e181c3ae870304de244c02c823084df016419280270c0e1d743818753088a13cc263850900a2242c0bc82fb05fa0c64346891f0782052c49283c30c9e248c49688ff09d21fbc0f2824484a701443968a0c848b0bb476a423184ea1a9a0e3c4f316662b4c5398421050e0c7c16e86190a1a1dac16240598462068c4ac8f11026a3e1c7958059001a02e605c84f300a214343a887371c9a24ac32a8619126d0166788813500a20c240d6802709e6016430c8e4d0e821b9c3a48942838b10a44ab41ad834e24820c5c1a71289061e16e8630828f0b74165411b850e0b7414e40c7834e062a02cc1a714bd014618180510516016401a824480b30c0c18680510a1623d46328f2b00d63e1c744830f0cca415405a85eb14d5014618681870516014401a830f018e0b5408d805914b21d74381826f028d061e0c380c7861a06b426684cb038a0c3c145805100b208a40e3826f0df238cc0638956838b0a2c183830f00a201640d684cd09960c8c0e241ad851601443488058830f0a2c028803512dd000e3528e330c6a05ac0c381ad0005078e7ad8adc80a30c3c028850b0606199425281e283bb14540e1c4a503f90146186805082a738d44084051861e01420a3c303132d01461818b6d00a213dc28887530eba1e5438181471022054c0e1414796da13dc28887530f2a051c11a89150c9e243a0a3c1470385071e26584cd122907167a78956838725143968a2e82a7051c396863f0bf224f20a3ca270cde2432028c051136a01444b782e711f501460558050823f27bc4838f7b138102ae0ae8f1080a30c34795850b06060c3c82a850912a63bd402880ab00d63a242f586271fe6054a055c49b0156070c7448e7d0ca63a440e240518a160c0c18790551dea032c064811f0a12254c02882af0bd6051c31382850b39051e2859055093e126c310848d1e7e39f42b9843f028d0146181830f00a2009c27987ff120a14443a9875d0d4a1c0c7da832e80a3142c181830f20aa02ac30e81c700a21e020a3c2530a2a06443a9879503b902ae0a380aa865f26ec7ad89b88643015471d81d485ff437c3a942b9a0d611ca0f1c50b087e07f468d41dd93ce1ba44f1415383c238da03ac07502f5046e0f18153057206740f182b9061a0474184807709362db408d81dd0ca22cc47bd8a4083bb0c8c05e82fe8237046c0ee42ff9e860b9626689628573078c01a82e50612126c18688fb136a127c60d89ab134e17e427a82b885ef068c47e42e9834623ea172c30905c90b9e82185f913550b964da89a7093613d432789aa85ab132c26688fc8573109476e429b85722b7a0f1c03503c6091618688f483c700d408e8027061a126c122807703c5091603b899712de26ac47d84c70d55078e27b8bf31c661be43a881e31022150452041e38a822c0208eca5300b30c0c08e400380b2000c0ba413b861609a208ec03512ee298411a830d123500be09d802e806b00d408e8a5306062982091c4f30e59047608e8123006a0c14548411d8246078c08e41f589e61cb450b41e3824600d41838a90839724b43968a18834b17e4493411d954e24ac3f28a168173142c08e84f3017105f62188429152905ee0048efb2095048e185812282630da420c88230bae12d40bd904a82470c0c01a830d12862be43f28a2c823b1e4c396811a81df10c47ba40e3953a035616f81ca811b069414d4035811a294c046803506262824071831512360c942668f7b051a0a4c7ba824505b213cc06a40e3885229b201ac08d06160c3448d80e3099614240d3811d140610a427a803502fa1d4c3ab8a050d4a1e5438f812f205a05dc16487ab1402025c2de85f1136e434c252834b13fe048c077849b072a0da4006412382fa281409787950f5617c416485bd09961a940bb809721a60d6425284e3210a3b1418c89fd05ce40cc0f1813107d60b5208ec1a71ef63ed414686a5048a1d4c09182e881c724745058f7b14dd) (ReplayFast.packedGroup 6 0x6640c180350076028c279819d1572132c188892b003e2a8c0468235130608dc28987530f2a0b242de85bb0d4a40c404b81990a161e0477a82610cca092c01981c113a1023601d8199152100d601d811d01320c6c01a80c10012028c27981bd0622023447d40c1807604741528099807600d40cc89970132133401d8123023902660cc81b3128501de13a8a4080cf0bb40d7403b833a00ea029c31d019100ee0cc800900ee00ec01380530622066428586ff1e56069c0a3892e80a706640048077004e06ac01dc009007606640d18311031500ee18882e50132030401d82e1033201dc0138a590eba1c0c198826d0a16415430987550cf218cc2d08c3b03c61e045a189fb1dea014c2ef826300ce0bb400740c1862200ec06084cd123a09cc0e288128183066403b80270076064c53d40998076026418882e48133066403b802701960c744da403b833201dc013850b038629643a8873700760c4482a8afb128a184c21480c5094a2b9c1b48153024e04d425a8103031900ee188819900ee26640608027038629643a986a5128a05dc0628099094a2b9c57d8a590ea61a940ba81990ea21cdc73f888709e602fc01d83690832208c0f484b5078a1dec23e86150bb503060cc81c300ee009c18881990246266452c87510e6e39fc2798945018a12945738afb018204c20e1c311045106ce1888008835f12b4010c1df00410676189800883330c1400440d783d6130a038ce9501ae01c20c9c31b0195000e00186fa83072a447ad8a8482fb00ac190415389f20af20a5c14b1dc904b60cb8fda8233066c40840ef89ee06ba05cc11d14a1023e1d581b28117197c045404587560faa00fc42f1eb240b2004c08f09ee007c2668009008a01440968a4d0a221d4c3ca8705142d023e022808e80130114004801f033225ba00fc045003e0c1c48940458172129407780451ef62c42077c11909ee03bc022c01f060e252c0a984cb003e046427b830700a205f4022892a82fb067408c4153803e0c1c4a5801f02fa0464183800902a6258c1798307086214543a88e33051e246c13c8c3c82a70c1c1848152808b10c4022417d902e007a08cc01f060e002447d8f7b134d02e608c80b91481048e0ce86908173060c27b8119017205f452640b9862a060c08c8123023202e2091c1231225060e004896f0233007c183811912b23dec598417d833a193a08cc01f060e046427b819d02fa08ec096811909ee0674327896282fb0144396892a823304b400480511306052c08c88fa825b0c2400f4119898e0464151812d1369054e0ce82f6829706741744145817e106209cc5ff168504b627b819905fe1442091c1990475048618a8b0c823f17fc16e82e2820b170c58640cb89e620ca064c31b12f102b61488a70804b0c6475b401f8192007c0568751003e032400480cb004a38cc2858af9132e432c4078ac28197032400f8027004a014454881ab1619009618a8024815b094428a407585da07c200fc0c9003e01d406581dd063a01443a8875d1c661c0c05640cb803e023a03ac01f01920024065807512dd032e02887510eba38cc381896f063a02b614f80ac80eb13dc03a86f91c660a7c2a08a3880eb13dc0fb805100e902b687d8a0e803f032400f88110e021c940ee80c9003e13dc40887010e4a1be4719829f0a822cc200fc009019209d40568813003d03260ce8009034e265a062c23b160502be10485e11da1023e004896e80eb15045084053828a0482012c02500a628b47bd8af880a7250c012c025046a0024028896f099a3dec091897c804b002447a8025122625540a9829e808b0a9c289403b818a04e40c14025801223ea00fc00900a2260a004c0250a12002400f830706123e1c0ab8ef50076418404a850b087a064c7958f11006a119c05880ab12a6056418080451a2e320c14b8cea808b068c4ee82dd011d00ee00f8009060e02c4285843d00760cd412d401f80120094252850912a6007c0558ef50a1610e428480510326174433280531c3202d4064834321f207ac20d8301015e01146e4401f804a142c00484a508720c54058801f050200ee05589bc803f009400480ab1dea12942848953062a126c065817b003e064c06480b109ca142c21c805100ea27b422f808109860f3429e85b712320a1401d89be80eb009424d8ef5019605ec004819300a2126c7959067038e072a00fc19309ca142c21c8509209617842ef826321f2088c0f5801f0b5e3194261851508be3bb43a981911cce1a9414d40099e22009427185090a1612940ac8009097e40fc261830108be10fc747400980123c440ac850912a6009425280ab1f0e01d40ab8ef51e560c2401184e300a2142c035843f06b6041471590671e1e173415c41058a1610fc0fe80512096098c13082230b5e047c0c889d5028e272a004c0250a12008c24d8008804704a4102903e8013014401281570012008c2188429094a05f464981ab1625008e0118009004a142c2528053850209a421f86651b41008e028800902ae13cc012850b1dea03240659055004604140298750820b143428a81a70451014e39b8f110c26138c09a814b00a61204833835b08863c3c2394009804a070c788812d00120094028850b029614f483381c909c6142425f906100ba165408280b48393052c0e4806b06b6072e284850b0156)))) (q (q (ReplayFast.packedGroup 6 0x34204dc0990232026403580fd130501ae03b892b032a02fc04d8099023202fc548807712560264280806b0d621a947db8aa30f4201dc49586b10d4a3edc55180990a0210d454c812b0bae196a035c0bf00d62a42095c6b50cf605145534009801204aa094c0090d1d049e00488e2824b00244c5412380122602090c0091671047e0048b2c823b00245a040bf80122ad41f085d706122ae42e98663017e0c1450b40bf954e002403b892b09b2024435487230d4639fc7198ab50a0202fc8658657150a2a8c31284dd1566149c20c84351531046624e8ab2821300243318ab4820300242518ab4813700245488ab50cbe2ae40cd831d006624ac26c828d142e2744080809b14a609cc01a90711566126c556410180122a4418e8ab5150a05fc16f8ab30f92125c556409b85da09dc6f54091832a3c82033c9111c7d008604884ad04ee019c12a81090496082c010406781360704033409b84ee077c176821881230c4404d827703be091c6bd8091020104262b286cc81e3335c12f8c0281cb002449981a11581015e00488a280572e0465e8ccd042e087402b8ce7023200ac0728c46805732f45c0802b021233aa015c00900560e244b287150e2e03c4750872f1806011c048876119de157476b822b1e2a0f3c2194119970232f46668217043a015c67380e5188e0464084826119d6101467840e581ca03646758fbf180504261d68ea5021104665c0899501a6046460180f119d60eb47f48108823311dc78c405780ae00ac1c281190d2a3e9208cc1191db2162c78083cf084633ac1db843a82330e1402b802b1f9d042665e8cef0aba06a47df8c030ade06e435c810919e615a42d38b770b1e33c400085b30bce0fc2084cfbf180606e435e87730aba3fb471f846b079e16344888cf10c721722083c00912c1041678886190c45000e3e48197063a1364096829900061be207ecb5d150a03542518aac8183030408c40f7801205e452440e381c625fc2fc898481c717ec12c40df829e03da062c3ef1c45028e05189f30bf62732051c5f90bfe274a03ec0ff1de501de183803280e300241ab4051802e127400c4033802e006424e808c805300240144017861a005a011c009020d005e183801700660c44011820500a2260c50b81190df238cc035c29f154d00ce0288a90802f0c4403b80510066008c23a83150a0217441a18a910876128c0d885d5002e01f45ae806b00e202ac4a981251936025c05180c501c629fa062c4d50c821e6c39183dd154a08b454a40a395362a1c16f82d6802f0c740cd8aad1a2a33fc693801708aa321c0b08b8b01fa0e3c3018a9a80fb26144b5897d20a625ea03bc4a700650126281804880a30c1c01984a3062a01f402880a302de0b842fd80df062201dc3898a410632031206fc0d50abd028e03e831500a2008c05180df13220c441028a2703ea2baa06fc0230dd21e6433c8311030e286c4c38205157a414c55f40a381462c02028c051168605bc38980df062209d452640df830e326401240a3823e157a028c023158a2c0c0c3811f0f0e26643908311040a28bc5788afb01420414028407d8066128c06f80a300660c542ea802316ba0b842fd8311021209d403e819b13561f443098351024e259a03ec5fb00fa048c670410992de29040cd814881bf028c019802309462d744cb850109c211d458080df0782130c4ef87ef03be0bb430f845081bf13ec0b5863501bd028e01984a300660c5409082e106222d742ea8a4d04ea04241a884a70afa047427d80a3167504764d689a9133e17fc08e4109824200cc5ae831500460b842ea8109135a17fc4b4812783be0bb41678cf302ba14945dd80fb1b890426090831500460b8418885d5149a09d427d819b02120a1467085ff13e5030e0ef80c30489048e1768284823b0da47034109863a0bb46f5810904da38cc3af410983be0bb416782d1026a193473481888067002455a83070065040e00489f68197002452440c980122d22062c32b0e6a12c40aa40a3833604fa019c0330012028a019c00900660c4418a8b0b20aa292c7958f110c2609d456d813505a60092019c3110065025600489b28067002400f89b3001213ec0cd8a4916720b8413a813e804700cc011830d14a5008e183802308ea02541868033018a00d44c140c5861a00cc54840238066008c18680b880470c1c1868009018a142406480331e562a0c188868f0c3228543e88e9d1556008c55040c9801200cc18a830d156d03161838033061a00245478009006a2602056c009055102660048ab4806711d40198095060e023204acf1102863bd42708503207e418409480950986387c0f78450811b00240844033811a128c0568099006626ac14480c4815b02342518099063a13ec01980ad018b0b8419287a9062209a2060c6f91c660a7a051c639020d02661838a61060e265c183808d094602f40198639051606d42ea831104d20a04631408d801200cc31c8029060e1992029c00915b1014626783dc806700cc18a8a7a80670c544da8033062a09cc029819b20a238cc37c8d448077002453c403589f60a42019c30700120a2c18a8b0b1332298c05e831104d20a0425181b50baa318a00fcb090013002400f803b033206cc0d181ac8013002400fc30b00a10026004803b014613cc0ce8ab9099608dc289875d0e06) (q (ReplayFast.packedGroup 6 0x3e1c2e78503094e3a540c7804904da08f42d7815f02ba0ce429289c3008e008a084c9df0066042208ec4a313e104260d089048187042406181a111f5045e292800880c3046c0308d41023e020407780c1172634f40b286eb0bb9018608b8d3d023a2e4c1de8009023e020406880611a75047e08f8008823b002408e8081023f14946a3411d822e34f407a811b894e002208cc0071f85045e1218b930b220e947738d3b020202041d08c5701c232ea08acbe71c1a03d46fe410f86f6008a00ec5eb0039035e78880b51f163bd401f80d68217140400441098336030a083c98f034223da00fc391003d01ee03d801e820b10b400f4103884e007a080c38f003d03f61c6801e81ef0e2c00f40f58712007a077c387003d03961c2801e81bf0e0c00f40d18702007a060c393003d02de1d880c080b7016c05b40cb84263eaa01fc493007d02662b480988193022c1858a2c8087010c32540c3928606544cb40c189461a6205dc241128502e626e8008815b04340b340a59f8a3a3201bc037003d027626f8008812b08342d74091803e0534682406b86d2007a01bc0a51c522ec41c48dac80470efc01b801f803e2b940118057893a0022011c00900462d7460d80250612015c14584a30baa073c699402380ae002456384a30ba6184c184828b039e0b74011894b1632046c70b8b1680af0c0c54c40258cc60022011c01f060e2b9200fc3250066008c532831b003e252c02b8b1d09b20a341858a32803f252c011801f064a0c4c012831b205628cc04886fb206e0b840354091862628cc00f80c300d70c3c035402594ca008e012802301822c4202ccecf001100964ce8059004a008c1158e67003e2c7404e877909b21bdc821806b051a0a4c35485f10bf20be416c86d1162a424411c40258012008c1158e67003e0092011ca33004601664a583250065008e011899d06260c741858057803e2c7487e8a9880a7125c004402989460022011ca3300460024281801f064a2d747c38ac7031e009c7ad813500b1009632f80ba80470c2c035401f864a00cc0d0894a802f02e404540098012008c0858017003e022c05682ef00ad007e011810b002e041c06f80530052007c0bf809501ea1be4370810480470024012800905b2037c029801f0632008c077808b01ca00cc19681070df61a9487480c880530024012c2f302050026048800900460cd401440098196034406f80530052198407780e5011600cc083801f00120c6426b809104da0cc437d86a50df21b841438639024e02740128173044e089408b811519de08bc16085fd0be617143b881e7039a185c0e982c281a3191c01440918122008c00f800901ca335c13a80cb8626032a064c49b023902461838107187a032426c80290606022c730879d0cfa03dc0a88f87012a024406840f7860e041c61e80c90606022c06f80530c3217ec16e8e1681eb037c029801f00ae3d6a077c0ad062a015a06fc0df1e56052c18380e58066015a06fc0ad01163cac04a80df003e048414f8e330df207da06fc0df060e041a06fc029015a022c33080c90bf6410c068c3050195030e0b4809d021d02fe1108f85042d02f62ff895a817317ec09c402582d20c6401282db050e337437c84af0dd902de2c2836e805700ac67440a59b5e36d41c28bb4814302940508f050c15028607a89f8813f027c050891280db0e9c7404037806e06442508346800b14fc0024037832200dc1c78381179d00de5e183891ba100d62be8c1501b5008601b8003800601b4181808a800702f4595806d01160c344a68aef034200840018acb016e2c9406a830f165d000e08f806d01160c344a68b5d13420c3c18e84fb00062cba010c11f00da022c186894d05be2b2c4f48b5d13420c3c18e8b2f09b20a3401a8a370042299a036c0bf13423e1c595828b017201b400b81a1129902fe14580b9033601b205cc11f093a2bbc05c8307129902e608f82bb023e02e45658b5d13422cac0ca813281732cac06189a1017202fc4a640c3823e1ccc372873f1d6a0aea036c08b00da2cac08f83250066253409982ba817f02dc08d8b2480db047c1928033129a02fc4d08b5d159602dc0368b24817f02fc170831d06521be4719904f164102fe1928033129a09d451b8f87062626845038b2e817b127408f40b78946047a04dc3e1090a174a01dc27900760f8413c830914f609e413d8a090cc60c1c181891b01163ec42fd9043032a40a44bb408d84fa2682038c913078e253200cc0170031002605f80091e56023437f4009817e03440388625015a009c00f80bf001203940118029063a13ec148809b062603dc37c8e332082061405b8135018501c6068801f017e0b6403880ad0012039401181df0626091418e80df026a03dc077908080e302b4068801f0136008c03880e5017a034c622831305010396170812281a33cac05fc01f02520b7c056819b01ca049405cc0171f0e006204dc2e1017102661da80411f85022e04d8ab900d60c24548406b864a01ac019892a80d701ac4c180bf013201ac4c18b5d150a026c55c82df0202140c23a861903420004833865f1d9e3c4405a84a702ba254c24a85951532022c2d388ca813701ac4c1809b017f3e1c559409b813201ac4c1809b01fa2a4204dc109013201ac4c18b5d0a06026c5488f8712a60ce42e983e104b6) (ReplayFast.packedGroup 6 0x10fc0e8800f06a23ebc098857d00c215ac299865b055600ac4138d82805708240158261177a03840728c66826301842b48db2825f01841f090f5055504b621f843b09ba0194006812b9e163a5c20041278b4a3d9a030c00f00c103ae0758ddc820735ac0728d6e80c3084410a80970ad615a42b385a500c2040c6c38d9d01f61764655810502c63242082c457036d040e2d28f670b4a040c08282ab0afa14146c44105874207fc10882648207084410a85690b4a0024292809481f72ea40728d8e81d737c40728bda81d32e1c0728d06812f169404b80a9820a000a04bc533025203ac2b485a50ad6159c04b810301f602a40748213042a362c6be8161052a0abc04540e98ad215ac07580970b4a159c2b2841d020603ec05480e907fa006c5d28b7304222ec414a808b1eca0aba081ccd9042603fe5c180f519f102a603082131729025e07585a5020615942b4856b01fe33fc04b8a3d046632fa04bc0ff0aca15a420e85a502060ff404b824f0ace02a41898955167640c4356879f0dd23984598808b025e3212075c5650ad210742d2810307fa15ac29985510202034409380eb01fe04b4095813106e6342a098c101171504b6660837317322dc2095c097079e00e4119862d147a1b0405483130e1e255459d835320fa19ba093c5a501a204042b4841d02060f3c2b585670a661544094812700c2084c5cb41299ffa0022093c039024e08441098bb300360a547d1808b0d820c3c3878b3b0bf20d4a093cd93174e0854100815d1afe35846548295056a022c1568ace824b197c78e4123970603f45c44121820233f208fc11f01a203d45e5411f97ae04046ec401b803637d45ef80e51bc10476705810117c9044e07e801f17b5044660a87770cb902f605e892c806b00d4004410f8cbe0022084cb911a0a041e0728d1081e72fc470280e51bd90376036805c817f020473580391781006e00d8dd501ea2f1a00dc101003502ee07b8b86809301245c340af9a0a346c0688d1080bb01740578cfd01a23422057c0fd01de33e204acd8d1b2a03945d7405d9a0e33ec06f8d1280232f8c0728df8801f046c004800f04da330c24e8019012a003c251800d04da0bac0b282f30cc60f842e9850100221654833853d0a3e39e402e83e7134a25d42a58fc3005d025600680950157259c0ca8904812b003c136823c801f003401980c3001d024e5e480d117a901f66f18df701ca2f82024cd13003e33ea017c1210091006e5e980d117bd003e017800f04da024c00d80ab0275006e004849d00360254017809305e200cc251800f04da0d44292865f137a2d34033807c812b419c2d8401b805e024c178800900661274251800f001a09b4234801b04d1024e004849d004e00cc251802f001e09b404a80ab0125006e00d89bd169a02bc8398112803714941a890670afa02ec062801b1f8502ee0908b90815f26f45a68b6f2186043a055c2ed03be02ba04ac08b017604cc1018b008127002424e80270066128c006808b012626ac3598ad0812704cc38986b311f5020e62480f7189901265c18b8901be2e12017c109005e0122008c501137a2d3429384dd002101f6864830b1e3501260048033093a128c0458049004e27c43eb8904809327c42ff808a803725d44d2400f801e006c017c30b0239006e00781090012128c007800d00361754051802f1cc63142017c0eb01ba345c60780c5204e16bc6808d0d01be348200dc00f06260472007c009001e006c0248525093a009c01984a3001a415c6888c5500d609b40178955134e0334598815b026e2b3a017c06b04362bcc4c78137088a00bc1594049893a009c019800d00fa415c024407d80d60082024c0e70a4a31c2010c107033601f200dc00f093a009c019807f02ca003474a801b01ce03fc63480ab18d9006e00784a302ca058400d82690616008404a80491d9e1752024c313129e005c0758c5080430c4c2ea8020803701fc1368bf500661274251808302ca05740b081371d9e09940f980210baa012426080930222006a024c5010baa2bdc1a88521098617b4228830b0e750086157801718a203ac68b400f893a128c041807f02ca003402480bf1d2e3c2c77785011d9e003c18580f30986114429b81411f860ffc01040f39d9e13741a285d1004102fe03f8033001a03fc07980271d2a3c2c6138c23015701ac193810700fb065449d4049801a01fc251849d0a3e149428c83511d2e3bbc0f2400f8baa005c03e8ef11a2d00360048b5d001a09b400780490b5201e628184a70156254c10f40498492277a007c009001a09b4182823d138a09c44df400d8012129c1368f87001e012400681bf0106140c5ae807920ce254c05f4079801e09b4024800d0a0633445ae904b0dae254c3d9400f801a09b411e800d00ee09b425380790092140c08f800e80f33e1c0248cd116ba078413180b520963a7c03c400f92a6003a08fc5031f0e01245ae8ff30b4e419c2b3835100f33a2432f8316801b129c0068079023b26fc13a89de80f3173c7c3800d16ba05ec281818f009201dc189830b004e042413682f5094605744f88079088a028c0f6845d05c22402006c11f1f0e0c24006830300ee022c4828133023901e603c8b808243048467e80e51a11048607b801f19f103c660380f7181501e603c80f119d2011c0728ce6823f))) (q (q (ReplayFast.packedGroup 6 0x3d46ff4047808e0574014808b00b20c2c4de83030509016602c85d4811701640af8029004610240ac82af008e057405184090142022a023c0230052011c7118fc30a6e12240858f8c804705748268022812f0124060812080b72e240778b8480ab0154029c12700a603d45f540559c2237e407b8be280a703bc093403d976a2ecc0778bb6802b03fc0688101170900160028015007a2f445ed80ef17c900f601e80c101ea37ea01ece0b01ee37c2002c015007a001406f843b00a60fbc02a80ed1851015607b80ed186d012e030808d1fb2012c23683e3008a130c29b810d00ae1142029cd0b01ee3472002c01501e615a4046806100ae00a405b83e300be0014261403d822e2fc2018c03b0671005600a80fd0062045c5f8801f00a900c607e80150226047200ac129002a03f46f3401580b62f14072811900a610245cd8559091e2dec246803d090e025c7c68b691eae00c45cf80150d8e3a840dd828b0c522fb47a480a482330464235812b17d9016e094805a825715f4544412980ae00a408cc1291d2a14cc08c40e58052015c09e405b8182016c6ee40df81be379c5e280f71ba5037e072801f01be2f42049c3b3068901460288bd5018237da03ec07d0126040407a8dd6824f38040608bd681e7045c07940e59bf603945f241079a4a041c5c841058012041406f80f71795049623082a0823f01ac0044107803e3412082cbeb01ca37a2081c033018503f62c8805e805b02e47324009805a0022037c06f001103ee092800881f33c7400440eba0ae002205bc0b70011026e04d800881d30d4400440e7833e002206dc0db001103862e980088193380c00440c79e4e002205fc3e10011025e27f8008812b146c004408d8a320022040c4db001101ee281800880f3149c00440618a3e0022028c0ef01ee2f82021c3390e960b3a006c5af001a16c2008c11f002100b65eb802d1bf2047c0608e010ad23b9c2d8858d01b500b62518bd71a2201440168dd9018a03b4615402d9a22147c251801f005a01847008dbd0b5e00342d885a71c1214fc2c98d711f521b1c750800f01da36546158207201a353c0218fa31222381a030c163192a057c65a84a3003e38047f885af1a9e018417881050b4e3f14703407182da00342d7406f89ba1a12031c58d00bf16bc00685a680b7045c6f64055801214947104039807201546fd80d11c15015607e80df1be100e66f38dd301de3772015c071032a0232006c56b012e003404085670ad2169401c8f570402006c0308079052a159407581fb01ce08cc01580090cc60324193804f81d233ea01cc02b0ad6025c006808100c215a42b285670b4a14cc0278dc11bba38546b980391f461ae471c805506e62e645ed8c731f52016c326803c80ab018404b800d0aca013c6e085671c2a15ac04085691bba00e47d186b91c7235cc2d280eb1be2084c03186f302563d8407c404f8056003403080970ad615a42b385a5001e0154155864d049a013c037805f018d01be6c08daf1b6a084c037405f80be0254109807b00fa1ae415b858903ad02563158d9e80bf3674109801a809f0154155824d005619342b58097001a020403085690ace1694299855106e62e646c48e8d1f5a02fc23a804f020e017c36386c91d421d140dd80951b8a32bc6e385890bce0afc30d405f83aa07642c48dc7056a32da02ac00f0ad6025c006808100c215a42b385a50a66154402a837317323eb405f805f01c2016c6348c7509e23102070cd691aea15f407d405b80b62f746e18fa90afa386a02fc6c71d4206ec04a8dc51ad2370c6348caf0b66095c02f857d1b8d025614a8bdf18ee038468b40558ad6025c04080610ad215942b385a500aa1b1c750807b042602546c3405580c2025c2b485a50256084c081805500f1040e0818b9c80ab04b45e68df300aa3ea42c281db00fa3db41588127196504b6031875917ee3c24158807d20ce12445bc80e5196104ae6c08d631b1e018c3ac8bf71e1232ac1588d9f024f124483341079ad235d407dc62b1aed03e612682ab1c2500ae04b800d0ad21694004802b04023d5c00840e781f6361a008c0111bc900ae0068061012e169401540c79ac6040c1098b9c812b00e480a80c71f4636741198e1480f7020405f801b1f4601e66d78db500df03945da402b8ad602042b485670aa237946bc8dc9007206ec35c8e3906a205c4155824d0de615f46fc400d8ad21694015800d024e01bc21f807903f63d5c04a810701ce2dd203ccba118be038466a406f824e003401588270402359c62f80e719a900362d2843f0a4a00ac2d285690aca00344138201025a359a006c5a500f214cc5cc802b001a35c40728ba0801b169421f85650ad210ec26e8533173207ec037812b001a025203cc5330b4a2e640158569024e35b4100843f03f602545e580f9033d00ae2d2843f0a4a169421f856503a215a47d7802b104e01ec21f843b09ba019403c812a80f70d4424e90670cb604dc155402b8056169421f83511f5e15f40e8812f0ace01842b585690a661544104813102ae419c158865b05560934130825b026a01ec5eb85a500d600cc010407b80f6038402a81d50d8e3a8409980e518d63e8c62c413398b604cc6374135972204d40728cc10266343209accbf1a0204ce14a817c8263127421f41079722041c0cf402b8b4a) (ReplayFast.packedGroup 5 0x3bac7aa840901860abc050802d00fe0194034802500021934087805904ce005a016ce810132000c013803301861024157804100de0224012800120ce00b40878017802e0334628402588f60fea003cf11023600ec0128057008a02e40748029011a010c0268eeb20ce00b40038180809b015c0068e81012100b605387ef1c3e00b2022c43b0077015c014811b0032024c036802b023601dc01cc00301860172012c0031e2201dc0618039004a015c05c808102360184049803a80733c44012810b018e01e47fb80430cb600a43578038804b3c4402b80250087000c0814025810e03ac043802500560234014865b007302441558eea804b021c0368025015d00ae006806301b500960148093003302e408580788007015c08d80190056009419c80030072005401d821301b900ee00a85af01b900e60018019004a0ce4015811b0072209c04880390d5e02fa01cc003004a00ac08d8057007200d4017403980060094015811b00be164408440038032046c014803900c20234021800300be02dc757853f07c6059c24484c28007015c001803b0052046c01c8019004a010c062802b0006012c0b3904d01a62e4407880d90105010e08d80250032000c02b815d0082010c04d40398052046c01580390089005600a80fd0091011605b809301ca004a015c00300ae00ac01dcf2b013500ae1848019060e000c08d802900ae042c01280bf01c20c0c19c85d501660c1413f803b00c200ac1e4809b1f62130c2448e1f011602b2015c5d10056389a01dc079017202a42e8802b1c2900c604b80128033000c17580570135000e02b80190612000a002c08d07c9000e12680290006045c18185d500620014795803a800b09340018117006200a418185d5000a3c4401dc017015634ca018c2f3006100160018117011a001408d805702ba057c826833904f20384026906700160114055802e8007000c01cc0b901910016126811b00be16bc03185930076099a001c305000a046c05480b10072302404f80028073046c21d4005860a174408d843b0052015c0858071022201340158005012600e2026c02502160132059c0b3032a038a059c0bd0bf60692052c0a50001016e08a805b01ee03bc5ef405b97a603046fa404f82360412009c05b0025005600a804e812f046c02b81291b12012202dc05b01ea030468440498092025c09140139a0e02ec68940078026001c7e1835f0a6e0f8c85340a581663272051c25d1de9028664f8ca301de3282045c33903f20b3a01ec03d011636d40608db6811703dc07a8dbe80df01bc4ba835e80df25d478580cf1aba01ba02cc26b050501460288e0f17d2)) (q (ReplayFast.packedGroup 4 0x1c08d8009022e008a001c009022e0254000811b1e5601c400180430091000e0018029000e057c08d8009012a01c40008117008e10248268075043a088401e82cd05020144185862b0baa016a004c011023610ec008808d00c2003c003815f0002046c0148015003210241f1802100e600241108017003e3cac05184c3205e3a2a004c02902360054008800300ae009c007800100110086014811b0032102400a80110006015c013800f000e057c000821d0013005c004801f00d63cac4eb89ef13d603544ed4019802a003c000804e802b046c01540118032003c000811b0052005434c8010802b003c000811b00a9003e003811b2099001e0038021023603f42d7800d00020054007821102cd0086000811b0042045c012802d020e046c094402d804a008408b80010236005e00b8b90804b0084000811b1e22007a010c007023600c4000c15d0001007e08b80030066015c0138021006a047a00bcd2501ee344200ac11b00ae005c08b8015012e3abc009401782362e4400b804b01ce042400f8d891a49005e08d80151a36025c7578052800f000c0198f110185000608d80571d02001c08b8f11000600cc0008039001a032c061800f8006015c013800f0149000602b811b1d02000c0138033000e025408b816502c200a478880990126) (ReplayFast.packedGroup 3 0x3021e0024001809d000e000408d800500f201ec8268043002500160048003000e046c000802900ae0034007800b000a007a007c08d013a021481083e3024a03e2002c0570052001c001800d1e563e2c04e803f20ce14f400280fb003a02d2006c08d0012001c001809d02360004014808f0016035c00f400ba09a00ba004c11b0006043c0154003800e046c01480570006003c0048063001a28ac825800a8013001c004811700ae046c014800102be000c007904d0812011c10e80130442004477a8042802309742d486d8801f001c08d8009022e00040af8029001e003407e806700fa00dc315801a801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25658 : (runProg 6 (evenMask 217) (s25658,get4 s25658 0) p25658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h56 h60 h64 h76 h80 h94 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s25658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4258 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1025,Z5422,Z1025,Z1025⟩,⟨Z1975,(R Z6934 u80 80),Z1975,Z1975⟩,⟨Z2965,(R Z7786 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4538 u56 56) u120 120),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5592,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2212 u44 44),(R Z7192 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3351⟩,⟨⟨(R u8 Z374 8),(R Z5077 u20 20),(R u8 Z374 8),(R u8 Z374 8)⟩,⟨(R (R u29 Z1483 29) u30 30),(R (R Z5734 u56 56) u120 120),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7450 u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3618⟩,⟨⟨Z729,Z5242,Z729,Z729⟩,⟨Z1819,(R Z6782 u80 80),Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z7635,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4336,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,Z5449,Z1041,Z1041⟩,⟨Z2032,(R Z6981 u64 64),Z2032,Z2032⟩,⟨(R u127 Z3042 127),(R Z7836 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u8 Z263 8),Z4599,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u94 Z1346 94),Z5620,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u108 Z2279 108),(R Z7299 u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3430⟩,⟨⟨(R u76 Z489 76),Z5116,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1565 29),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2473 108),(R Z7476 u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3672⟩,⟨⟨(R u8 Z791 8),(R (R Z5281 u56 56) u120 120),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1850,(R Z6817 u64 64),Z1850,Z1850⟩,⟨Z2628,(R Z7666 u64 64),Z2628,Z2628⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4427,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1134,(R (R Z5490 u56 56) u120 120),Z1134,Z1134⟩,⟨(R (R Z2082 u72 72) u120 120),Z7060,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u8 Z310 8),(R Z4643 u103 103),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1381,Z5658,Z1381,Z1381⟩,⟨(R u109 Z2322 109),(R Z7402 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3495⟩,⟨⟨(R Z536 u12 12),Z5143,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5843 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z7506,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3724⟩,⟨⟨Z922,(R Z5325 u20 20),Z922,Z922⟩,⟨Z1871,Z6840,Z1871,Z1871⟩,⟨Z2753,Z7707,Z2753,Z2753⟩,Z4164⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4486,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1184,(R (R Z5538 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u108 Z2165 108),Z7110,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u8 Z358 8),Z4687,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u60 Z1426 60),(R Z5709 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2359 109),(R Z7431 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3572⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z5183 u56 56) u120 120),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1761,(R Z6716 u80 80),Z1761,Z1761⟩,⟨(R u49 Z2531 49),Z7569,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3767⟩,⟨⟨Z969,(R (R Z5374 u20 20) u103 103),Z969,Z969⟩,⟨Z1950,Z6861,Z1950,Z1950⟩,⟨(R u127 Z2831 127),Z7745,(R u127 Z2831 127),(R u127 Z2831 127)⟩,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4275 u20 20),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1029,(R (R Z5427 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1987,(R Z6938 u80 80),Z1987,Z1987⟩,⟨(R Z2994 u124 124),(R Z7796 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z190 u72 72),Z4546,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1261 29),Z5598,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u108 Z2219 108),(R Z7199 u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3361⟩,⟨⟨(R u1 Z408 1),Z5088,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 (R u93 Z1530 93) 94),(R (R Z5743 u56 56) u120 120),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7455 u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3633⟩,⟨⟨Z750,Z5248,Z750,Z750⟩,⟨Z1825,(R Z6787 u80 80),Z1825,Z1825⟩,⟨(R u49 Z2590 49),Z7646,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4351,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1056 29),Z5458,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u8 Z2039 8),Z7004,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u60 Z3054 60),(R Z7848 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z293,(R (R Z4607 u56 56) u120 120),Z293,Z293⟩,⟨(R u94 Z1351 94),Z5632,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R (R u108 Z2289 108) u124 124),Z7334,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,Z3455⟩,⟨⟨(R u76 Z498 76),Z5122,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1627 u30 30),Z5802,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2490 49),(R Z7481 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5290 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1854,Z6821,Z1854,Z1854⟩,⟨(R (R Z2676 u120 120) u124 124),Z7685,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z4132⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4443,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z5499 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u45 Z2095 45),(R Z7073 u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u94 Z3202 94)⟩,⟨⟨Z340,Z4655,Z340,Z340⟩,⟨Z1395,Z5673,Z1395,Z1395⟩,⟨(R u45 Z2331 45),(R Z7409 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3503⟩,⟨⟨(R u76 Z543 76),Z5152,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5864 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z7514,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3738⟩,⟨⟨Z930,(R Z5341 u20 20),Z930,Z930⟩,⟨(R u109 Z1905 109),Z6846,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2759,(R Z7711 u64 64),Z2759,Z2759⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4499 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1199 u95 95),(R Z5560 u103 103),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u108 Z2175 108),Z7120,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3318⟩,⟨⟨(R u8 Z362 8),(R (R Z4696 u56 56) u120 120),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1444,(R Z5717 u103 103),Z1444,Z1444⟩,⟨(R u109 Z2363 109),(R Z7435 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3581⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5206 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1770,Z6726,Z1770,Z1770⟩,⟨(R u113 Z2551 113),Z7580,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3794⟩,⟨⟨Z985,(R (R (R Z5386 u20 20) u56 56) u120 120),Z985,Z985⟩,⟨Z1957,Z6872,Z1957,Z1957⟩,⟨Z2916,(R Z7758 u64 64),Z2916,Z2916⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4314,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1033,Z5436,Z1033,Z1033⟩,⟨Z1998,(R Z6944 u80 80),Z1998,Z1998⟩,⟨(R Z2998 u124 124),(R Z7807 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4560 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,(R (R Z5604 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u108 Z2225 108),Z7230,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3395⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5097,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u94 (R u93 Z1534 93) 94),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z7460 u64 64) u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3641⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u95 95),Z5261,(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,⟨Z1834,(R (R Z6792 u64 64) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z7654,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4363,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,Z5468,Z1107,Z1107⟩,⟨(R u8 Z2048 8),Z7012,(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R Z297 u72 72),(R Z4624 u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1360,Z5638,Z1360,Z1360⟩,⟨(R u45 Z2301 45),Z7354,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3462⟩,⟨⟨Z505,Z5132,Z505,Z505⟩,⟨(R (R Z1632 u30 30) u64 64),(R (R (R Z5819 u56 56) u103 103) u120 120),(R (R Z1632 u30 30) u64 64),(R (R Z1632 u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R Z7486 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3708⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5299 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u108 Z1858 108),Z6829,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7691,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4451,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1155,Z5516,Z1155,Z1155⟩,⟨Z2133,(R Z7079 u80 80),Z2133,Z2133⟩,(R u127 Z3245 127)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4660 u56 56) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1408 u89 89) u95 95),(R (R Z5689 u56 56) u120 120),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,⟨(R u45 Z2335 45),(R Z7415 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3531⟩,⟨⟨Z551,(R Z5165 u103 103),Z551,Z551⟩,⟨Z1736,(R Z6303 u80 80),Z1736,Z1736⟩,⟨Z2522,Z7540,Z2522,Z2522⟩,Z3758⟩,⟨⟨Z936,(R (R (R Z5348 u20 20) u56 56) u120 120),Z936,Z936⟩,⟨Z1936,Z6851,Z1936,Z1936⟩,⟨(R Z2784 u120 120),Z7735,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4520,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1204 8),(R (R Z5568 u56 56) u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2182,(R Z7144 u64 64),Z2182,Z2182⟩,Z3325⟩,⟨⟨(R u8 Z366 8),(R (R Z4715 u56 56) u120 120),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u76 Z1453 76),Z5723,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2382,(R Z7440 u80 80),Z2382,Z2382⟩,Z3594⟩,⟨⟨Z682,Z5224,Z682,Z682⟩,⟨Z1789,Z6734,Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R Z7604 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3810⟩,⟨⟨Z1017,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1017,Z1017⟩,⟨Z1964,(R Z6877 u64 64),Z1964,Z1964⟩,⟨Z2946,Z7771,Z2946,Z2946⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4324,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1037,Z5441,Z1037,Z1037⟩,⟨Z2002,Z6963,Z2002,Z2002⟩,⟨(R u60 Z3009 60),(R Z7811 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u8 Z249 8),Z4583,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1327,(R (R Z5613 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u108 Z2270 108),Z7285,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3418⟩,⟨⟨Z478,Z5110,Z478,Z478⟩,⟨(R u29 Z1554 29),(R (R Z5775 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 Z2466 108),(R Z7466 u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3647⟩,⟨⟨Z781,Z5266,Z781,Z781⟩,⟨(R u108 Z1846 108),Z6798,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2614 113),Z7662,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4402,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1116 u30 30),(R Z5481 u103 103),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R (R Z2078 u72 72) u103 103),Z7028,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3158⟩,⟨⟨(R u8 Z304 8),(R Z4631 u103 103),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1370,(R (R Z5648 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u109 Z2313 109),Z7390,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3488⟩,⟨⟨Z530,Z5138,Z530,Z530⟩,⟨(R (R Z1657 u80 80) u95 95),(R (R (R Z5828 u56 56) u103 103) u120 120),(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R u113 Z2509 113),Z7501,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3718⟩,⟨⟨(R Z906 u20 20),(R Z5315 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u108 Z1862 108),Z6834,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2719 113),Z7700,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4462,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1169,Z5527,Z1169,Z1169⟩,⟨(R Z2157 u44 44),Z7085,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩,⟨⟨(R u8 Z354 8),Z4668,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1413,(R (R Z5698 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u45 Z2339 45),(R Z7424 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3540⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5174 u56 56) u120 120),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1755,(R Z6341 u80 80),Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z7544,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3762⟩,⟨⟨(R Z959 u20 20),(R Z5358 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1946,Z6857,Z1946,Z1946⟩,⟨Z2803,(R Z7740 u64 64),Z2803,Z2803⟩,Z4198⟩⟩,⟨⟨⟨Z141,Z4530,Z141,Z141⟩,⟨Z1232,(R (R Z5577 u56 56) u120 120),Z1232,Z1232⟩,⟨Z2207,Z7165,Z2207,Z2207⟩,Z3333⟩,⟨⟨(R u8 Z370 8),Z5068,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨(R u29 Z1474 29),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2393 45),(R Z7444 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3614⟩,⟨⟨(R Z696 u30 30),Z5233,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1814 u103 103),Z6771,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,(R Z7611 u64 64),Z2575,Z2575⟩,Z3823⟩,⟨⟨Z1021,(R Z5410 u20 20),Z1021,Z1021⟩,⟨Z1971,(R Z6902 u80 80),Z1971,Z1971⟩,⟨(R u60 Z2958 60),(R Z7775 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R (R Z4239 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4262 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1026,(R Z5423 u103 103),Z1026,Z1026⟩,⟨Z1976,(R Z6935 u80 80),Z1976,Z1976⟩,⟨Z2978,Z7789,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4539 u56 56) u120 120),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5593,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2213 u44 44),(R Z7194 u80 80),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3352⟩,⟨⟨(R u8 Z377 8),(R Z5083 u20 20),(R u8 Z377 8),(R u8 Z377 8)⟩,⟨(R u94 (R u93 Z1527 93) 94),Z5736,(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,⟨(R u109 Z2412 109),(R Z7451 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3619⟩,⟨⟨Z746,(R (R Z5243 u56 56) u120 120),Z746,Z746⟩,⟨Z1821,(R Z6783 u80 80),Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R Z7642 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4338 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u8 Z2034 8),Z6984,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u127 Z3043 127),Z7844,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z267,Z4602,Z267,Z267⟩,⟨Z1347,(R (R Z5621 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z7301 u80 80),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3451⟩,⟨⟨Z495,Z5118,Z495,Z495⟩,⟨(R u29 Z1567 29),Z5796,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2475,(R Z7477 u80 80),Z2475,Z2475⟩,Z3675⟩,⟨⟨(R u8 Z792 8),(R Z5286 u103 103),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1851,Z6818,Z1851,Z1851⟩,⟨(R (R Z2651 u20 20) u56 56),Z7679,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4434,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1135 94),Z5492,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2083,(R Z7068 u80 80),Z2083,Z2083⟩,Z3195⟩,⟨⟨Z315,Z4650,Z315,Z315⟩,⟨Z1382,(R (R Z5659 u56 56) u120 120),Z1382,Z1382⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z7403 u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3496⟩,⟨⟨(R u76 Z539 76),(R (R Z5144 u56 56) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5848 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z7509,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3733⟩,⟨⟨Z923,(R Z5335 u20 20),Z923,Z923⟩,⟨(R u45 Z1873 45),Z6842,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2754,Z7708,Z2754,Z2754⟩,Z4166⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4487,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1193,Z5540,Z1193,Z1193⟩,⟨(R u108 Z2166 108),Z7115,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u8 Z359 8),(R (R Z4693 u56 56) u120 120),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1434 u12 12) u20 20),Z5711,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2360 109),(R Z7432 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3575⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z5188 u56 56) u120 120),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1762,Z6719,Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z7570,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3773⟩,⟨⟨Z970,(R Z5375 u20 20),Z970,Z970⟩,⟨Z1951,(R Z6862 u64 64),Z1951,Z1951⟩,⟨(R (R Z2836 u103 103) u120 120),Z7746,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4298 u20 20) u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1030,Z5429,Z1030,Z1030⟩,⟨Z1989,(R Z6940 u80 80),Z1989,Z1989⟩,⟨(R Z2995 u124 124),Z7803,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z194,Z4547,Z194,Z194⟩,⟨Z1307,Z5601,Z1307,Z1307⟩,⟨(R u108 Z2220 108),(R Z7200 u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3363⟩,⟨⟨(R u65 Z434 65),Z5089,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 (R u93 Z1531 93) 94),Z5745,(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,⟨Z2435,(R Z7456 u80 80),Z2435,Z2435⟩,Z3635⟩,⟨⟨(R (R (R Z771 u77 77) u80 80) u95 95),Z5253,(R (R (R Z771 u77 77) u80 80) u95 95),(R (R (R Z771 u77 77) u80 80) u95 95)⟩,⟨Z1828,(R Z6788 u80 80),Z1828,Z1828⟩,⟨(R u49 Z2591 49),Z7649,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4354 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z5459,Z1095,Z1095⟩,⟨Z2041,(R Z7008 u64 64),Z2041,Z2041⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z294 u72 72),(R (R Z4608 u56 56) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u94 Z1352 94),Z5633,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u45 Z2297 45),Z7335,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3456⟩,⟨⟨(R u76 Z499 76),(R (R Z5123 u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1628 u30 30) u64 64),(R (R Z5803 u56 56) u120 120),(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨(R u49 Z2491 49),(R (R Z7482 u64 64) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3682⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5294 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u108 Z1855 108),Z6823,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2677 u120 120),(R Z7686 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4446,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1144 u85 85),Z5501,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u45 Z2096 45),(R Z7074 u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R Z3205 u125 125)⟩,⟨⟨Z343,Z4656,Z343,Z343⟩,⟨Z1396,(R (R Z5676 u56 56) u120 120),Z1396,Z1396⟩,⟨(R u45 Z2332 45),(R (R Z7410 u64 64) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3505⟩,⟨⟨(R u76 Z544 76),(R (R Z5153 u56 56) u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1712,(R Z5971 u80 80),Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z7523,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3739⟩,⟨⟨Z932,(R Z5342 u20 20),Z932,Z932⟩,⟨(R u109 Z1906 109),(R Z6847 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2781 u120 120),Z7725,(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4507,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1200 u85 85) u95 95),(R Z5561 u103 103),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨(R u108 Z2176 108),Z7134,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3319⟩,⟨⟨(R u8 Z363 8),Z4702,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u76 Z1445 76),Z5718,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2364 109),(R Z7436 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3585⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5209,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1782,Z6728,Z1782,Z1782⟩,⟨(R u113 Z2552 113),Z7589,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3797⟩,⟨⟨Z986,(R (R Z5390 u20 20) u103 103),Z986,Z986⟩,⟨Z1961,(R Z6873 u64 64),Z1961,Z1961⟩,⟨(R u113 Z2921 113),Z7761,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4318,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1034,Z5437,Z1034,Z1034⟩,⟨Z1999,(R (R Z6945 u64 64) u80 80),Z1999,Z1999⟩,⟨Z2999,Z7808,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z227 65),Z4567,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1321,Z5606,Z1321,Z1321⟩,⟨Z2231,(R Z7237 u64 64),Z2231,Z2231⟩,Z3399⟩,⟨⟨Z459,(R (R Z5098 u56 56) u120 120),Z459,Z459⟩,⟨(R u94 (R u93 Z1535 93) 94),(R Z5766 u103 103),(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,⟨(R Z2459 u64 64),(R Z7462 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3642⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z5262,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨Z1837,Z6794,Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z7657,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4364,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R (R Z5469 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z2051 u56 56),Z7013,(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z298,(R Z4627 u103 103),Z298,Z298⟩,⟨Z1365,(R (R Z5639 u56 56) u120 120),Z1365,Z1365⟩,⟨(R u45 Z2302 45),Z7362,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3463⟩,⟨⟨Z510,Z5133,Z510,Z510⟩,⟨(R u94 Z1643 94),(R Z5821 u103 103),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u113 Z2506 113),(R (R Z7487 u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3710⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5303 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u108 Z1859 108),Z6830,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u49 Z2682 49),(R Z7696 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4452,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1158,(R (R Z5517 u56 56) u120 120),Z1158,Z1158⟩,⟨Z2136,(R Z7080 u80 80),Z2136,Z2136⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4665,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R Z1409 u89 89) u95 95),Z5691,(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,⟨(R u45 Z2336 45),(R Z7421 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3533⟩,⟨⟨Z557,(R Z5167 u103 103),Z557,Z557⟩,⟨Z1737,(R Z6307 u80 80),Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z7541,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3759⟩,⟨⟨Z956,(R Z5350 u20 20),Z956,Z956⟩,⟨Z1937,Z6853,Z1937,Z1937⟩,⟨Z2785,Z7736,Z2785,Z2785⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4522 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1209 8),Z5570,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2187,Z7147,Z2187,Z2187⟩,Z3326⟩,⟨⟨(R u8 Z367 8),(R (R Z4716 u56 56) u120 120),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u76 Z1456 76),(R Z5725 u103 103),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2383 45),(R Z7441 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3595⟩,⟨⟨(R Z692 u30 30),Z5229,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1791,Z6738,Z1791,Z1791⟩,⟨(R u113 Z2556 113),Z7607,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3813⟩,⟨⟨Z1018,(R Z5401 u20 20),Z1018,Z1018⟩,⟨Z1966,(R Z6886 u80 80),Z1966,Z1966⟩,⟨(R u60 Z2950 60),Z7772,(R u60 Z2950 60),(R u60 Z2950 60)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4326,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1038,Z5443,Z1038,Z1038⟩,⟨Z2003,Z6971,Z2003,Z2003⟩,⟨(R Z3025 u63 63),Z7813,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u8 Z251 8),(R Z4592 u103 103),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1329 u30 30),Z5615,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z7294 u80 80),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3422⟩,⟨⟨(R Z480 u12 12),(R (R Z5111 u56 56) u120 120),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1555 29),(R (R Z5779 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 Z2467 108),(R (R Z7467 u64 64) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3649⟩,⟨⟨(R u8 Z785 8),(R Z5269 u103 103),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1847,Z6801,Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z7663,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4406 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1119 u30 30),(R Z5483 u103 103),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z7029,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u8 Z307 8),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1374,Z5653,Z1374,Z1374⟩,⟨(R u109 Z2314 109),(R Z7399 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3489⟩,⟨⟨Z531,(R Z5140 u103 103),Z531,Z531⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z7502,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3719⟩,⟨⟨(R Z907 u20 20),(R Z5316 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1863,Z6836,Z1863,Z1863⟩,⟨(R (R Z2731 u85 85) u125 125),Z7702,(R (R Z2731 u85 85) u125 125),(R (R Z2731 u85 85) u125 125)⟩,(R Z4158 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4463,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1172,(R Z5534 u103 103),Z1172,Z1172⟩,⟨(R Z2158 u44 44),Z7086,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨(R u8 Z355 8),Z4674,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1414,Z5700,Z1414,Z1414⟩,⟨(R u109 Z2356 109),(R Z7425 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3564⟩,⟨⟨(R u76 Z599 76),Z5176,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1756,(R Z6343 u80 80),Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R Z7545 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3763⟩,⟨⟨(R Z960 u20 20),(R (R Z5365 u20 20) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1947,Z6858,Z1947,Z1947⟩,⟨(R (R Z2809 u56 56) u63 63),Z7742,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩,Z4202⟩⟩,⟨⟨⟨(R u8 Z154 8),Z4534,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1238,(R (R Z5582 u56 56) u120 120),Z1238,Z1238⟩,⟨Z2209,(R Z7171 u64 64),Z2209,Z2209⟩,Z3335⟩,⟨⟨(R u8 Z371 8),(R (R Z5069 u56 56) u120 120),(R u8 Z371 8),(R u8 Z371 8)⟩,⟨(R u29 Z1475 29),(R Z5730 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2395 45),(R Z7445 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3615⟩,⟨⟨(R u94 Z714 94),Z5238,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1815,Z6774,Z1815,Z1815⟩,⟨(R u49 Z2576 49),Z7625,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3825⟩,⟨⟨Z1022,(R (R (R Z5413 u20 20) u56 56) u120 120),Z1022,Z1022⟩,⟨Z1972,Z6907,Z1972,Z1972⟩,⟨(R u60 Z2959 60),Z7782,(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R (R Z4240 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4270 u20 20),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1027,Z5424,Z1027,Z1027⟩,⟨Z1983,(R Z6936 u80 80),Z1983,Z1983⟩,⟨Z2989,(R Z7790 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z183,(R (R Z4540 u56 56) u120 120),Z183,Z183⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5594 u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2214 u44 44),(R Z7196 u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3357⟩,⟨⟨(R u8 Z379 8),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u8 Z379 8),(R u8 Z379 8)⟩,⟨(R u94 (R u93 Z1528 93) 94),Z5738,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7452 u64 64) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3620⟩,⟨⟨Z747,Z5245,Z747,Z747⟩,⟨Z1822,(R Z6784 u80 80),Z1822,Z1822⟩,⟨(R u49 Z2588 49),Z7643,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3857⟩⟩,⟨⟨⟨Z35,Z4343,Z35,Z35⟩,⟨(R u29 Z1050 29),Z5454,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2035,(R Z7000 u64 64),Z2035,Z2035⟩,⟨(R u127 Z3044 127),Z7846,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z282,Z4603,Z282,Z282⟩,⟨Z1348,(R Z5625 u103 103),Z1348,Z1348⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z7305 u80 80),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3452⟩,⟨⟨(R u76 Z496 76),(R Z5119 u103 103),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1606,(R (R Z5798 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u108 Z2478 108),(R (R Z7478 u64 64) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3677⟩,⟨⟨Z793,(R Z5287 u103 103),Z793,Z793⟩,⟨(R u108 Z1852 108),Z6819,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2670,Z7680,Z2670,Z2670⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4439 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1137,Z5494,Z1137,Z1137⟩,⟨(R u45 Z2084 45),(R Z7070 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u94 Z3197 94)⟩,⟨⟨Z318,Z4651,Z318,Z318⟩,⟨Z1383,Z5661,Z1383,Z1383⟩,⟨Z2329,(R Z7406 u80 80),Z2329,Z2329⟩,Z3498⟩,⟨⟨(R u76 Z541 76),Z5146,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5853 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z7510,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3735⟩,⟨⟨Z924,(R (R (R Z5336 u20 20) u56 56) u120 120),Z924,Z924⟩,⟨(R u45 Z1885 45),Z6843,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R Z2755 u56 56),Z7709,(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z4167⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4494,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1195 u85 85) u95 95),(R (R Z5547 u56 56) u120 120),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨(R u108 Z2173 108),(R Z7117 u64 64),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u8 Z360 8),(R (R Z4694 u56 56) u120 120),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1441,(R (R Z5713 u56 56) u120 120),Z1441,Z1441⟩,⟨(R u109 Z2361 109),(R (R Z7433 u64 64) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3578⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z5200 u20 20) u103 103),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1763,Z6720,Z1763,Z1763⟩,⟨(R u113 Z2549 113),Z7575,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3774⟩,⟨⟨Z983,(R (R (R Z5378 u20 20) u56 56) u120 120),Z983,Z983⟩,⟨Z1953,Z6869,Z1953,Z1953⟩,⟨Z2893,(R Z7747 u64 64),Z2893,Z2893⟩,(R Z4222 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1031,Z5432,Z1031,Z1031⟩,⟨Z1994,(R Z6941 u80 80),Z1994,Z1994⟩,⟨(R Z2996 u124 124),Z7805,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4556,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,Z5602,Z1309,Z1309⟩,⟨(R u108 Z2223 108),(R (R Z7201 u64 64) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3366⟩,⟨⟨(R u65 Z441 65),Z5091,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 (R u93 Z1532 93) 94),(R (R Z5748 u56 56) u120 120),(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7458 u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3637⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5254 u56 56) u120 120),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1830,(R Z6790 u80 80),Z1830,Z1830⟩,⟨(R u113 Z2602 113),(R Z7651 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4355 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1096,(R (R Z5460 u56 56) u120 120),Z1096,Z1096⟩,⟨(R u8 Z2043 8),Z7010,(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z295 u72 72),Z4615,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1353,(R (R Z5634 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u45 Z2299 45),Z7340,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3458⟩,⟨⟨(R u76 Z500 76),Z5125,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R Z1629 u30 30) u64 64),(R (R Z5807 u56 56) u120 120),(R (R Z1629 u30 30) u64 64),(R (R Z1629 u30 30) u64 64)⟩,⟨(R u49 Z2494 49),(R Z7484 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5296,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1856,Z6826,Z1856,Z1856⟩,⟨(R Z2678 u124 124),Z7688,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4447,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,(R (R Z5504 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u109 Z2116 109),(R Z7076 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u127 Z3242 127)⟩,⟨⟨(R Z347 u72 72),(R (R Z4658 u56 56) u120 120),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1406,(R Z5680 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2333 45),(R Z7412 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3506⟩,⟨⟨(R u76 Z545 76),(R (R Z5161 u56 56) u120 120),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1723,Z6055,Z1723,Z1723⟩,⟨(R u113 Z2519 113),Z7531,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3741⟩,⟨⟨Z933,(R Z5345 u20 20),Z933,Z933⟩,⟨(R Z1920 u103 103),Z6848,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2782 u120 120),(R Z7731 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4514,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1201,Z1201⟩,⟨(R u108 Z2177 108),Z7137,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3320⟩,⟨⟨(R u8 Z364 8),Z4703,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u76 Z1447 76),Z5719,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2365 109),(R Z7438 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3589⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5217,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1783,(R Z6730 u64 64),Z1783,Z1783⟩,⟨(R u113 Z2553 113),(R Z7596 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3799⟩,⟨⟨Z988,(R (R Z5391 u20 20) u103 103),Z988,Z988⟩,⟨Z1962,Z6875,Z1962,Z1962⟩,⟨(R u113 Z2927 113),(R Z7762 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1035,Z5438,Z1035,Z1035⟩,⟨Z2000,Z6951,Z2000,Z2000⟩,⟨(R u60 Z3007 60),Z7809,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4575 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1322,(R Z5609 u103 103),Z1322,Z1322⟩,⟨Z2235,(R Z7264 u64 64),Z2235,Z2235⟩,Z3413⟩,⟨⟨Z465,Z5100,Z465,Z465⟩,⟨(R u94 (R u93 Z1536 93) 94),(R (R Z5770 u56 56) u120 120),(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z7463 u80 80),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,Z3644⟩,⟨⟨(R u8 Z779 8),Z5263,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R Z1840 u44 44),Z6796,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2612 113),(R Z7659 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4378,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1111,Z5475,Z1111,Z1111⟩,⟨Z2067,(R Z7015 u64 64),Z2067,Z2067⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z299 u72 72),(R Z4628 u103 103),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1368,(R (R Z5643 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u45 Z2306 45),(R Z7369 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3464⟩,⟨⟨Z512,(R (R Z5134 u56 56) u120 120),Z512,Z512⟩,⟨(R u94 Z1647 94),(R Z5823 u103 103),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u113 Z2507 113),(R (R Z7488 u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3715⟩,⟨⟨Z883,(R (R Z5308 u56 56) u120 120),Z883,Z883⟩,⟨Z1860,Z6831,Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z7697,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4151⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4454 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1165,(R Z5524 u103 103),Z1165,Z1165⟩,⟨Z2153,(R (R Z7081 u64 64) u80 80),Z2153,Z2153⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4666,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1410 u89 89),Z5693,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u45 Z2337 45),(R (R Z7422 u64 64) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3536⟩,⟨⟨Z564,(R (R (R Z5168 u56 56) u103 103) u120 120),Z564,Z564⟩,⟨Z1749,(R Z6315 u80 80),Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z7542,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3760⟩,⟨⟨(R Z957 u20 20),(R Z5353 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1940,Z6854,Z1940,Z1940⟩,⟨(R Z2786 u120 120),Z7738,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4526,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1215 8),Z5572,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2189,Z7148,Z2189,Z2189⟩,Z3327⟩,⟨⟨(R u8 Z368 8),Z5062,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R Z1461 u124 124),(R Z5726 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2384 45),(R Z7442 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3596⟩,⟨⟨(R Z694 u30 30),Z5230,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1812 u103 103),(R Z6747 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2557 113),Z7609,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3816⟩,⟨⟨Z1019,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1019,Z1019⟩,⟨Z1968,Z6889,Z1968,Z1968⟩,⟨Z2953,Z7773,Z2953,Z2953⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4327,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1039,Z5447,Z1039,Z1039⟩,⟨Z2030,Z6974,Z2030,Z2030⟩,⟨(R u127 Z3037 127),(R Z7816 u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u8 Z261 8),Z4594,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1330 u30 30),Z5618,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z7295 u80 80),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3424⟩,⟨⟨(R Z483 u12 12),Z5113,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1556 29),(R (R Z5784 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2469,(R Z7474 u80 80),Z2469,Z2469⟩,Z3651⟩,⟨⟨(R u8 Z786 8),(R (R Z5273 u56 56) u120 120),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1848,Z6810,Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z7664,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4422,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u94 Z1132 94),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7030 u64 64),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u8 Z308 8),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1377,Z5654,Z1377,Z1377⟩,⟨(R u109 Z2315 109),(R Z7400 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3491⟩,⟨⟨(R Z533 u12 12),Z5141,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5838,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z7503,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3721⟩,⟨⟨Z920,(R Z5322 u20 20),Z920,Z920⟩,⟨(R u108 Z1864 108),(R Z6838 u64 64),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2734,(R Z7704 u64 64),Z2734,Z2734⟩,(R Z4159 u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4470,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1180,Z5536,Z1180,Z1180⟩,⟨(R Z2159 u44 44),Z7087,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨(R u8 Z356 8),(R (R Z4679 u56 56) u120 120),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u60 Z1417 60),(R (R Z5703 u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2357 109),(R Z7426 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3566⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z5178,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1759,Z6681,Z1759,Z1759⟩,⟨(R u49 Z2529 49),Z7559,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3764⟩,⟨⟨Z962,(R Z5368 u20 20),Z962,Z962⟩,⟨Z1948,Z6859,Z1948,Z1948⟩,⟨(R Z2810 u56 56),Z7743,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z4210⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4535,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1248 u72 72),Z5588,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2210 u44 44),(R Z7188 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3337⟩,⟨⟨(R u8 Z372 8),Z5071,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u29 Z1476 29),Z5732,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2397 45),(R Z7447 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3616⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z5239 u103 103),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R Z1817 u103 103),(R Z6779 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),Z7633,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3830⟩,⟨⟨Z1023,Z5419,Z1023,Z1023⟩,⟨Z1973,(R Z6932 u80 80),Z1973,Z1973⟩,⟨(R u60 Z2961 60),Z7784,(R u60 Z2961 60),(R u60 Z2961 60)⟩,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4274 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1028,Z5426,Z1028,Z1028⟩,⟨Z1984,(R Z6937 u80 80),Z1984,Z1984⟩,⟨(R Z2993 u124 124),(R Z7795 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z187 76),Z4545,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1255 29),Z5596,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2217 108),(R Z7197 u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3359⟩,⟨⟨Z406,(R Z5086 u20 20),Z406,Z406⟩,⟨(R u94 (R u93 Z1529 93) 94),(R (R Z5739 u56 56) u120 120),(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,⟨(R u109 Z2421 109),(R Z7453 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3632⟩,⟨⟨Z748,Z5247,Z748,Z748⟩,⟨Z1824,(R Z6785 u80 80),Z1824,Z1824⟩,⟨(R u49 Z2589 49),Z7644,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4346,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1051 29),Z5457,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u8 Z2037 8),Z7001,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R Z3049 u124 124),(R Z7847 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z291,Z4604,Z291,Z291⟩,⟨Z1349,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1349,Z1349⟩,⟨(R u108 (R u76 Z2286 76) 108),Z7312,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3454⟩,⟨⟨(R u76 Z497 76),Z5120,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1623,Z5800,Z1623,Z1623⟩,⟨(R Z2485 u80 80),(R Z7480 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3679⟩,⟨⟨(R u8 Z797 8),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u108 Z1853 108),Z6820,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7681 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,(R Z4126 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4442,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 Z1138 94),(R (R Z5495 u56 56) u120 120),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u45 Z2089 45),(R Z7071 u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u94 Z3199 94)⟩,⟨⟨Z320,Z4654,Z320,Z320⟩,⟨Z1394,(R (R Z5668 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u45 Z2330 45),(R Z7408 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3500⟩,⟨⟨(R u76 Z542 76),(R Z5149 u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5858 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7511 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3737⟩,⟨⟨Z929,(R Z5340 u20 20),Z929,Z929⟩,⟨(R u45 Z1886 45),Z6845,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2757 u56 56),Z7710,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4498 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1196 u85 85) u95 95),(R (R Z5555 u56 56) u120 120),(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨(R u108 Z2174 108),Z7119,(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3317⟩,⟨⟨(R u8 Z361 8),(R (R Z4695 u56 56) u120 120),(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u76 Z1442 76),Z5715,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2362 109),(R Z7434 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3579⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R (R Z5204 u20 20) u56 56) u120 120),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1765,Z6723,Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R Z7577 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3793⟩,⟨⟨Z984,(R Z5380 u20 20),Z984,Z984⟩,⟨Z1954,Z6871,Z1954,Z1954⟩,⟨(R u49 Z2895 49),Z7754,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4223 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4306 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,(R Z5435 u103 103),Z1032,Z1032⟩,⟨Z1996,(R Z6943 u80 80),Z1996,Z1996⟩,⟨Z2997,Z7806,Z2997,Z2997⟩⟩,⟨⟨Z218,(R Z4559 u103 103),Z218,Z218⟩,⟨Z1310,Z5603,Z1310,Z1310⟩,⟨(R u108 Z2224 108),Z7207,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3393⟩,⟨⟨(R u65 Z447 65),Z5095,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 (R u93 Z1533 93) 94),(R Z5761 u103 103),(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,⟨(R Z2457 u44 44),(R Z7459 u80 80),(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3639⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u95 95),(R Z5260 u103 103),(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,⟨Z1831,(R Z6791 u80 80),Z1831,Z1831⟩,⟨(R u113 Z2603 113),Z7652,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4356 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1102,Z5462,Z1102,Z1102⟩,⟨(R u8 Z2045 8),Z7011,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z296 u72 72),Z4616,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1357 u89 89),Z5636,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u45 Z2300 45),Z7345,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3460⟩,⟨⟨(R u76 Z501 76),Z5127,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5812 u56 56) u120 120),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u49 Z2497 49),(R (R Z7485 u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3691⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5298,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1857,(R Z6828 u64 64),Z1857,Z1857⟩,⟨(R (R Z2679 u120 120) u124 124),Z7689,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z4142⟩⟩,⟨⟨⟨Z88,Z4450,Z88,Z88⟩,⟨Z1154,Z5515,Z1154,Z1154⟩,⟨(R u109 Z2122 109),(R Z7077 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u127 Z3243 127)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4659 u56 56) u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1407 u89 89) u95 95),(R (R (R Z5683 u56 56) u103 103) u120 120),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨(R u45 Z2334 45),(R Z7414 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3528⟩,⟨⟨(R u76 Z548 76),Z5163,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1735,(R Z6301 u80 80),Z1735,Z1735⟩,⟨(R u113 Z2521 113),(R Z7538 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3756⟩,⟨⟨Z934,(R Z5347 u20 20),Z934,Z934⟩,⟨Z1924,Z6850,Z1924,Z1924⟩,⟨(R Z2783 u120 120),Z7733,(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4519,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1203,(R Z5564 u103 103),Z1203,Z1203⟩,⟨(R u108 Z2178 108),Z7142,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3323⟩,⟨⟨(R u8 Z365 8),(R (R Z4714 u56 56) u120 120),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u76 Z1451 76),(R (R Z5721 u56 56) u120 120),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2381,(R Z7439 u80 80),Z2381,Z2381⟩,Z3591⟩,⟨⟨Z671,(R (R Z5218 u56 56) u120 120),Z671,Z671⟩,⟨Z1788,(R Z6733 u80 80),Z1788,Z1788⟩,⟨(R u113 Z2554 113),Z7597,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3800⟩,⟨⟨Z1016,(R (R Z5395 u20 20) u103 103),Z1016,Z1016⟩,⟨Z1963,Z6876,Z1963,Z1963⟩,⟨(R u113 Z2933 113),Z7770,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4322,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1036,(R (R Z5439 u56 56) u120 120),Z1036,Z1036⟩,⟨Z2001,Z6956,Z2001,Z2001⟩,⟨(R u60 Z3008 60),Z7810,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z247,(R (R Z4576 u56 56) u120 120),Z247,Z247⟩,⟨Z1323,Z5610,Z1323,Z1323⟩,⟨(R u108 Z2269 108),Z7267,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3417⟩,⟨⟨Z476,Z5104,Z476,Z476⟩,⟨(R u94 Z1552 94),Z5772,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z7465 u80 80),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3645⟩,⟨⟨Z780,(R (R Z5264 u56 56) u120 120),Z780,Z780⟩,⟨Z1845,Z6797,Z1845,Z1845⟩,⟨(R u113 Z2613 113),Z7661,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4390 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z5477 u56 56) u120 120),Z1114,Z1114⟩,⟨(R (R Z2077 u103 103) u120 120),Z7022,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z300,(R Z4630 u103 103),Z300,Z300⟩,⟨Z1369,Z5645,Z1369,Z1369⟩,⟨(R u45 Z2312 45),Z7375,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3467⟩,⟨⟨Z528,Z5136,Z528,Z528⟩,⟨Z1650,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1650,Z1650⟩,⟨(R u113 Z2508 113),Z7493,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3716⟩,⟨⟨(R Z905 u20 20),(R Z5313 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u108 Z1861 108),Z6833,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2713 113),Z7699,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4155⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4456 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z5526,Z1167,Z1167⟩,⟨Z2156,Z7083,Z2156,Z2156⟩,(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩,⟨⟨(R Z352 u103 103),Z4667,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1412 u89 89) u95 95),(R (R Z5694 u56 56) u120 120),(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨(R u45 Z2338 45),(R Z7423 u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3538⟩,⟨⟨(R u76 Z593 76),(R Z5170 u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1750,(R Z6337 u80 80),Z1750,Z1750⟩,⟨(R u49 Z2525 49),Z7543,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3761⟩,⟨⟨(R Z958 u20 20),(R (R Z5355 u20 20) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1943,(R Z6855 u64 64),Z1943,Z1943⟩,⟨Z2787,Z7739,Z2787,Z2787⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4527,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1228,(R (R Z5573 u56 56) u120 120),Z1228,Z1228⟩,⟨Z2204,Z7149,Z2204,Z2204⟩,Z3328⟩,⟨⟨(R u8 Z369 8),(R Z5065 u103 103),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u29 Z1473 29),(R Z5727 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),(R (R Z7443 u64 64) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3613⟩,⟨⟨(R Z695 u30 30),(R (R Z5231 u56 56) u120 120),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1813 u103 103),(R Z6749 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2558 113),Z7610,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3818⟩,⟨⟨Z1020,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1020,Z1020⟩,⟨Z1969,Z6893,Z1969,Z1969⟩,⟨Z2956,Z7774,Z2956,Z2956⟩,(R (R Z4238 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1040,Z5448,Z1040,Z1040⟩,⟨Z2031,Z6979,Z2031,Z2031⟩,⟨(R u127 Z3038 127),Z7835,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u8 Z262 8),Z4596,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u94 Z1344 94),Z5619,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z7298 u80 80),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3427⟩,⟨⟨(R u76 Z488 76),Z5115,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1564 29),(R Z5789 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2472 108),(R Z7475 u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3656⟩,⟨⟨Z787,Z5275,Z787,Z787⟩,⟨(R u108 Z1849 108),Z6813,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2617 113),Z7665,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4426,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1133,(R Z5486 u103 103),Z1133,Z1133⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7053 u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u8 Z309 8),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1380,(R Z5655 u103 103),Z1380,Z1380⟩,⟨(R u109 Z2319 109),(R Z7401 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3493⟩,⟨⟨(R Z534 u12 12),Z5142,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5839 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z7504,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3722⟩,⟨⟨Z921,(R (R (R Z5323 u20 20) u56 56) u120 120),Z921,Z921⟩,⟨Z1867,Z6839,Z1867,Z1867⟩,⟨Z2744,Z7706,Z2744,Z2744⟩,Z4163⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4482 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1181,Z5537,Z1181,Z1181⟩,⟨(R u108 Z2164 108),(R Z7106 u64 64),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u8 Z357 8),Z4686,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u60 Z1420 60),Z5708,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2358 109),(R Z7429 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3570⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z5179 u56 56) u120 120),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1760,Z6683,Z1760,Z1760⟩,⟨(R u49 Z2530 49),(R Z7565 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3765⟩,⟨⟨Z967,(R (R (R Z5369 u20 20) u56 56) u120 120),Z967,Z967⟩,⟨Z1949,Z6860,Z1949,Z1949⟩,⟨(R u127 Z2828 127),Z7744,(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z4211⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4536,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5589,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2211 u44 44),(R Z7191 u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3339⟩,⟨⟨(R u8 Z373 8),(R Z5075 u20 20),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u29 Z1477 29),Z5733,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2409 109),(R Z7448 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3617⟩,⟨⟨Z724,Z5240,Z724,Z724⟩,⟨Z1818,(R Z6781 u80 80),Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z7634,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3841⟩,⟨⟨Z1024,Z5421,Z1024,Z1024⟩,⟨Z1974,(R Z6933 u80 80),Z1974,Z1974⟩,⟨(R u60 Z2962 60),Z7785,(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R Z4254 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25658 ok25658)
