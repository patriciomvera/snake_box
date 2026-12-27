import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s14330 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9076861061328427384936) (lf 57349) (lf 57349)) (lf 105015240155303) (lf 106994141370981130044981282) (lf 109963377770550)) (node (lf 7379454313395251101828) (lf 7010591510958326464662) (lf 1135037413930401964) (lf 1008905284254859310)) (node (lf 18143619768341) (lf 1581247) (lf 1024123) (lf 1130538756333289492)) (node (lf 31338833174537) (lf 5839167571) (lf 3359023) (lf 1130534363923857512))) (node (node (lf 2483200005) (lf 106114751766697) (lf 15906709733) (lf 963880281621315608)) (node (lf 1171471) (lf 11511056563710483300376) (lf 1144045712696983726) (lf 1008911881861595190)) (node (lf 10268876937) (lf 141300197695665) (lf 14093884496544365527102) (lf 1130504672546062372)) (node (lf 128104984289445) (lf 12618104422856248672278) (lf 3178821) (lf 738665108095631368))) (node (node (lf 4764803079) (lf 64325255864341) (lf 6912794663) (lf 14228717652)) (node (lf 1543675923) (lf 1548459) (lf 16980549813) (lf 1130504670667014152)) (node (lf 1466531) (lf 8412670170696942895236) (lf 17248821441) (lf 140754334040102)) (node (lf 15772000427) (lf 1646745) (lf 3309929) (lf 1153052355618258952))) (node (node (lf 1188972292462395396) (lf 31339772796967) (lf 15638012073) (lf 112163609182248)) (node (lf 954846693886673028) (lf 12953559221) (lf 2023669) (lf 138000521609230)) (node (lf 8412526040113556504708) (lf 15638012041) (lf 3244301) (lf 1130538758749208632)) (node (lf 130304007577765) (lf 15101305037) (lf 3408255) (lf 1062946280089419812)))) (node (node (node (node (lf 1204357) (lf 1153056760375722092) (lf 1204357) (lf 1204357)) (lf 131403384971407) (lf 1990887) (lf 900812294651707416)) (node (lf 1006739467) (lf 9076653869361651826838) (lf 8523735147) (lf 1144024268192858158)) (node (lf 31338296188951) (lf 17114325175) (lf 2056435) (lf 1130533258909286422)) (node (lf 57728185999397) (lf 64327135158293) (lf 3359031) (lf 1130534364192292972))) (node (node (lf 10000343173) (lf 864788446912544936) (lf 16443613413) (lf 13691584552)) (node (lf 96216999387271) (lf 12953526455) (lf 893033) (lf 1135030263614505014)) (node (lf 12819030159) (lf 1153027620231119024) (lf 140204310388959) (lf 1130534359360454692)) (node (lf 101716705222793) (lf 135804116066455) (lf 3342661) (lf 792723703497785352))) (node (node (lf 10134560903) (lf 134702322573477) (lf 15638257831) (lf 17047289982)) (node (lf 14161207443) (lf 2056383) (lf 69826975031351) (lf 1130533257969762312)) (node (lf 88255274378863047984037892) (lf 963880284776317062) (lf 3219847) (lf 138004279984232)) (node (lf 1417261) (lf 778267) (lf 3482023) (lf 9076861015148939018260))) (node (node (lf 84122371432583) (lf 65424633258023) (lf 15906726059) (lf 1008922876038512680)) (node (lf 954862087250813060) (lf 16980091061) (lf 2023657) (lf 1130534357884059662)) (node (lf 88859811084653856798556166) (lf 1062970472097464516) (lf 3244321) (lf 1130533261996294212)) (node (lf 130303739076749) (lf 16980353229) (lf 3539327) (lf 828759099599945766)))) (node (node (node (lf 7158066364012550996100) (lf 8781442908838841073806) (lf 7315726437) (lf 6715425574329711493144)) (node (lf 909820592747806859) (lf 31339772813337) (lf 8523735087) (lf 1144037462332391470)) (node (lf 31337759285257) (lf 35738356228129) (lf 14020088513050138345532) (lf 138001057775648)) (node (lf 101716168335525) (lf 117112149942421) (lf 3359035) (lf 1130538762238869612))) (node (node (lf 11074117765) (lf 12282405043) (lf 16443547813) (lf 13423198254)) (node (lf 97316511015049) (lf 12953526441) (lf 16577880243) (lf 1144024269400817728)) (node (lf 14899724430) (lf 1614019) (lf 17249067261) (lf 1130504672680280102)) (node (lf 8560118009301034123428) (lf 1761481) (lf 3424599) (lf 792724803009429512))) (node (node (lf 11208351879) (lf 103915996881045) (lf 16577781959) (lf 138552827412566)) (node (lf 83418980840614172431630340) (lf 1126004373065187498) (lf 17114783959) (lf 140754333794312)) (node (lf 99517145063557) (lf 13490512069) (lf 3547567) (lf 138005219508342)) (node (lf 11068316684945203691532) (lf 2056413) (lf 3187075) (lf 1044925280483049504))) (node (node (lf 110510650499205) (lf 101717107957927) (lf 8389500973) (lf 1135017068803883052)) (node (lf 10268893331) (lf 4362592311) (lf 17248985273) (lf 138000521658388)) (node (lf 8486322024707362447522) (lf 8707854107422429315212) (lf 3309861) (lf 140754334285892)) (node (lf 25841409253391) (lf 17114603743) (lf 1835203) (lf 9076861025044543668262)))) (node (node (node (lf 2483101701) (lf 106114751783085) (lf 7315693637) (lf 1008906382290108440)) (node (lf 112709673787531) (lf 35737953542185) (lf 1144045712696983726) (lf 1144024268595511348)) (node (lf 10268893333) (lf 1441187619047702560) (lf 9445872513899808129212) (lf 138004682096672)) (node (lf 97318121824393) (lf 121510330671253) (lf 3375425) (lf 140754334629998))) (node (node (lf 1105927) (lf 31339638579237) (lf 7047274567) (lf 13423263798)) (node (lf 96766755192972) (lf 499755) (lf 68727329169461) (lf 1130484879457419272)) (node (lf 319523) (lf 1459221259480481796) (lf 141304358772929) (lf 1130533259983028262)) (node (lf 1400875) (lf 1745097) (lf 3514795) (lf 1044931879700856840))) (node (node (lf 13356032135) (lf 9002857885867424759972) (lf 1908841) (lf 1008905283852206120)) (node (lf 117110136283283) (lf 8389140541) (lf 140204310421687) (lf 1130534357749841932)) (node (lf 6641602578041397330052) (lf 13490512009) (lf 3260681) (lf 1130531062167699512)) (node (lf 130304007577771) (lf 2056403) (lf 3416479) (lf 6789149506826970382372))) (node (node (lf 110512261177481) (lf 100617327796375) (lf 130307497500845) (lf 1135030262943416364)) (node (lf 12282159239) (lf 8523341879) (lf 17248886969) (lf 1130533258775068692)) (node (lf 1384489) (lf 909383) (lf 3309863) (lf 1130537660177088582)) (node (lf 11142328850567594852390) (lf 2089183) (lf 11275468840) (lf 9076861034940148318264))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9076870070726705397868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 97318524477583) (lf 1892581) (lf 13423018008)) (node (lf 7379454317793297612932) (lf 9076653869361651925158) (lf 9298226494919463764140) (lf 918834391219093550)) (node (lf 13745439023113) (lf 17114341567) (lf 1040507) (lf 140754333892628)) (node (lf 57728185999399) (lf 14295916691) (lf 3408175) (lf 1130537662458789992))) (node (node (lf 4630683653) (lf 97318390276241) (lf 16443580645) (lf 1008923974476415000)) (node (lf 9731956875) (lf 101717107974313) (lf 7449976937) (lf 963880283634581558)) (node (lf 12416393365) (lf 869299194305118384) (lf 115457101795695841518534718) (lf 1130511269615927332)) (node (lf 101716168319113) (lf 16577650887) (lf 3195205) (lf 828737101985218568))) (node (node (lf 2617434119) (lf 64324987297813) (lf 16040927463) (lf 14362935382)) (node (lf 10134659219) (lf 2056381) (lf 139104664461525) (lf 1130511267736879112)) (node (lf 1351717) (lf 8412670172895966150788) (lf 1157564759124213952) (lf 138001058758712)) (node (lf 11745452171) (lf 778333) (lf 3285391) (lf 9076861010750892507148))) (node (node (lf 9740061028098481635332) (lf 31339772698647) (lf 1049465172316979368) (lf 954873083440300072)) (node (lf 954862087250813074) (lf 12953559213) (lf 16577896633) (lf 1130511268139532302)) (node (lf 1368103) (lf 1044945627757707400) (lf 3195157) (lf 140754334187576)) (node (lf 130304812916909) (lf 16980386013) (lf 3441023) (lf 8560118002699601379364)))) (node (node (node (lf 1138823) (lf 131403384938639) (lf 1990891) (lf 1008898685708599320)) (node (lf 9597722763) (lf 1515577) (lf 1040495) (lf 1008922876441165870)) (node (lf 31337759301641) (lf 1564847) (lf 2056427) (lf 140754333909014)) (node (lf 57727112224777) (lf 64327672045589) (lf 3424567) (lf 1130537662727225452))) (node (node (lf 11074084997) (lf 864788446912544912) (lf 15906676933) (lf 15033761832)) (node (lf 11745239183) (lf 101717107875993) (lf 202317522370664) (lf 1144037462869262390)) (node (lf 12751913102) (lf 1153027620096901296) (lf 9445881521099733975230) (lf 1130537657895387172)) (node (lf 128105521225897) (lf 9076798001593970114710) (lf 3162439) (lf 6789140484234552836104))) (node (node (lf 11208302727) (lf 103916265447589) (lf 16577847527) (lf 1835212)) (node (lf 945853788350218387) (lf 1466539) (lf 17114783987) (lf 1130534357481406472)) (node (lf 88255274414891845003001860) (lf 1035937878814244998) (lf 3318163) (lf 138004548419692)) (node (lf 24741897609229) (lf 104576584825608356753915930) (lf 3309941) (lf 1153052356423565332))) (node (node (lf 92918464454791) (lf 65424633159703) (lf 16040943819) (lf 1135030262674980904)) (node (lf 1237015) (lf 16980091053) (lf 2023609) (lf 140754333843470)) (node (lf 88859811120682653817520134) (lf 990904631520952460) (lf 3178789) (lf 1130534361507938372)) (node (lf 8707709976289488486564) (lf 1826911) (lf 1638563) (lf 1044931881714122790)))) (node (node (node (lf 1089541) (lf 8781505959783715651726) (lf 7852597349) (lf 900818891721572376)) (node (lf 1155085) (lf 35737953558569) (lf 140203773485231) (lf 1008906384169156660)) (node (lf 31338296188937) (lf 35738222010401) (lf 9445872513900345131228) (lf 138001863180320)) (node (lf 92919941079177) (lf 16443416773) (lf 3391803) (lf 140754334613612))) (node (node (lf 11074183301) (lf 12148170899) (lf 15369543845) (lf 15033810990)) (node (lf 97316510998665) (lf 12953526425) (lf 9224480056519836713138) (lf 1144052857240010876)) (node (lf 122058542596238) (lf 1630403) (lf 141304359002305) (lf 1130511269750145062)) (node (lf 8560118005452542083208) (lf 14430052505) (lf 3490135) (lf 6789149491433807593480))) (node (node (lf 13355835527) (lf 134702859460773) (lf 16577781927) (lf 16913268860)) (node (lf 10182981059645284720644) (lf 1548349) (lf 17114783927) (lf 1130484879725854732)) (node (lf 125906229469349) (lf 128106595147973) (lf 3178761) (lf 17181925552)) (node (lf 11068532865973856059428) (lf 1827027) (lf 3219847) (lf 1044936275599491104))) (node (node (lf 92919001325701) (lf 101717107957911) (lf 139104127639757) (lf 963882481986748460)) (node (lf 10268893319) (lf 4362592303) (lf 2007273) (lf 1130504671472320532)) (node (lf 8486285992611741450374) (lf 1062970472097415308) (lf 3326245) (lf 1130531063107223622)) (node (lf 34637770711055) (lf 1843423) (lf 109962438402088) (lf 1108015262517346412)))) (node (node (node (lf 4630585349) (lf 97318524526737) (lf 7852564549) (lf 900825488791437336)) (node (lf 95117487743109) (lf 35737953542169) (lf 131407344877742) (lf 123158993993780)) (node (lf 101715094462601) (lf 1441187619047669792) (lf 9335178535360133824700) (lf 138005084799008)) (node (lf 128104984289447) (lf 134704470204565) (lf 3408193) (lf 1130538762775740532))) (node (node (lf 1006706695) (lf 64324987412517) (lf 7047274535) (lf 15033876534)) (node (lf 96766755192968) (lf 417835) (lf 13724904574675183108148) (lf 1130493675550572552)) (node (lf 1351843) (lf 11953940565910645915652) (lf 17249050849) (lf 1130534359494672422)) (node (lf 3154485291) (lf 1745049) (lf 3162467) (lf 8560117987306438590472))) (node (node (lf 1122313) (lf 9002857885867424759956) (lf 1621353597059760168) (lf 900819992306958376)) (node (lf 99516071190661) (lf 4094074925) (lf 9372058511608756486326) (lf 140754333827084)) (node (lf 8412526040113757855906) (lf 128106595147913) (lf 3293449) (lf 1130533261190987832)) (node (lf 95119232770189) (lf 2056395) (lf 3441021) (lf 8560036937906308562980))) (node (node (lf 110512261243017) (lf 135801968418967) (lf 139104127393965) (lf 1144037462198173740)) (node (lf 14429905047) (lf 8523341871) (lf 2105529) (lf 1071938082556829716)) (node (lf 31338833174565) (lf 581647) (lf 3375405) (lf 1130538759688732742)) (node (lf 11142328850567594852366) (lf 140752589668572) (lf 1638544) (lf 1153052358839484472))))) (node (node (node (node (node (lf 1106053) (lf 1153052362329145452) (lf 1106053) (lf 1106053)) (lf 131403519221927) (lf 1925349) (lf 13691453464)) (node (lf 7379454317793767399558) (lf 9076653869361651925142) (lf 1135037413527748780) (lf 1008906383766503470)) (node (lf 31337759301653) (lf 12819292335) (lf 2072827) (lf 138000521674774)) (node (lf 57727112241161) (lf 8929188018558074372242) (lf 3457327) (lf 1130538761970434152))) (node (node (lf 4630814725) (lf 106114751766673) (lf 15638241477) (lf 1144037460855996440)) (node (lf 96216999387275) (lf 101717107974297) (lf 909421) (lf 1144026467752984630)) (node (lf 12416393353) (lf 1153027620231151800) (lf 141304358887647) (lf 1130512369127571492)) (node (lf 128105521160357) (lf 14430036119) (lf 3227973) (lf 1044909887320227848))) (node (node (lf 4765048839) (lf 101716973740197) (lf 16577798375) (lf 1835208)) (node (lf 12013707411) (lf 1564851) (lf 9298262528114529304756) (lf 1130512367248523272)) (node (lf 29140078370853) (lf 1630279) (lf 3187075) (lf 138001864065092)) (node (lf 15772016811) (lf 761939) (lf 3375473) (lf 828759097989333006))) (node (node (lf 1188972293469052934) (lf 65424767508519) (lf 7449976939) (lf 963880282695057448)) (node (lf 7822230218758660702340) (lf 16980123837) (lf 17249001705) (lf 1130531059349127182)) (node (lf 30239724216359) (lf 15772262603) (lf 3293461) (lf 1130512371275055172)) (node (lf 130304007577741) (lf 14832804045) (lf 3473791) (lf 1153022670682914852)))) (node (node (node (lf 1204359) (lf 131404458745999) (lf 8929278100447367282850) (lf 1008900884731887640)) (node (lf 11476770955) (lf 35737953558581) (lf 8523735087) (lf 9371909855430677545006)) (node (lf 18143619751945) (lf 2089151) (lf 14020088513050675347516) (lf 137999715434528)) (node (lf 57728185999369) (lf 64327135043605) (lf 3178809) (lf 1108015258624950299))) (node (node (lf 13221568645) (lf 864788446912512144) (lf 15906676901) (lf 13423181868)) (node (lf 783705509597364358) (lf 12416639145) (lf 7986913395) (lf 954873085050912832)) (node (lf 14899396750) (lf 565315) (lf 9445881521099197104318) (lf 140754334023716)) (node (lf 128104984289417) (lf 1761493) (lf 3293511) (lf 8560027915313891016712))) (node (node (lf 13355786375) (lf 101716973625493) (lf 16040911047) (lf 15034122324)) (node (lf 46732801155093) (lf 2056371) (lf 16577880247) (lf 1130537656016338952)) (node (lf 95119098552453) (lf 8486466154191170060422) (lf 3350935) (lf 138004682637422)) (node (lf 33538124849165) (lf 1827037) (lf 3252619) (lf 9076861016248450646038))) (node (node (lf 110510650499207) (lf 93694038668630720082395158) (lf 16040943787) (lf 1008906383632285740)) (node (lf 47832447000599) (lf 1135012671898681516) (lf 17248985321) (lf 1130493676355878932)) (node (lf 100617059377319) (lf 1062962225558880396) (lf 3195173) (lf 1130537660042870852)) (node (lf 8707709974640019669132) (lf 8523604055) (lf 1638595) (lf 8560118003799113007142)))) (node (node (node (lf 872488965) (lf 8781505959783715618958) (lf 7047258181) (lf 1008905282778464280)) (node (lf 1206988890263601156) (lf 35737953558553) (lf 140203773452463) (lf 1008911881727377460)) (node (lf 84122774184073) (lf 11806208975238779568160) (lf 9445872513900345131196) (lf 138001997414432)) (node (lf 128104447402149) (lf 14295802005) (lf 3473723) (lf 1130537662861443182))) (node (node (lf 13221666949) (lf 8929043885775664726162) (lf 1892455) (lf 13423247412)) (node (lf 792713258540826760) (lf 12416524441) (lf 2007157) (lf 138553499156604)) (node (lf 19327623192) (lf 1728707) (lf 17249067233) (lf 1130512369261789222)) (node (lf 8560118009301034123400) (lf 1761433) (lf 3539291) (lf 8560036922513145774088))) (node (node (lf 11208417415) (lf 134702322458773) (lf 15503777959) (lf 17047486590)) (node (lf 99516071190675) (lf 4362575925) (lf 16577781943) (lf 138000521592844)) (node (lf 125905424130181) (lf 110514274869385) (lf 3211529) (lf 1130511270958104632)) (node (lf 11068532865973856059404) (lf 1827019) (lf 3375485) (lf 1108015258624950304))) (node (node (lf 92919001391241) (lf 105015777091751) (lf 130307900154029) (lf 123158993928236)) (node (lf 12282175639) (lf 8523358271) (lf 2007225) (lf 1130512368053829652)) (node (lf 8486322021408760414342) (lf 614471) (lf 3162407) (lf 1130533262130511942)) (node (lf 61026049777679) (lf 17114587351) (lf 109964250382376) (lf 140753327489132)))) (node (node (node (lf 2483134469) (lf 97318524493969) (lf 7852564517) (lf 1008911879848329240)) (node (lf 112709673787525) (lf 35737953443865) (lf 139654017663150) (lf 1135030263480287284)) (node (lf 10268893321) (lf 1441187618913452064) (lf 14093884496544902529086) (lf 17181925408)) (node (lf 101716705222821) (lf 1761367) (lf 3473729) (lf 140754334679156))) (node (node (lf 1543577607) (lf 31339638464533) (lf 7449927719) (lf 13423345728)) (node (lf 96766755176584) (lf 94905178124558540946620442) (lf 16980549861) (lf 1130494775062216712)) (node (lf 1368227) (lf 117111747289221) (lf 17249050817) (lf 1130537658029604902)) (node (lf 3154468875) (lf 1843401) (lf 3178857) (lf 1153022668803866632))) (node (node (lf 9740061028098481635332) (lf 9002857884217955877012) (lf 15638257833) (lf 1008906383363850280)) (node (lf 117108257235077) (lf 8389107765) (lf 17249001717) (lf 1130484879860072462)) (node (lf 8412490009117514285188) (lf 15638012101) (lf 3326217) (lf 1130534360702631992)) (node (lf 103915728511141) (lf 1126021967398977738) (lf 3359103) (lf 1153012775078117412))) (node (node (lf 6198790635083801870468) (lf 105015642742935) (lf 1135037413930598604) (lf 9372080991117006307372)) (node (lf 7896026202252887867526) (lf 12953575607) (lf 1908921) (lf 1130534358286712852)) (node (lf 22542605918217) (lf 909327) (lf 3391789) (lf 140754334302278)) (node (lf 97318524510375) (lf 843877) (lf 1835152) (lf 9076861041537218084932))))) (node (node (node (node (node (lf 1138821) (lf 9076897092324469669996) (lf 1138821) (lf 1138821)) (lf 131403519221903) (lf 1925351) (lf 15033630744)) (node (lf 7379454317793767399556) (lf 9076626847213796245654) (lf 1957999) (lf 123158725509166)) (node (lf 18143619768329) (lf 1564855) (lf 2089211) (lf 1130531059885998102)) (node (lf 31338833158153) (lf 1744981) (lf 3522863) (lf 140754334580840))) (node (node (lf 9463472261) (lf 106114751733905) (lf 15638241445) (lf 13423149096)) (node (lf 9731956871) (lf 12416639157) (lf 909417) (lf 1008922876978036790)) (node (lf 828746454143238280) (lf 1153027620231151792) (lf 141304358887615) (lf 1130531060825522212)) (node (lf 128104447385737) (lf 16577650839) (lf 3293509) (lf 6125057697579801018376))) (node (node (lf 9597689991) (lf 99517816152213) (lf 15638257863) (lf 16913072252)) (node (lf 12013723795) (lf 1564843) (lf 2023543) (lf 1130531058946473992)) (node (lf 88253503491431971867082756) (lf 12027736550504384708614) (lf 3195139) (lf 138001998282822)) (node (lf 8633859947400709554314) (lf 761883) (lf 3408241) (lf 9076861011850404134926))) (node (node (lf 1188972293469052932) (lf 65424767508503) (lf 16040960235) (lf 1135017068535447592)) (node (lf 954862087049461892) (lf 12685058221) (lf 2105591) (lf 1130533258372415502)) (node (lf 88858040197222780681601030) (lf 13758980235) (lf 3162391) (lf 1130531062973005892)) (node (lf 103915460010125) (lf 16980353237) (lf 3506559) (lf 9076861023945032040484)))) (node (node (node (lf 1204363) (lf 7010555477762724118670) (lf 1876069) (lf 1008901984243531800)) (node (lf 11476787339) (lf 31339772813353) (lf 909359) (lf 1135030263077634094)) (node (lf 31338296188949) (lf 1581121) (lf 14020088513050675216444) (lf 16845766688)) (node (lf 97318121824421) (lf 12544308438262509879316) (lf 3277113) (lf 1108015258960576620))) (node (node (lf 10000375941) (lf 3691421747) (lf 16443547845) (lf 15033794604)) (node (lf 97316511015053) (lf 12953526453) (lf 16577880275) (lf 963880284305670208)) (node (lf 14899724438) (lf 581699) (lf 9408965512754617893054) (lf 138000521805862)) (node (lf 6789194545579406164104) (lf 1843415) (lf 3424597) (lf 1153011673687425032))) (node (node (lf 10134610055) (lf 134702591025317) (lf 16040911015) (lf 15034138710)) (node (lf 10182836929063844724740) (lf 2056363) (lf 17114783975) (lf 1130538755527983112)) (node (lf 125905692598437) (lf 1035945575395639430) (lf 3449251) (lf 138005085290612)) (node (lf 59926403915789) (lf 1810635) (lf 3449251) (lf 828752495148040224))) (node (node (lf 84122371432581) (lf 93696104730989123407855638) (lf 1941613) (lf 112163609215020)) (node (lf 10256632912558071889926) (lf 1564735) (lf 2105589) (lf 1130494775867523092)) (node (lf 6715398561535624495238) (lf 1062970472097464460) (lf 3227941) (lf 1130538759554515012)) (node (lf 1433647) (lf 1040479) (lf 1835171) (lf 1153022670817132582)))) (node (node (node (lf 1409359877) (lf 97318524526761) (lf 7047258149) (lf 900819991233216536)) (node (lf 95117487743115) (lf 31339772715033) (lf 139654017663206) (lf 123158725558324)) (node (lf 101715094462613) (lf 1441187619047702584) (lf 9445872513900345000124) (lf 138004279394336)) (node (lf 101716705222823) (lf 16443416725) (lf 3350935) (lf 1130538762373087342))) (node (node (lf 13221798021) (lf 1482805) (lf 7986815079) (lf 15033860148)) (node (lf 79724123619464) (lf 516157) (lf 64329148440629) (lf 1008923978502946900)) (node (lf 303139) (lf 1613893) (lf 17249067201) (lf 1130531060959739942)) (node (lf 8560118009301034107016) (lf 1843413) (lf 3318163) (lf 1153012773199069192))) (node (node (lf 13355901063) (lf 6936804533563976614036) (lf 9076870068535266164902) (lf 900818892795314216)) (node (lf 117108257235091) (lf 4362575917) (lf 16577650871) (lf 1130531059214909452)) (node (lf 99517413499013) (lf 15638012103) (lf 3227913) (lf 1130512370469748792)) (node (lf 97318390292645) (lf 2056415) (lf 3391869) (lf 792724804888477732))) (node (node (lf 110511187435657) (lf 135802102669463) (lf 139104127590605) (lf 1008922876306948140)) (node (lf 12282159251) (lf 4228309039) (lf 2105577) (lf 1130531059751780372)) (node (lf 8486322024707295297670) (lf 778311) (lf 3211559) (lf 1130534361642156102)) (node (lf 11142112669538808283150) (lf 1827031) (lf 109964250497078) (lf 140753461706862)))) (node (node (node (lf 4630618117) (lf 106114751783057) (lf 6778560549) (lf 954873082366558232)) (node (lf 112711552868493) (lf 11511025036863824265240) (lf 139654017630382) (lf 900825490804703286)) (node (lf 12416393367) (lf 106115557171377) (lf 14093884496544902398014) (lf 1130494776941264932)) (node (lf 97318121808009) (lf 65426780905495) (lf 3522881) (lf 140754334695542))) (node (node (lf 2617319431) (lf 64325255864357) (lf 7986798631) (lf 15033958464)) (node (lf 1204243) (lf 1564861) (lf 16980549845) (lf 138000521560072)) (node (lf 1400995) (lf 8412634141899923931268) (lf 141304224555201) (lf 1130538757541249062)) (node (lf 11745468587) (lf 1843353) (lf 3211625) (lf 9076861008551869251592))) (node (node (lf 1188963496369373188) (lf 1499191) (lf 15638241449) (lf 1008911880922071080)) (node (lf 810731505810817156) (lf 8389107757) (lf 16577896681) (lf 1130494775464869902)) (node (lf 8412526037914533249156) (lf 13490495625) (lf 3195149) (lf 1130537659237564472)) (node (lf 97318390243469) (lf 8389369941) (lf 3383707) (lf 1044931881579905060))) (node (node (lf 7379382255801213173892) (lf 135801968320663) (lf 1135037413930598572) (lf 900818893197967406)) (node (lf 1253401) (lf 12953575599) (lf 1153056760913526968) (lf 1130537656821645332)) (node (lf 57727112241189) (lf 7449665551) (lf 3457325) (lf 1130533264412213352)) (node (lf 97318524510351) (lf 942183) (lf 112161461501992) (lf 9076861042636729712710))))))
set_option maxRecDepth 524288 in
private def p14330 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4ca43fc72507b921d6210846288bf11341a641c788be13a427981c708192096412883e90c70fc429a83e187c20fea42cc20510a7113c0b9483388aa0d320bac19702e91e8e01f87a29057060442c45df8876223a2ecc03f1109174e09e88328b9b009c42945b7808e225a2dac03f110d16b6022887e8b2f04dc4154147826e051a0a5c1370295059e09c8166868f0cbc1a34169827205a228ec5030a39148e28185228a3f140c28f450f8a02143a288c5010a21148628185208abb165c2ae45958b6e16b22c9c5d90b2516262ef85888ad317342b4455f8ba6157a1e5c5b507950af62ca82bc8b27164c15e4817808a21d20bbc13d02ed163609d886281d31414074452d83121632259c2ff102d094e09d8252838f1424259413f827e071a295c5070a55145e283852c82e704f40b94171827a05c20b0c13b02c1057e09d815e82b704ec0ad415d827605720b7c13d02dd0d0e19883428a2b141428b45138a0a14521c2c5050a250d36199834c846b050411a4335866a0e120acc13b02b1146e282851a9113114444441ff827e07fa422c051108915262838548867f0cc419f481587d2205244ec2cb058e0a0a2a3c1990162151a44dc0f10021214e0d480b300f905ae21d813910a605aa44cc04b027a06641018172912f06a4058807c907b02c443745ab889a0d2a144c35906660e8c1444575887215d441e886688d3060c234457582720cbc2ba85ab02d60d1c12f8895873a03f2449c30b02612246016835f0fa11e860c187a0911f060c033885390a6116a1ccc07d000e02b20bac13d02ea05cc13881fc87230e641c8488d871a0cee196833a8f4b04e40b54469827210ec3d241ff88d207fa2c5c055027a09fc2c5488b8826219a1abc05706ad2226199805707520d32443c1110482221225dc41b071a12ea442c18104ca0a7c0334883824200a40414873884a0e5443945918bbe164415e488188da126a205c40b093521fe131887490fb0484014807e86830cc41a045d1880a126a2b3c5d10acd1e96131816a80cf04e40334357888e0ccc1ab87a4908b080c422487b83de02b20ffc1ff03b2023c0e34879899610322e5c13d02e9169e2e585a690c3022c05780ac887f04e401f8067887e2182032c0650002019a43bc32d00360cea2e1c4670935045e08b85c290e70cc44394855838a0b422d1c8550b4521ce01a887290eb04e4220816a90e70d741a048598272042c131885900c921c6102884490df04940d4808490db0c341fc812e8f43098c120829f0f4121ae208845a90d3112c26d840b094120c602c8830885f10bc1c9884e893f0cc424f426b84d61e8242bc867008217043e9c0630ab716dc2ad47d1823a0124041428988a201341a64287850e0b14144458d826e16323d0c1390f411f3e0f784068f4b0e941a647a3827206040b4885700c51e8621d804302d517262e487a10fa2061c3e947a1831606343e745c98f4a1e8c0c487a0890b04ec018815881bf030c06f4481890a1014240457f8b9215fa433c43908b521960dd81fa90c710cc0b0439187220f72405c3f3026105de183830b02ed173e0fd8503101515f62be85d90bc1032606483dc8b17114c0bb432985fe0ca2137c26f0bc6173c2c5486184ca05aa42fc32f008a0d1a42ec23105a1216e09e844f081921660b58857893a154a292c525080d21562e9855490a712742de4851837e083a37fc75f047a1bfa2d7c5cf0b5d213e198835f005a0d02257c40d0a1212bc1ee484d85e60c5a425c2d90a190ce61968338909317442d5484784ca196a0a4c13702911436280850c907f0cb420a83388b1b08f420b802102950a7e14f85750ba21632070c0c301c116ee186830b080d15261fc830d0a59146618385ba86570bcc41f42bf87e20afa194c1bf0432084a15fc5070a720c0c29640e987d21462071c0e3001203a2043c32b057e0ca2042c087000a02122a3c0490109000e00185490a8d0d3e02b834e902f086440b434f86660ea4228834e9057105c0a44565841620ac22a833301f60d3a2a5c571019e152c2b24845827a11240cd8172908708c41414841806a039241fc2d90631094e217803703ba094c0b0483d8ba216f22e1c0c301f914be283852e8b1f170c2c7483b866204ec01b80109073092412982d0906f15cc22d45638ba6158a2e5c54b0b9520d637483dc8ae715b42df433f886600dc19f456d8ba615b22a6c54d0ae50806048801083fb08040fe82d086930ccc1a4434b86660d2a418c333106120ce2838177089e114c297483188aa0d2a417c13d02ed037606b80dd002120b6199834e905704f422a81768ac317342b048298a0a14622dcc5d30b4516ce2ec857c8b6316e42d9454f8a9e16c2413c5a70b6e15c2412c45b1047168c2e985be9043119c23f481f8896125a40ec4090816125a40dc403080a125a40cc5dd0ba9205e1718322863b140c245831c902b1414175847b0a35204e40783168ce30b6416b867081930324097481187020e82323c2d90c8d203e2eb859a901b07ec15d826e8b7703d4097449f885e0d0224ec5d10ae9101e24e8407093d167e2cc83168b0f17a418b85518aa2167a2a2c5510b0d10062a285bb0801202e29085e50b0b17242c245818bbe16022ebc5d90bad17762ef85dc863b0bd41f7852106370c642ee85df0b310ade18e82b70635) (q (ReplayFast.packedGroup 6 0x4440ac87f10302005c3e3803b00ba15642ad858f0b8208b43f3822b0ffa0a8411b8241100e10c40ad81a1100210ec450422b806e08ac2c6422d8ab2163c03487bf022208f4150422b846e0a820b3c14700d21efc2ff87f902b21fc40c087f3044217e20a3c7c900d21efc2ff87f9022205643f88181002e1f1c01d816707fa01742aa85530ada12740b487f303de08ac0e48095028e1f9a04ac0690f7e1f2400b81590fe217fc3fc81810f8e00ec088805d0aaa157c0e481df0f8602260448094828f08f40a341678fe617fc3fc81590fe201a43df81810f92005c3e3803b022201742a9849d0aaa15b445a8801045a07bc0b382630f9a0dec1ab87fe845b08b411581a1039205243f348b580d21efc3e4801702b21fc42ff87f903021f1c01d811100ba156c2e088b18876116a2ffc7c90bfe20043f981590fe210ec03487bf030a005c3e3803b00c2156c2e088a10ffa221e22d840f082e104c3f38807006e22d2438c433116105660ac87f290bb00cc44847d1911a152a2fac353066d1746207843308621f443fe4343806610c412a815e84eb0d4444342718826005c088885682e310cc01b834282b305c40ac413f88da04fa0b8c07b040a113c2e8807b040a113c0bc8173000a05c403487bf0f222174400818d03161fe43f3827504e217d242ec17900d21efc03d87910bfe1fe40c387e702ba057c0ee81d704620b44184840682b301ec3e38159100221c402c833682b31f1c42e80690f7e00ec45c87c302b21f9c00c806082b301ec102844f00d21efc3c8818f03be00c40b9815d02b2015421987f90f9a1ff4460c10b117f006c031485d80f608142278791117e1f9c0c7817302e20014203849b06121014236815d02be077442e48bf80f6113c20b88bd0ffe0d2e02c882d07620d2a45ec55b0b82219a45dc01500c122e600a88b78076018245ac19d049e057a458c0370681200e03488370f7d01ee401835b00f522ae0ce886f0ff1127e01a849e913321f43fe4891834a109c126815e911b08fc20e814a90fb107c19c487b84620a12437c0690f7e214e08987d48cb7098c32d4837821a1f523e8c88d100d1e8622384628c031804400410380d21efc08581030ff209343e446018ff217fe27c88088beb057c0ae824b03ae0b420fec0690f7e05d608387d482b305640ef815d090a100c202824502ea07f40058171027e09d41684159849605622f9c04b0105152e279880688bf008c11e814a8733010c13187a486930e941a4420b804a052c2b685bf10cd01a603487f282b3079c0ac412d8866057a080c43302b901ee253880080d301ec3e38069041501f60ef815c80d301ec3e3806906b20cda034c07d0f920e6405987d500d21fe40d4812506b6200430181010f9a1f44448802b06da1f9c0bf8660821f00ac0ac406980fa1f241cc87d5021e01a403a860280d30e643ea807d0f92043c059807b06b620040c185f50c1217cc034806f023a04b21ccc16310de1fe41cc8085023a1f3414382630c010e6643787f900fa1f240bc81ad033e20043f3843b0a5a105c41b40ef84c603ba1adc4f7101101f61ad87ff009a00a40908359010606a43fc81ad100221f43ea84a71006117c1d287cd021201f21adc07b06f61f1a1aac56d02950cde1bd87fe84171fc4100837d100501f60758199035201d403c87f1050e1fe4131861680f701ec0bc80b1008e0cdc3fc820b024a01f2105c3550fe2082c03d80b1008e001c01587e702fe20041ad87ff06f202b4103880286ab0cdc3fc807b02f202c40238203024a0e6219bc07b02f2011c3c883370fce00ac1aa880103061fc444c8203080605bc0ae815f046207740eb83cf860e0b421aac36104150cde0c4817b100221143f8420b808e01ec0bc80b1010200ac3f38085066e200442287f102f6082a19bc189041704943fc407b80f61ff443d833680f70cdc0cf87e7035a200420b88b103521fe40cc87f10162011c1e7807b06aa1ffc429804502d616f4131820b0f9a003c2ba43cf866e06a43fc81ad1002011c05881990fe200b403f80ff085e21f408e87a0866f02c402383370ffa00b41af8080866f02c419b8013005600a43f387c9083e152c1b083cf1001152e042886f01fe04743fc87cd047a03042a5814a866f02c40238337100206b41b08080866f22ac2ff84150f86007c092811d0ff21f3419b87f1008611a42bb88b38b720ce219bc5ff03320cda458c435087622643f848ab8162011c03e887b835a20042ff87c303321fc421d888f0b7216fc4294397872e03923d0c7cd0f921e844034853833e1f9c20b845a8bff011c2ff454d8a9a1fca2ffc7f3094e200c2a6c20710c10cde19b836d0fe602c42ff43cf805600a401387e70f921f0c44785a9094e153440188090fe614b410380b10ff206a44554373887606140b4436d86da0f3c1b940d9893a082c40b800f01b1082e2208045093a21ec0b441058416214a077c0c1020a03ba457c45302e50236236808d027d22b622185c291570c8411648a984e603f2453c04308d1229618688a387f204c2450c41508b5227e12f816a81b3097c07e40cb81b2032a44bc41308b5223e00f883e8837106c19d4887872a0d021e9c3bb068108060cc804b10b104b609683d30401127e1cd849e869301341a44201825604b416282c707aa032c100488587f2) (ReplayFast.packedGroup 6 0x214c0324147882e017445e41298076153403d41038076014c03d844d105a039c02e80690f7e00f403040e7874a1f3204ac03b00f6014c04a40d3900201a43df801900ba165c0e581cd082e052c03d803b0142121c3c6878f007e02fc2bc80cf8ab6018205fc43b007e0dcc06787a48007017401d80a100f6121c03487bf0f1a1e3c04687f1007e000c3f38019017e014c03085550aa615b424e80d30fe621843e180e7100210ec20b859706e61e940a581cd0396033e11782f7019d039e03d803b017e01a43df808d0fe200fc02e80030fce006403085550b72001c1a9889881a701ec01d82070fe502fe3ff80bf00f600ec04687f1088201a43df80030fce006401f805d0142121c3c6878f00c215542a9856d093a05240a5881702d20b6c11782f70376033e2c9858303f502fe00187e7082e200420e854a800f014c2d54003800601ec00387ff012b11342d583b11059001e04a800701cd025603487bf012a1f2400b80071002109c03d803b011a1fc401f805d0ff2044403185550ac6034c00480bf02be08dc06740d380f600ec04687f1088201a43df803f012a1f2400b805d0ff20444031855310920d1c1ce849d102e097c2aa85b901a6001c400800301fa040c3fe81050a95040e2138037020504161c6841a82070d741e94095800e2004213807b0886000c03487bf007602343f8803f00ba00cc448815f0ff2034c1238251018602542a9886f020a018a04ac07b007602343f8844100d21efc01f805d0f2212740b481ef02522204168400780d21efc02e8095000e051c3e4803306860934403815f0826040a0a3c007012a01ec01d808d0fe201a43df803f00ba005c0318555028e093c403841310ad051e03487bf002e16e42e8815f006e00c43fe888f0f85001e04a807b007602343f88441000601a43df803f00ba1e4406981470f92005c03185550ab616e42b185c10ba2225c4038159082a1ff401b815f046e059c094800682cf01a43df8017107602fc067415980ba01a43df809501a6051c3e4801710ad001e003808f1072057a0a3c00300ba00ec03487bf0686030c403841310ae041600d80150ffa1f0c045883a812b01a43df809501a3214c3fc409580d21efc04a824d106e1f2204ac0ff03fa1f3404a80c190061f2204ac00300d21efc03d803b011a1fc401f805d0066030c0af840f0ae9000e03487bf0076013c3e681750076013c02987ff00d21efc069807b011a1fc422087cd007e017404a824d0f92005c0318553093a05a4060881705ee01a43df805d007e09343e4801700c60ddc2aa8563049e201c11b80d10712000a04ac0690f7e00ec02987ff012a2004002805d02be103c081c4330ffa006c42b400380d21efc220832f007e04e402e803b014201ec243878d0f1e08dc126824f0f92201c00b80630aaa154c2b18003093a03440b4838b037a0dd40fd85450795034e03d803b011a1fc422087cd00d21efc01f882b0ff1025603d803b011a1fc402987ff009e1f34002805d084e057c11b810309fa1fe42d68263053d017601d807b02f2023402e87f0811b0144082405d80d21efc0c081850c0100ee03487bf02b21fc402e803b02fa034c01987e6807701a43df87c7007602343fe801b00c2156c2e08147012a2284400409589fa02520a3c09502b21fc421d80e789fa200204ac0690f7e1f1c01d808d0ffa006c0308553093a05643f880e704be0a1c3d288170129039e073814702ce04c402e80c300d21efc3e3803b011a1ff400d80610aa612740ac87f100f60fe41fb80fd00ae1ffc22081d18f9e05a20b3c05d0232051e09580e78b7601ea046c05d02b21fc403487bf0f8e00ec3c6878f006a023406988731002039c3f3801900c2105c00c843b007615542a9856d093a165c0a583730f4a08bc16d81f103e616442bd81d481cf017401a87c7086609d419b40d380ba05643f880690f7e05f40c081850fce1fe44488800811b05643f880690f7e0234400843b0f8e061445c8553093a00ec3d2855b0b82039c06987f881df102420540e782b21fc421d80690f7e061402e803504c61f3422d80c3082e104c3f3880704aa0e6c07340d382b21fc403487bf0f8e0234400843b030a22e43f9855b0b82221a046c87300bb05643f880690f7e1f1c01d87c9002e17fc3fc81810222017407787cd011a110404ac43b0ffe0d5c400408d8f8e01a43df803b02b21fc43e480170bfe1fe40c0811100ba15542b1808d100202543fe80690f7e044400b854b071a0904069409582b21fc403487bf0bfe1fe40c087c9002e1f1c01d811100ba1fcc04688010aaa15b404a87d10fcd0256212807b088606842fa8462811b05643f885ff0ff201a43df87c700761f2400b8181022201743f985590b1e15542b6852d0fce059c3fe8037086602341508237012a0582046c0690f7e1f1c3e485ff0ff205643f881810076005c088805d0aa612743d287f30aaa15b429687e702ce1ff4219803704c205a40f981f103de156c2e0807b090e1e343c8878f08b6104c4048095100e05841298249028e024c04687d505a20c4c29382bd0b22164c2bf85d50bc20744286851d098219f20a3c069016e051a0b3c1590fe201a43df85ff0ff206043e480170f8e00ec088805d0ab6170445040ef8aa6159c07741478fe61f240b38147061e01a43df85ff0ff2))) (q (ReplayFast.packedGroup 6 0x83e15e8055041d0af6109820f089e172a09fc2e909820af2047c08f027d0c6616b83188a4b015c07e43cf84620f3a0a1c25905a2050c0dc81d282bb0964216815c8a3b1474288426985f61604134451f8a6e01f228ec3c30a4105ce0b982848a2b1ecc3d381890f691116221844483d706fc10b81ea8843108433441298a2a1f7c09487b88a2b14540c2818b0fad14563d4817f0f61144e18083248933113c24c450f825e013c09844d78d7e1d0c0c68748888b111429744d58ec61e1c0c4872c82e7114c0288172866b1fbc3db81870fb90a1e19a828689a3012407e44cf8b32177406842bb81f6188a0fbc1f7057609b2266c4cd053a0a5432e44cd8c320a4c305446787f20c3423344bf8466030c12b44bb87f215241cd812f0262121c26380eb0142203224dc2d70c5d108634581650d4d03461f780d0823f047c09743158b3a0c520a0c141084105d61e681748383142c0e0426984d207e224ac0f311350206023808088f711c40dd81d283f71f140fd87e888d701540b9446987f21462233c5d300a2228a165c055026507060e082d085830b2c1608258819304bc06480fc866f0cdc011415d84b2096c019815c88bf11c433a44258a92139c20d44218466004220ec2f305e21a12007c00f01f90c4e1cd83130a91091612282d088370fe4186852e88171254206407d89a60e6a018c03100f9102626684d50819082e20f820a87fb0bec06843b186020ec214fc413053d0d6e20e835a80d702a403543f5803a21f21eec0c71151025617c8094871f0ba41c742fd804a21f20f8c19b05f9004e022801281370f7c04d410585ca07c2011c023020909d601a827487a70c044054101806e04020eac2e503a900ee0d3803a8797016441943c9806e163204ac3ed01290ece1f883090a5509a62ee85210a3a0f241348590876308941934053860a014a1cdc3f9061a14aa1c8c0f5060e0a021c7c4c10a2508361728301041903a623d80e8871b133c43c438b861a22121c4c04b033202020bbc177025d0dde00c841710ad0dce01f837286eb113424b435b8486052a1abc19d04b5052620f80250672209c0a44353868604443e985708687107c22f41e9806207a20edc03703b50cde2d384ba83d310b40f4815c865f10843d043138896126a0edc1e103b50bf62248874858f135c14242bd8a621452159c111047a184a130c03304c10ac62218496855301041a342a188ce216a14fc43708b50a1e285846b07b9098612a816081f70c1c1fb80fb025d094e18380f50255094617d84910b9d092618380f90255091e01a816680d701ac10e80ba845b0b5c0e541618862058210ac4d107ea14aa108c215058e0842115c093016d07561f181d4841b0acc0fec53d064907ee028816e83e706ec0b281f8837b06f42ed41f1860614cc19241e785fe087c19141db885a05720eac53f10510736157832480d30ac403440ad85ca14f405641cb83760752060c53b018106f62d7838e832f0c5c2cc85dd02470fbc091409b85ba12e428740978136025c008417587aa0dba0b3c42b0681057e18b8159901e14420a3c2eb0a760f8c28a412982fa1faa091c48b0a41040e17e82a90645039e1f9851881af08bc0b282bd0b0a07e2069c2fd05520c9203dc30b00f503462488520818b0c0c29c83268183130428a40bf897e1452056c21f05fe0c9a04ac4c90a3d01ee055880a80d3089c043405d8b62179a029c16d041d00ee213802b02b9000e1ad8002802711040b44003807601ec03487bf000600e401e803f00821f343f885650ffd000e3f980950fce004c3ff880100f6113401d805300d21efc02e87c9002e040c2a9849d105a000c0ce818f0ff21fc423480e680bb004c3ff80690f7e02fc3e1801500ba156c081405d900202b43fe8415012a1f9c001805d0b82116c21d80c0815b01a43df80130ffe02fc3e18015015a02543f38033100201ec226803b000601743c880610aa612743f98809040e06740c7849b0a4a1fe43f8846b08d20e4407087cc817f01ec01d80530a9902b600987ff00f6113401d8053105a0ecc0034013900201a43df843901a2004c00d8017002a1ff43e487c3017e02b409180d2817f200421c80690f7e0344009801b0ffa005c3e480150f8603141a3805d0b7a170424e855b017e0192069c0950fce200421c80ad072a093407140c5812a1f9c4008439000616542e08129015b02543f384331002000c02e803b00f601a43c88897100e09541cd816103be038c0da8051011610cc198813b0022031406a80d702c205c40f381db013e0b4410680ac818303043f840d1900210e404a87e701a6154c4248347093a155c2b480bf01a104a60ce87f281a304d43ea40c1831e1fca05fc39d012a1f9c00180690f7e04a40a387cd017e064406840bf812a1f9c03480bf000601743f881b5102e097c08b80c0828f000c02e80690f7e042c07687f9102e06443f8412980ba00ec028804f0fe21f34076881681a7017403487bf00c61fcc05fc8ab00050256400805d0076028403d848700d21efc3c6878f003202543ff804101a601443f880bf0252018a05fc417003215542a9856d093a165c0a5837305b606ec05f41298076013c0fe87cc81a701a43df8801012a1ffc020801900ba04a43e181470fe2034c0678570828f01a43df805d0fe6000c0cb87f9028e) (q (ReplayFast.packedGroup 6 0x1afa06cc50b0a120ccc22340178ba6068c0c98459036a005c06c86bd0d86054c36283a500ae064c1d1882c82a7064c0bc85ab082a01142ef86cf0876141c2de849d109205a43d2834703de097c1ce886906f21b2a06cc017032611640da85d302f203640a982558036105413085aa82a710e412a85c10ab61c4c089806481b3005c0c98459036a174c0d181790276054c399803f01b210fc24e85bd0876095643582890ed103663b285090a0e1dbc06c83a908a2103c44f84da82a7174c0d18179082a095420881530b7216fc22d88b10b5e0d3c39f415382f2068c2e982550822105443b838704ba156c2e0845b11620ffc39e8153066e1bba12ec1790346174c12a8411086a09742fa873d00461bba2fac4150a12141c01f816b117e097c08885f50de910d620a8877070e05e40d185d304aa10440618153007e05ac45f825f01fe044c38a83a50a49054e06180330a160f6c1eb83d102761cd439f8333111212bc1e0815301c9104620a82c9059a131c21b828308b616fc2de85b9093a10fc39a873d00ae008c37783a50186046407e4255882a006c0bc8255086e2092130c8b30b7d095621884150a160f6c28483d707a2141409d826106661034257843508b616fc2e085b90ab621dc12e838704aa1312130c4e10ef5097639f8701007e044445f40d98a160f6c1eb83d10ede1d9419984ae802f17e40c98459036a005c06c850706f61b7c0e8c207080d03661bc873a802f17fc2fc85b1032611640da85d30346074422583a709c216c421a817905860b34130825d079207840ef822304e2005c20880ff01b1104624787a2802f005400b86d284e31e5413886fc81b30dfc20888970b7a170406c855b0dba0444032441189461e2a130c5b1086a030c08c82610b7a225c1bc879484c3127440b837b04be0de407e804f0dd107462fc85ff00820d142d88435032611640da85d302f2141c22b826108221e6c0e88896882313bc3cf42618082141c2ef841108260a24203878b042e0f2413082370df204442ec45ff8bf2064c2e986bd0bfe13bc36845ff8b62064c3668413008a177c367837908961b2a2fcc5b1032611640da85f90d8a0e8e22683a30d9517e62e9819308b206d42d882890bf21cd43ba803f0822128c3bb844b0bbe1dea2fcc5b108660cc428583db07ae0f4409d84af089a17e43cb84a3000517e62d8844d094e1e2439d8411007e177a0e8c5bd093a07422e9c1930ba606d43ac828909521d6a2e9c1a10e85152e24586888513142c282828886eb141c1ba43a38a16141425186c9051307842a541a78746136a0cfc54309fd064e0d3819f03261d220d1c3d7059204ba0c9c1790326067c0d182890ba517d622883a909b5179e1eb82c90261128622684a0851312743978743114e1c14144875104ca205c3a3834986b20d22144c49d0e86229c382849d0a0e0a241d387470026205c0f7825f10d2176e1bc874c8ba7067c0c981a702f216f43a4872f0876225c3a7845b082a10bc3a245d1894e1d1c226874c8b77139c3c345b18a16142409d8331086610322d7c43908761cd22d6c41508261db22d5c41510cd0cde120833681830ba41f180c08aeb0fcc180812e866b0cd40c0817b0f5d146e0ef81008987110442f432783de004a137c22f04dd0c66172853f064d056616c847102b20c62122c4c10489065e17a8196817f14f405f437788ee130c28d41bd813612e40de435b83160dda013c0b3004d034617d80d0804300841ad43b185c60ec228ac0450ae9036602780d8838f11740e3434d874a015c1a6438388aa1032122c2e90a3504a609482450e921afc0c2872e81970e0c06542f98846109c12c42c1858207b20bbc4530b1605da04ec09d0021032e11980ca84972224097408180560202122c24b0489003e00785ab05f205fc0c585148b57003c0c681830a290be63d581850fb1003e00782f902f6061c28a42f98fda05f43dd400f8fc61f6c0c087ac8017002c00741cb839615f41fe40d785f20b6c28180d683e712340f945a7890a0db21a9c01b06a5159e156816d113a014a13dc27b05a10a3e147865d0cb20a3432f44b18ace1a7203ec30d00fa085407e427b84f612c208dc11b025d12c606384b10469167616b8196899f133c18b45878b0e0252291c2f90a45035e24681bb01ad02fe17280be8b2f1a0414686848b2b1774249459385b21442257c451095d164620384568a1b175c286823b8b66164c11d81d2847311c416f85d70472117e1e38510847306ec16f85010b66164c11c847a85d7117c35a40e985d603a22c7c42d08f91636269852e8aff13bc40a452387da148a2b8c0cd0c99159e14686a88acb101c3fb43e7880e1fea05fc3e7017d158e245848f0d2109be076826e8abf0bc417a86aa870b0fa41c244bd84a6182a1c2c477097a0e12223c44708191566298807c872311840da431d863a1952104c2d1011f0824047426f85f21324137809482e7094c07a8173072104b601b812c851f0a3c34982990d410a3e14782930d29155e2cc85dd092619520fec2e9055e07f2249c2f502450d5e16b81d284bb0d5c12e440b8926102a1c5c0f90715153620b814a899b0ba40ae851a8713096c0198258804f009c1c4447f899a1a8430e82970cbd10a6214847e8a9710b423f45238992148a2a2c50b10a9149e07c80f70021) (ReplayFast.packedGroup 6 0xfea080c3df070203340de40d98156224a062c22505c6031201bc219006d034e29e80d2811302ac452403b80761522040c30d0429018618483f9025e0e6c13b808680bf08d4104405b89820ba412d404785ba204c04d403f8602073201ec18b041500ee272841a806f0bfc428401f877a17b200dc41500360ce42d188b6802f00f400c810b030e018a00ac529092d001e012833a8007000c00b812d020200dc16182cd000e00541af842f072a0cfc0aa825b024a020c0428047013e02e200ac0030866213c003c0070006005c00a801f00be03640a981db0efd007e00b8003002a001c00f877503b61d1a00fc0030076000c2d8844d020d0056001805b0a16000c19885090866005442d85b10892041c00f40158d7e010400380030b62005c09685070e961cbc0f486d5002a02043a48107007e01842a9849d064e101a040c4430bb5016e0a781710772055201dc35102a9001e0018007007612a4001800706ba1d2201fc05b059e0b2409484d68077053c1dc817080571dcc00fc3790f01001e0018871076e000c00b83db08de0cfc08083d106de027c2fe4003803e000c22a834a8007000c00f80d9000e12a43a440078006007c06c8007027600ac3b387370036106409c803f067216842d4855d00c206043ac84f50f0602243c08081087a00ea044c3330a161424283844d10361032040c6e506fa1e0201dc76708320cb4019878108ca100425684eb0f0900ce1038032805712a4001c16100061da40da87448007007c06c81610102001c00d8161107e16a42dc855d0b7e068420a803b000622c439c40038076007c003813b022e10c43c5829f000613ac011802b0eb500ee00f800702c2005c01d8185036a1ce402c8859094e1e2201dc01f01b2001c09d87490e96061421681170e5d007e0b0801f00761dd40da87468077007c01d8773000e016c1b18161002e142c2838661030a1d1c39a818f09461dda01dc01f04b9001e00f800701b21d1c003801f01b205842858507036a1dd4252803a800f007c0038773021a12a43ba4007800e0224253810d0a160dd43c4410d82c20682044c00702c202063bf81b50e91001e252808109521e041eb82c906b2001c098408189521b1a02fc77505121d1a01dc2b10eed00c6244840080570544384401f8a16141c00f82b1003e00ac3a4850703a200c2015c01f0076064c0b081a1033a12a439c818503061b243ad802b033d00ee0b081a109521d2a018c37b0dc9007e1bc811b033a05840d387810e9a109c0d087890832005c01886d9003e06942d285a90ac2157401d86cb0082017c1bd86e9108a1cec0c0875d10ba1bf408687188077005c21380310db20f6c1eb83d107b200ec0e48081011220d2040c01701620d8404041a786f205840d084a90f11046e0b0850b0a0a046c3b38427034e046c3b3850b0a0e1294158876a836b142c282842d03c2120a015c02b024a16da08dc19d002e0f5c164837906f61dac371808d0e66060c0c287550d861d14015811b0b6d069e23e8768834b007c19c41a18a1614142c7419f86f61b9a0cec161002e18a20cac0450bbd064e2858507031f081424c4119823204ba0c6c18d0036044c42b4169830210fa0b0c01707b60f441b581e906d105560a7833e82a703643a4414f802e0f6c1e881db0a360dba06cc13b084e0362032c5090a0e11440d34017802e01940a7818f0e8d054601e88c0829f04ec00b8117085a11540c781950e921d2c28585070946125c3a641178a161424199838280cb064c0328017031e1afa011c3a70045019600b818f032a01943a44107894e1d32032c01700ca142c28484330662216c0c785da80cb05e412a8017031e1d12011c5090a0e114c13f84da802f005c0ce872f0326005c0ce86bf029e0194011849d0b7a005c0ce817909ea222c3a74065829e005c0ce80650ba216c2032c01709ea008c24e85bd029e10ec2d6817908b500ce28585070941008e0bc8017033a053c032843b007e1d1400d8415022e1d3c22d84150b7e17042dc855b10ee008c45f83870de203fc019824d01ca030c38281070e1d045e20a85090a0a093c21884c5070e0cec41188b080cb053c00b81a5033a05e428583db07ae0f4409d83310866019408b84af0ea20a7c3a784f10ea5045e03285b106e607bc3a3888b0e9e138c0a840658b6210ec01f87a504be16f42e0855b094e1d34226844b0e8e1d44135870500ca0dec37040659092130c1ce804f022e1c3c378810d00c905462838590829f005c0d2819d0e91005e0c982c9059a068c2e9801702a605a40da87370b760a0c3c281a10ee6053c01b815104c2058437b41518a0a141c110835110e20e4c1db819e829f0ccc2dd878504ca142c1ed850907a2141c09d8151029e07840ef8217081a0dc422686830f021234352415180ae1e14284850504c21bdc2da81610f0600240a88155098a0eec1d680fc84c3030c1d281190a49058608885b50bb21e0c11b8160834305e42e9801702d21cdc0a985bb0f0a10fc2bc855b007e06843b3801b04c106860b4801702a6174c0c981b50e6e16ec1a285070b62115c0d08217080d06863c283c9046e06842ec426180c60686089871682d3117409d84270342174c285850902d2103212ec4f70ef905a616482cd09d20a0c3a884610bee099427b874082a7005c0c986c70342)))) (q (q (ReplayFast.packedGroup 6 0x1161eb82c90231010e28585070931010602082030bcd010600980270032116416182c90a0a141c02083230086135c2a18003059a0b0c013801309de096428283bf075e0edc30486650cc6195c080866680870b2401382c30646010400982cf07ae010c10985050a0e150c1df80ab0109010e04681308083004c01380190592116400181b7059a0b0c27782590646010c09080e3076e0102021c0270586000c166801309de096401286348083004c28285070a8500e6457828502dd00ce2b9852c805f000c019802f0e4100ce001818903061c7a017c18902fe1cc2016c711047e1c6a015c779047e1d5a014c755047e1db200cc01309ee0062012c003004a1c8439582410dd9009637f823f04861bca00cc7490026009c01280190e6e000c0d987590e4e1b1c0c382c9059a05443c2802911121c1c140865a8053009c3ac8013004a006439b80030e4e1b1c0c381b302a21e142858507103e00aa00cc3d7059204bc00c83a50795006602a813d00061c9c36380190eb2061c3b98041005203fc03185550ada2234277878280531d64363802900060b0c166802f005a127c12c803501c900b600187270eb20b0c1668257005900be00187270eb20b0c25f80c3005b0acc37b4029803e1b1c3b9804100061c9c0c383d705921d9c1a986f7018600a436b802f0022022c098402980061c9c0c383f50b4622ea012c02707ae0b2401980250052151c098402980061c9c3ac83d705921cdc0bd8039001200a401686f70ece0d0c2b5849d008613441d3878500ce01141a4877280871d6400187270e6e05ec16482cd04be0a0c40b88890ee500e6024807f016204c2012c03300061c9c013875900260b0c1668707007208dc12c8257093e00a43b3804d083e009439b817b0086052c2b5849d00ce13743c240398066000c39380270eb20f5c1648039047e08f43c186f70052013c03f80b10265013e014800d072d01360cc85f2807300cc0138039040220c401540398e0e1d6416482cd05021cdc131861102121c5a019c11d034500c6001841708261caa013c4fb0025005e001872903161b2a003c0250ada052c2dc8007026e0cb42828507002e12dc01886b28043123c245868c8037123c2a54013802600e43c34017804a16e42b680070972052a009c0170efa004c36880030e5a006c20b88670082000c3968019019e1702009c7530026005c3be883d02a5006e00980030e5a0f5c164818b0ea61b4441e8130802f000c396801b00721e1c0bf80168037004c0aa83d7059204bc00d80270f3e004c001872d069a100c27a82750f3a1c0c14f85730041006e3a9801b0cc2013c36d801b00061cb43b880270f3e142c1ed83d10a0a0da417e81e5065e16e43c385bf053e10a43ce401b809a1b443b8801303561e1c00d86eb094e00cc3cc404f8ee2000c396850b07b60f442828093029e0dac0a481c90276120a026c01307b60f4402681250ea606a42e6836b0cc100e627e8012804f0f5c164824a802f20c43a040138ec6009c3688017009e1e1c009803900061cb420b81870032219c2df856d00ad004e001872d009e1e1c20b801700261d8c01386d1030e1e7c21b805110621df41ad886701fe042c08885bd0e161c0c42480c3112a0aa2028c04f0f3e1d8c001872d004e1b440c3874103660542027c161003e005c009876300061cb401386d1030e006428582cd07b213cc3ce888d0ad612740b48741027a11240e385ca802f005c027877d0796115416482cd069a0b1a027c01f002e04f4285850900a21e1c224840d009e066c3a94057822a052a028c0030e5a009c368876306b6044c38e401784be1d8c001872d004e1b440c3801905920b343a082830502222402c40138ec6000c39680270da2061c00c82c9059a004c12f801700a21d04140805700b31df440b85770ada22343ce84df022a15343c3405187ae0b2402882ca809f1d8c001872d004e1b440c382c3059a108c17c879d047e195a00bc2c9059a0a0c02a828480271d8c01386d107ae0f64009805900aa1df4385810b002e1e7c1d58267073e1a8a00bc0590efa1b44001872d09d20d6c3c34013802e1e7c009803980ca1df2009c7410882005c3cf876300061cb401386d1030e0064284850709c21e74446856b093a004c1cc870b009e0e9c37584db03ea112c3cc40178e821d8c001872d004e1b440c3850b0a0e005c02780570dd61df41bf81510f320ac40d940178ec6000c39680270da2061c3a0803900ce15e42ad80170e15009e0138752822b000c396823f09c21e72072c39501c9009e3b180030e5a009c26a8787082e04543cf843708b616fc2de856d093a14b438181710e820654135877d06921c2a0b8c04b0332220a08ac1150e8208042538798822b000c39684170876116c2df85bd0ada127429688a70e061c2c06180491112045428a877c804f1d8c001872d035a009c3a0817b0e821d8c0a8816189d21e7a0a8c2c9059a131c1418846804f009c0f8815082ab13f43c3415386f61baa0a7c79300061cb416783db05860f4436d81ed06e2053a0a8c79300061cb416783db05860f441b786db03da053e0e7866e82771204215836a813b007c04c809c81d315fc07441398156094a096c3f701b1007e00f85f0823f047c28941298a66152208dc53d071d045e1ee82d0807f0b8401f410d87e6) (q (ReplayFast.packedGroup 6 0xb940fe84c1022d006600580ad0c5e007c00c800b080e181c01b8563017e038c31b85710df618cc31586370caa035c31d401f801614f403440198032002a00ec1bb0126028411581ca8017002c31f401980a20412005c62f0936002c00c801f003a195431d8295026604b4327401f8032002c24d841d003a18ec00f82950b3d007e32a8633009e18ea00ec64b07d20c341fc8019001603fc282853101020e6c1c2802506ca016200cc00b09360064044865505ea048c2f48551062e0a7431580ab043a05b402985670186071440f40198016192c1f483070936156432a863305ea12340dd81230bca17a42c2855103f204ec0b1828b053618dc122884308e611dc00c400b8936192c1f48137003a02ac185812d01b200cc1ea8027001603cc078804501b6007c01e8245077602dc1b5806f02cd00f62af830f051e167432a401f80ee02da005c30f0a0a189430c86230016001404a81330bc20a2c23f828d0b6618541748245098211bc0a1806b003d009e019830b0156192c1f4849b04a6189417a81230bd2154418b828b002a0ba4118854500b6019c01e40158156094c06c86150532182c10e816d00a6159c06181c50029007609b80270292126c303814d029e050411b864b07d205340dd8655091a16542bd85c5048a11bc1168357095600740c48417029615bc2b48134829f18dc146863a829b155c09d4149826e181c09fc13f02830f04343413f8a320fac12980a10376094432a413b862e213417a8690826f1564040886d07f2192c1f4813701e214c41dd8385073615242658287004904de18683f907d2141402c83650a620e14012839a804f126c013831c8203126c080851907d604da080c62502020fb415d40278c96009c32583e9027e04ea072c0ef01c904ee24d813a827b0db41b7833d06ce003209dc6070c6618dc1798469114a123c31d80a110ca0a342c28314807b130411880190079040630781010c4904de32a81010c650356051807501aa049a064c07505560322099c2f50b0d04c607e82930085004e0df821b006604e418580ab01e203cc098801301b504a6184858c823f0c24421887b023e14ba06dc075043a02d206ac0d501b60032032c84d0b3216042c48064823b160445280a110c900e61d7803880a70874029411b8bc6153c408411983860032069c22f01a503b607684c91021045e08e811a820b0fe4186850f10da229428382e502520414047811681a70bdc069404d89f60132069c297023100de17280d2804702ac10f830105c606fc2598329006e04c440e881b004606440f541318156083c019412b828a074a092c1450fc100f601e84cc82430ab410e816d00f20e42081c2e3044a040a08fc44f08d50476162815c81fb0a4c07e40cd837e033201ec305007901961868064800305fc00040e185ae213202dc4c100b60e24070401188f211d4008411982ca09b2013c5310a920e6c1c284cb004d045624788648223206404d410d83ae0774168410b88e219ca031c5d70a02164c42583c700c5042629b803e820f124406e410185ea0c6c1fe403987e60c04172853f023e00e207ec5890b020bc40b281f681cb0c2426c852e810314c404040dd8376024a067c0a70491033610b8052819303d412981270146029c00b401b8066006a059c0b303860242061c0ab042102762e285c70bba175c28e40978c6a180c0668640808b011404e402b808a00aa014c0450051009e0228026804b01140124019808a006200bc045002d004e022801280230114008400d808a0032049c2fb0b9d022e17383ce810b0cd43f787e502fa1ef203fc157003d002613e827905a10016004800501f90056225801480e70a44137406787d20dda016c5350059019617b84ba80c70b6c11d40598a1e032202bc2f703e5015616f847a80a30c0c29b8214807b0a8c01e4045808a17ba027c50303761234134404d89d60e6a025c2af0645012629d83e3021901161de85ea808716644264001882e22c40b585bf00020d52020c073029a06ba01ec16d108500e618083f30a1e15d41e9850505ca075429f8319064a07fc08b403587e60f82019c30b015604aa018c3f10a720c0c295402f85c2079a016c4d30765007e00f81408057007c2934029803e1252013c01f0815009600f838c8047007c1504019803e102200bc01f01b9004e00f80968023007c206400d803e0042003c00700321164013800307ae0b24098800d036606c405885fa801b009c00c8007005e189a003c007008200640218106800f010401382c9059a001c02581990072179c08e8546800f009c00380410026006441884ef00060b341618257004a19fc28386990346008c02a800d02f221642488016801b000c00687570e4a1de43bd86f500660a7a006c0310006219c2df856d001a1aec360852d0d710036248804304e21d72003c013004e000c16182cd02e2001c2778258800f011400980270032010400684ef106200c400183db07ae0f441ec802d000e1c84391887f031a1aea003c3d7059200b42878177006200d40158029087200f4360875f0ec2062c14f85bf0b7a010c003875c807b00c411f818d0d9900d630980350eae1b0401e8754806b062408986c504161b0a016c4590006172438a870d0e2600b4105400d85920b3401a83950682100c0228841001a030c41784e70509) (ReplayFast.packedGroup 6 0x284004801300220b6431980bd000a01c403c80190c5621b4075802b026218ea009c0670009002600480650112003405580110026005406680198c0e00c4315401585b21954303863b052a065a004c001001218fa006c0010c7d00260448655006603ac06c83eb0112001409680110002002c2a182f508e20b7c249848b0b3a17842f1809d09560a2c2eb854f08b2212c28884b5078a0f7c27f84c707720e8435b40018016194c004802304be005423881c9000a0c040058655003600040208633004202ac019863701ee0484006862b003201da000c3ef08e20b7c0dd82fb01a2007404e85e10bca01e425585b30b0a18ac02a81f902560002011c009004e0024002821f025a00cc01786550c6e193c31d80730c96181c078800c802b002400a80270046019200ac10300c9002629b810900120ec40308065011218cc00888a50142042400a82f70c75005623882df0376045431b85830bae117c00a4027804e001418086550c6618ec1f780d10bca1614016807500c900b616f847100ae007403c862a804f00141d8865500ca18cc31d83ef05be11c4068801d0bca01e42c280570c55003e1dc8004800700d4452802d00120b9c053830d10da009c10d8003062601f411981c08007086c01a802d0012088c1fc88a5014e0c34051800305ce00f4315805d08ce0144007803b115a13e427682c0801f01340074035805a009c3038225044600b4315800b0ca618fc018c29d05b2018a016c3bd0009000e03f8002804f0f04002402185c2012a00dc48b0ca9001e2a187f6800b1914002863d0036001c322802110c6181200dc645000e00b431c80ff0c8a01ac003886d07e60c34287850700f60a5429a8517062601f423680c700bd001e324864500d61234003801b01d6008401880270c2e0ebc1db86210c3e148c26483ed023500c603d853b075e03041db8037012e101c3e540278062009c324864500d60bcc33884cf004e001c01a4031804e001c01a8645004e1924035848d000e01ec31c80310c8e04cc1d78642806314ec0a384f507cd001e0138649000e1914183880b0142039c035849307de17a408382510aa206e415c884d00ca180c045829b0c69009e32280050c79006e322800507e604bc00d8307076e00e4358869f00621ab43578027077e186a01cc64500420124323864907e604bc18382ef092617a42a883170c0600d614a863880630ebc3224021877e191200fc47105be0bc414a815e800b0ebc1e980a70aea01ec0108539057e00c406283130896162c20283bd007e01a40ad8463077e00fc00f851f00d200140418035009a021a01ac31f001e189a010c3bd00f60f4c050803900d6150401a83b10042192424683ed01ba0192010c481080e0084328810b100901ae03d83bd0c61019631783bd0c59017e03282d305a1011e02183bb0c0d010e16f851107be1932020c633043e17f2014c63f00d60efc004800b011211a443688a5083a119c07580a1014600a4023869d0d1e12c435482d5091e010c2c080fd10ca19ac33c82b50081011e035886d01e20fe4186850f077e0024023869b008a019c34b404790da022445280a30052028423484670012017c026841d077601041478047084207ea02fc86d011222940788469061a141c00582ed00be1092035c3bf0016150c00480810016004c01980ab00d603c407980b5008a0bac24087f48103158c2b240778902049203ac2e3044a13ec191406f87f204a2011c103004501b61f2813c8007000c08640538272014a00dc86d00350076246801c80bf03bc02f400d80da0032035c03301e603c406c83d5027202ac185806f00ea00a4059806a80db070c052836701320242006c00d017602f40548044805f0abc017406b82320af2033c0770179017615384d3023d0166053838a80a70c1c1188253054a03d40b980cf01a9009607b80ca803f141c186854907362294029886c801318dc00f8009044e087c112800b0c5e194c319862b0caa0514068857d00a9007e0048227043e192c112800b00a20164452862b0a6e15240468017004a021200bc5c308062082004c0090c7d005616e85010a19002631b80090023002c32940098c960054111809f00120a2c14c829b051e182c129851901ea028c05380b1079a0f54093801702ea0dac1e082468013005410d864b00120bcc319400985aa011c18b85990b12002418b859900ba018a004c06310da03ac02883f9061a141c111821b0c6618ac32683e501a618ec07c80f701ca007c00881e303b2078422282d1001209cc007405d8446086c43680eb0c0e11a445280a10c6618ac07e863a802b017410e806705360054147406781120b54031c1970ca90176031822900ba0a3414d831100ce18343368469019214642b1867b0cee0fac088852080cf0a6c146863b0c0e11a409f405d8c5e0b5431982f3109a01742cd406380c60a6414d8067043a02ac25e828e80cf18bc14d806705e60cac11c859a80cf165c30784690201018e15b859b0bae026c32683b90c89017623881bb00c5016e031859a80b321b4186850706420c7c452839b0a92014e047827a80a302c4452400d80e201b40064027804e0174291403d815e229201bc00501bd002e00580e90c95009e1f680ec804b0f242d3401f808a04f200cc485021e02d2005c00b041a0064005801f055e))) (q (ReplayFast.packedGroup 3 0x28408a85830bae00141dc80428003000c032801500a6181c000801108e2004c17982d900de121c0038511023a1752003c00b00de016400a8009000600441ef864b0c9a0094022801700d9000600c83c3002211c400982d900060024000800b000e0014114865500f2007200cc00b0002150c008847100260bcc16c8009000605640af8113000a001c2b18407045201e43e04013801218ca007c0190022004c07d863b003e0f7c007864c80330ed430340158022004c00080090052181c31f84710c6618dc14d82f30376016c070401380060192003c563000d000e32580030019001e20380068007000c04f80b90146) (q (ReplayFast.packedGroup 1 0x42fe4003800a17ea000c00d0022000c009800100ca11c400782d90c9e18ec00386550266013c14a85d5008d001e008800300260bcc0328471114a) (ReplayFast.packedGroup 0 0x41de80028003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14330 : (runProg 6 (evenMask 217) (s14330,get4 s14330 0) p14330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h56 h64 h78 h79 h80 h103 h108 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u38 := (R u56 (R u40 (R u39 Z2033 39) 40) 56)
  have u36 := (R u56 (R u40 (R u39 Z2036 39) 40) 56)
  have u48 := (R u56 (R u40 (R u39 Z2038 39) 40) 56)
  have u8 := (R u56 (R u40 (R u39 Z2040 39) 40) 56)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s14330 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7835,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1179,(R u49 Z2505 49),(R (R Z4839 u8 8) u36 36)⟩,⟨Z190,Z1407,(R Z2784 u120 120),(R Z5516 u48 48)⟩,⟨Z566,(R u93 (R u79 Z1582 79) 93),(R u45 (R u29 Z3115 29) 45),Z6228⟩,⟨Z997,(R u45 Z2084 45),Z3536,Z6660⟩⟩,⟨⟨(R u1 Z43 1),Z1238,(R u113 Z2549 113),(R Z5015 u36 36)⟩,⟨Z300,(R Z1439 u60 60),(R Z2839 u103 103),(R Z5658 u48 48)⟩,⟨(R u108 Z606 108),Z1650,(R Z3235 u64 64),Z6360⟩,⟨Z1028,(R Z2212 u44 44),Z3632,(R Z6779 u80 80)⟩⟩,⟨⟨(R u1 Z92 1),Z1323,(R u49 Z2591 49),(R (R (R Z5150 u14 14) u36 36) u78 78)⟩,⟨(R u1 Z408 1),(R u93 Z1486 93),(R u124 Z2985 124),Z5988⟩,⟨(R u113 (R u65 Z876 65) 113),Z1762,(R u124 Z3309 124),(R Z6448 u64 64)⟩,⟨(R u93 Z1077 93),(R u124 (R u108 Z2288 108) 124),Z3799,(R Z6880 u64 64)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z1362,(R u124 Z2674 124),(R (R Z5373 u36 36) u38 38)⟩,⟨(R Z507 u78 78),(R u93 Z1527 93),(R u124 (R u108 Z3081 108) 124),(R Z6124 u24 24)⟩,⟨Z934,(R u108 Z1864 108),Z3375,Z6528⟩,⟨Z1134,(R u109 Z2357 109),Z3882,(R Z7507 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7848 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1190,(R u113 Z2512 113),(R Z4942 u36 36)⟩,⟨(R u1 Z195 1),Z1411,(R u56 Z2789 56),(R Z5550 u36 36)⟩,⟨Z571,(R u93 Z1592 93),(R u109 (R u93 Z3150 93) 109),Z6276⟩,⟨Z1004,Z2146,Z3572,Z6676⟩⟩,⟨⟨(R u65 Z63 65),(R Z1249 u120 120),(R u113 Z2553 113),(R (R (R Z5079 u14 14) u38 38) u78 78)⟩,⟨Z332,(R u124 Z1446 124),(R u56 (R u40 Z2852 40) 56),(R Z5700 u48 48)⟩,⟨(R u79 Z767 79),(R Z1657 u80 80),Z3254,Z6388⟩,⟨Z1032,Z2235,Z3641,(R Z6794 u24 24)⟩⟩,⟨⟨(R u65 Z116 65),Z1342,(R u113 Z2605 113),(R (R (R Z5156 u14 14) u36 36) u78 78)⟩,⟨(R u65 Z447 65),(R u93 Z1492 93),Z3018,Z6012⟩,⟨Z906,(R Z1813 u103 103),Z3320,(R Z6472 u24 24)⟩,⟨Z1095,(R u45 Z2305 45),Z3830,Z7285⟩⟩,⟨⟨Z172,Z1375,(R u113 Z2714 113),(R Z5398 u48 48)⟩,⟨(R Z511 u78 78),(R u93 Z1533 93),(R u124 (R u108 Z3086 108) 124),Z6156⟩,⟨Z959,(R Z1971 u104 104),Z3471,Z6552⟩,⟨Z1140,(R u109 Z2363 109),Z3886,(R Z7567 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1197,(R u49 Z2523 49),Z4979⟩,⟨(R Z244 u77 77),Z1416,(R u39 Z2807 39),(R Z5580 u48 48)⟩,⟨Z579,Z1612,(R Z3182 u64 64),(R Z6308 u80 80)⟩,⟨Z1017,Z2171,Z3589,Z6684⟩⟩,⟨⟨(R u65 Z67 65),(R u93 Z1281 93),(R u113 Z2557 113),(R (R (R Z5105 u14 14) u36 36) u78 78)⟩,⟨Z385,(R u124 Z1457 124),(R u113 Z2934 113),(R Z5716 u36 36)⟩,⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R u113 (R u65 Z1695 65) 113),(R u124 Z3291 124),Z6408⟩,⟨Z1037,(R u124 (R u108 Z2276 108) 124),Z3719,(R Z6806 u24 24)⟩⟩,⟨⟨(R u65 Z126 65),Z1350,(R u113 Z2615 113),(R (R Z5181 u14 14) u78 78)⟩,⟨Z483,(R u93 (R Z1499 u77 77) 93),(R u124 Z3031 124),(R Z6028 u64 64)⟩,⟨Z923,(R u108 Z1846 108),Z3339,(R Z6488 u24 24)⟩,⟨(R Z1116 u24 24),(R u109 Z2316 109),Z3866,(R Z7405 u80 80)⟩⟩,⟨⟨Z180,Z1388,(R u56 Z2749 56),(R Z5471 u36 36)⟩,⟨(R u79 Z539 79),(R u29 Z1554 29),(R u124 Z3091 124),(R Z6188 u24 24)⟩,⟨Z984,Z1975,Z3495,(R Z6568 u64 64)⟩,⟨Z1160,(R u109 Z2411 109),(R (R (R Z4172 u14 14) u48 48) u78 78),Z7625⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1229,(R u49 Z2528 49),(R Z4997 u48 48)⟩,⟨Z277,Z1424,(R Z2835 u120 120),(R Z5616 u36 36)⟩,⟨(R u108 Z595 108),(R (R Z1630 u24 24) u64 64),Z3208,(R Z6336 u80 80)⟩,⟨Z1021,Z2180,Z3614,(R Z6700 u64 64)⟩⟩,⟨⟨Z88,Z1309,(R u49 Z2578 49),(R (R (R Z5128 u14 14) u36 36) u78 78)⟩,⟨(R (R Z403 u80 80) u104 104),(R u29 Z1470 29),Z2965,Z5964⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z1735 u36 36) u38 38),Z3300,Z6432⟩,⟨Z1042,(R u124 (R u108 Z2282 108) 124),Z3763,(R Z6823 u24 24)⟩⟩,⟨⟨(R u65 Z130 65),Z1355,Z2628,(R Z5347 u48 48)⟩,⟨Z495,(R u29 Z1504 29),Z3038,Z6088⟩,⟨Z930,(R u108 Z1853 108),Z3355,Z6512⟩,⟨Z1125,(R u109 Z2323 109),Z3875,Z7490⟩⟩,⟨⟨Z186,Z1400,Z2779,(R Z5501 u48 48)⟩,⟨(R u79 Z555 79),(R u29 Z1566 29),(R u124 Z3096 124),Z6216⟩,⟨Z989,(R u40 (R u39 Z1983 39) 40),Z3505,Z6592⟩,⟨(R Z1170 u24 24),(R u109 (R u79 Z2424 79) 109),(R (R (R Z4752 u8 8) u14 14) u78 78),Z7725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z7844,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1180,(R u113 Z2506 113),(R (R (R Z4911 u14 14) u36 36) u78 78)⟩,⟨Z191,Z1408,Z2785,(R Z5523 u38 38)⟩,⟨Z567,(R u93 Z1583 93),(R u45 (R u29 Z3121 29) 45),(R Z6232 u64 64)⟩,⟨Z998,(R u109 Z2116 109),Z3538,Z6664⟩⟩,⟨⟨(R u1 Z44 1),Z1239,(R u113 Z2550 113),(R Z5042 u48 48)⟩,⟨(R u79 Z328 79),Z1441,(R u56 Z2841 56),(R Z5666 u36 36)⟩,⟨(R u108 Z607 108),(R Z1653 u80 80),Z3237,Z6364⟩,⟨Z1029,(R u108 Z2223 108),Z3633,(R Z6782 u80 80)⟩⟩,⟨⟨(R u1 Z102 1),Z1327,(R u113 Z2602 113),(R (R (R Z5151 u14 14) u36 36) u78 78)⟩,⟨(R u65 Z434 65),(R u93 Z1488 93),Z2989,Z5992⟩,⟨Z883,Z1763,(R Z3314 u120 120),(R Z6452 u24 24)⟩,⟨(R u93 Z1082 93),(R u45 Z2297 45),Z3823,Z7029⟩⟩,⟨⟨(R Z165 u36 36),Z1368,(R Z2677 u120 120),(R Z5375 u36 36)⟩,⟨(R Z508 u78 78),(R u93 Z1528 93),(R u124 Z3082 124),Z6132⟩,⟨Z936,(R Z1867 u104 104),Z3413,(R Z6532 u64 64)⟩,⟨Z1136,(R u109 Z2358 109),Z3883,Z7516⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1193,(R u113 Z2515 113),(R Z4947 u48 48)⟩,⟨(R u65 Z221 65),Z1413,(R u56 (R u39 Z2795 39) 56),(R Z5567 u48 48)⟩,⟨Z573,(R u93 (R u79 Z1593 79) 93),(R u109 (R u93 Z3151 93) 109),(R Z6292 u64 64)⟩,⟨Z1005,Z2155,Z3575,Z6680⟩⟩,⟨⟨(R u65 Z64 65),(R Z1251 u120 120),(R u113 Z2554 113),(R (R (R Z5083 u14 14) u48 48) u78 78)⟩,⟨(R u79 Z334 79),Z1447,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z5701 u48 48)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z1658 u80 80),Z3260,Z6392⟩,⟨Z1033,Z2241,Z3642,Z6795⟩⟩,⟨⟨(R u65 Z117 65),Z1344,(R u113 Z2612 113),(R (R (R (R Z5160 u14 14) u38 38) u48 48) u78 78)⟩,⟨(R Z455 u77 77),(R u93 Z1493 93),(R u124 Z3026 124),Z6016⟩,⟨Z907,(R Z1814 u103 103),Z3326,(R Z6476 u24 24)⟩,⟨Z1101,(R u45 Z2312 45),Z3848,(R Z7289 u64 64)⟩⟩,⟨⟨Z173,Z1380,(R u113 Z2719 113),(R Z5410 u48 48)⟩,⟨Z512,(R u93 Z1535 93),(R u124 (R u108 Z3088 108) 124),(R Z6168 u64 64)⟩,⟨Z960,(R Z1972 u104 104),Z3488,Z6556⟩,⟨Z1143,Z2382,(R (R (R Z4150 u14 14) u36 36) u78 78),(R Z7572 u24 24)⟩⟩⟩,⟨⟨⟨Z35,Z1198,(R u49 Z2524 49),(R Z4981 u36 36)⟩,⟨Z247,Z1418,Z2828,(R Z5593 u48 48)⟩,⟨Z582,Z1618,Z3205,(R Z6312 u80 80)⟩,⟨Z1018,(R u108 Z2176 108),Z3591,(R Z6688 u64 64)⟩⟩,⟨⟨(R u65 Z69 65),(R u93 Z1286 93),(R u113 Z2558 113),(R (R (R Z5110 u14 14) u48 48) u78 78)⟩,⟨Z391,(R u124 Z1458 124),Z2942,(R Z5788 u36 36)⟩,⟨(R u79 (R Z776 u77 77) 79),(R u113 (R u65 Z1701 65) 113),Z3294,Z6412⟩,⟨Z1039,(R u108 Z2277 108),Z3722,Z6807⟩⟩,⟨⟨(R u65 Z127 65),Z1351,(R u113 Z2616 113),(R (R (R Z5185 u14 14) u48 48) u78 78)⟩,⟨(R Z485 u14 14),Z1500,(R u124 Z3032 124),Z6036⟩,⟨Z924,Z1847,Z3351,(R (R Z6492 u24 24) u64 64)⟩,⟨(R Z1117 u24 24),(R u109 Z2318 109),Z3868,(R Z7438 u80 80)⟩⟩,⟨⟨Z181,Z1389,Z2768,(R Z5475 u38 38)⟩,⟨(R u79 Z543 79),(R u29 Z1555 29),(R u124 (R u108 Z3092 108) 124),Z6192⟩,⟨Z985,(R Z1976 u104 104),Z3496,Z6580⟩,⟨Z1165,(R u109 (R u79 Z2412 79) 109),(R Z4274 u36 36),(R Z7680 u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1230,(R u49 Z2530 49),(R Z5002 u36 36)⟩,⟨Z285,Z1425,(R (R Z2836 u103 103) u120 120),(R (R Z5620 u38 38) u48 48)⟩,⟨Z599,(R (R Z1631 u24 24) u64 64),Z3209,(R Z6340 u80 80)⟩,⟨Z1022,Z2182,Z3615,Z6704⟩⟩,⟨⟨(R u1 Z89 1),Z1316,(R u49 Z2579 49),(R (R (R Z5133 u14 14) u48 48) u78 78)⟩,⟨(R (R Z404 u80 80) u104 104),(R u29 Z1477 29),(R Z2970 u60 60),Z5976⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z1736 u36 36),(R u124 Z3302 124),Z6436⟩,⟨(R u29 Z1044 29),(R u124 (R u108 Z2284 108) 124),Z3765,Z6833⟩⟩,⟨⟨Z141,Z1356,(R (R Z2652 u36 36) u60 60),(R Z5353 u36 36)⟩,⟨Z499,(R u29 Z1505 29),Z3051,(R Z6100 u64 64)⟩,⟨Z931,Z1854,Z3357,Z6516⟩,⟨Z1127,(R u109 Z2325 109),Z3876,Z7495⟩⟩,⟨⟨Z187,Z1402,Z2780,(R Z5502 u48 48)⟩,⟨(R u79 Z557 79),(R u29 Z1568 29),(R u124 (R u108 Z3097 108) 124),Z6217⟩,⟨Z991,(R u40 (R u39 Z1984 39) 40),Z3527,Z6596⟩,⟨(R Z1172 u24 24),(R (R Z2485 u80 80) u104 104),(R (R (R (R Z4758 u8 8) u14 14) u36 36) u78 78),(R Z7729 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7845 u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1181,(R u113 Z2507 113),(R (R (R Z4912 u14 14) u38 38) u78 78)⟩,⟨Z192,Z1409,(R Z2786 u120 120),(R Z5527 u48 48)⟩,⟨Z568,(R u93 Z1590 93),(R u109 (R u93 Z3141 93) 109),(R Z6248 u24 24)⟩,⟨Z999,Z2133,Z3540,Z6668⟩⟩,⟨⟨(R u1 Z45 1),Z1241,(R u113 Z2551 113),(R Z5050 u48 48)⟩,⟨Z329,Z1442,(R u56 (R u40 Z2843 40) 56),(R Z5679 u38 38)⟩,⟨(R u108 Z611 108),(R Z1655 u80 80),Z3245,Z6368⟩,⟨Z1030,(R u108 Z2224 108),Z3635,(R Z6787 u80 80)⟩⟩,⟨⟨(R u1 Z104 1),Z1335,(R u113 Z2603 113),(R (R (R (R Z5152 u14 14) u36 36) u48 48) u78 78)⟩,⟨(R u65 Z440 65),(R u93 Z1489 93),Z2997,Z5996⟩,⟨Z894,Z1765,Z3318,(R Z6456 u24 24)⟩,⟨(R u93 Z1083 93),(R u45 Z2298 45),Z3826,(R Z7107 u24 24)⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z1369,(R u49 Z2682 49),(R Z5376 u36 36)⟩,⟨Z509,(R u93 Z1530 93),(R u124 Z3083 124),Z6148⟩,⟨Z941,(R u109 Z1905 109),Z3418,Z6536⟩,⟨Z1137,(R u109 Z2360 109),Z3884,(R Z7521 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1194,(R u113 Z2521 113),(R Z4961 u48 48)⟩,⟨(R u65 Z226 65),Z1414,(R u56 Z2796 56),Z5576⟩,⟨Z576,(R u93 (R u79 Z1595 79) 93),(R Z3180 u64 64),(R Z6296 u80 80)⟩,⟨Z1009,Z2156,Z3581,Z6681⟩⟩,⟨⟨(R u65 Z65 65),(R Z1252 u120 120),(R u113 Z2555 113),(R (R (R Z5092 u14 14) u36 36) u78 78)⟩,⟨(R Z349 u103 103),(R u124 Z1448 124),(R u49 Z2895 49),(R Z5710 u36 36)⟩,⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R u49 (R u1 Z1669 1) 49),Z3261,(R Z6400 u64 64)⟩,⟨Z1034,(R u124 (R u108 Z2271 108) 124),Z3649,Z6800⟩⟩,⟨⟨(R u65 Z118 65),Z1347,(R u113 Z2613 113),(R (R (R Z5173 u14 14) u48 48) u78 78)⟩,⟨Z475,(R u93 Z1495 93),(R u124 Z3029 124),Z6020⟩,⟨Z921,Z1815,Z3328,(R Z6480 u24 24)⟩,⟨Z1112,(R u109 Z2313 109),Z3854,Z7390⟩⟩,⟨⟨Z174,Z1381,(R u113 Z2720 113),(R Z5449 u48 48)⟩,⟨Z522,(R Z1552 u78 78),(R u124 Z3089 124),Z6180⟩,⟨Z967,(R Z1973 u104 104),Z3489,Z6560⟩,⟨Z1146,(R u45 Z2394 45),(R (R (R Z4152 u14 14) u36 36) u78 78),Z7582⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1199,(R u49 Z2525 49),(R Z4986 u48 48)⟩,⟨(R (R Z268 u8 8) u14 14),Z1419,Z2831,(R Z5603 u48 48)⟩,⟨Z593,(R Z1627 u24 24),Z3206,(R Z6316 u80 80)⟩,⟨Z1019,(R u108 Z2177 108),Z3594,Z6692⟩⟩,⟨⟨(R u65 Z70 65),Z1304,Z2575,(R (R (R Z5117 u14 14) u36 36) u78 78)⟩,⟨(R Z400 u80 80),(R u124 Z1459 124),Z2946,(R (R Z5809 u38 38) u48 48)⟩,⟨(R (R (R (R Z799 u8 8) u14 14) u15 15) u48 48),(R u113 (R u65 Z1705 65) 113),(R u124 Z3296 124),Z6416⟩,⟨Z1040,(R u124 (R u108 Z2278 108) 124),Z3741,Z6812⟩⟩,⟨⟨(R u65 Z128 65),Z1353,(R u113 Z2617 113),(R (R (R Z5186 u14 14) u48 48) u78 78)⟩,⟨Z488,(R u29 Z1501 29),(R u124 Z3034 124),(R Z6056 u24 24)⟩,⟨Z925,Z1848,Z3352,Z6496⟩,⟨(R Z1119 u24 24),(R u109 Z2319 109),Z3873,(R Z7481 u80 80)⟩⟩,⟨⟨Z184,Z1391,Z2770,(R (R Z5476 u38 38) u48 48)⟩,⟨(R u79 Z544 79),(R u29 Z1557 29),(R u124 (R u108 Z3094 108) 124),Z6200⟩,⟨Z986,(R u40 (R u39 Z1978 39) 40),Z3498,Z6584⟩,⟨Z1167,(R u109 Z2420 109),(R Z4276 u36 36),(R (R Z7681 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1233,(R u49 Z2531 49),(R Z5007 u48 48)⟩,⟨Z286,Z1430,(R (R Z2837 u103 103) u120 120),(R Z5645 u48 48)⟩,⟨(R u108 Z600 108),(R (R Z1632 u24 24) u64 64),(R Z3233 u64 64),(R (R Z6348 u64 64) u80 80)⟩,⟨Z1026,Z2189,Z3617,(R Z6708 u64 64)⟩⟩,⟨⟨(R u1 Z90 1),Z1321,(R u49 Z2588 49),(R (R (R Z5138 u14 14) u36 36) u78 78)⟩,⟨(R (R Z405 u80 80) u104 104),(R u29 Z1483 29),(R u124 Z2983 124),Z5980⟩,⟨(R u113 (R u65 Z872 65) 113),Z1756,(R u124 Z3303 124),Z6440⟩,⟨(R u29 Z1056 29),(R u124 (R u108 Z2285 108) 124),Z3793,(R Z6838 u64 64)⟩⟩,⟨⟨(R Z162 u8 8),Z1358,(R u124 Z2663 124),(R Z5358 u48 48)⟩,⟨Z500,(R u29 Z1507 29),(R u124 Z3079 124),Z6104⟩,⟨Z932,(R u108 Z1858 108),Z3359,Z6520⟩,⟨Z1132,(R u109 (R Z2328 u77 77) 109),Z3880,(R Z7500 u64 64)⟩⟩,⟨⟨Z188,Z1403,(R Z2781 u120 120),Z5508⟩,⟨Z562,(R u93 Z1580 93),(R u124 (R u108 Z3098 108) 124),Z6220⟩,⟨Z992,(R u40 (R u39 Z1987 39) 40),Z3528,(R Z6600 u64 64)⟩,⟨Z1175,(R u49 Z2490 49),(R (R (R (R Z4763 u8 8) u14 14) u48 48) u78 78),Z7761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z7846,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1184,(R u113 Z2511 113),(R (R (R Z4916 u14 14) u48 48) u78 78)⟩,⟨Z193,Z1410,Z2787,(R (R Z5546 u36 36) u48 48)⟩,⟨Z570,(R u93 (R u79 Z1591 79) 93),(R u109 (R u93 Z3147 93) 109),Z6272⟩,⟨Z1003,Z2136,Z3543,(R Z6672 u64 64)⟩⟩,⟨⟨(R u65 Z62 65),Z1244,(R u113 Z2552 113),(R (R (R Z5078 u14 14) u36 36) u78 78)⟩,⟨(R u79 Z331 79),(R u124 Z1443 124),(R u56 (R u40 Z2846 40) 56),(R Z5688 u48 48)⟩,⟨(R Z612 u80 80),(R Z1656 u80 80),Z3246,Z6380⟩,⟨Z1031,(R u108 Z2225 108),Z3639,Z6793⟩⟩,⟨⟨(R u65 Z115 65),Z1341,(R u113 Z2604 113),(R (R (R Z5155 u14 14) u36 36) u78 78)⟩,⟨(R u65 Z446 65),(R u93 Z1490 93),Z2999,Z6008⟩,⟨Z904,(R Z1789 u36 36),Z3319,(R Z6460 u24 24)⟩,⟨Z1091,(R u45 Z2301 45),Z3827,Z7165⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z1370,(R u113 Z2708 113),(R Z5380 u36 36)⟩,⟨(R Z510 u78 78),(R u93 Z1531 93),(R u124 (R u108 Z3084 108) 124),Z6152⟩,⟨Z957,(R u109 Z1906 109),Z3422,Z6548⟩,⟨Z1138,(R u109 Z2361 109),Z3885,Z7559⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1195,Z2522,(R Z4974 u48 48)⟩,⟨(R u65 Z232 65),Z1415,(R u56 (R u39 Z2797 39) 56),(R Z5579 u48 48)⟩,⟨Z577,Z1606,(R Z3181 u64 64),(R (R Z6304 u24 24) u80 80)⟩,⟨Z1016,(R Z2159 u44 44),Z3585,Z6683⟩⟩,⟨⟨(R u65 Z66 65),(R u29 Z1255 29),(R u113 Z2556 113),(R (R (R Z5097 u14 14) u48 48) u78 78)⟩,⟨Z382,(R u124 Z1452 124),(R u113 Z2933 113),(R Z5711 u36 36)⟩,⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R u49 (R u1 Z1675 1) 49),Z3263,(R Z6404 u24 24)⟩,⟨Z1036,(R u124 (R u108 Z2274 108) 124),Z3710,(R Z6805 u64 64)⟩⟩,⟨⟨(R u65 Z125 65),Z1348,(R u113 Z2614 113),(R (R (R Z5178 u14 14) u48 48) u78 78)⟩,⟨(R Z480 u14 14),(R u93 Z1497 93),(R u124 Z3030 124),Z6024⟩,⟨Z922,(R Z1817 u103 103),Z3333,(R Z6484 u24 24)⟩,⟨Z1114,(R u109 Z2315 109),Z3861,(R Z7400 u80 80)⟩⟩,⟨⟨Z178,Z1383,Z2734,(R (R Z5464 u36 36) u38 38)⟩,⟨(R Z533 u15 15),Z1553,(R u124 (R u108 Z3090 108) 124),Z6184⟩,⟨Z983,(R Z1974 u104 104),Z3491,Z6564⟩,⟨Z1148,(R u45 (R u39 Z2396 39) 45),(R (R (R Z4170 u14 14) u48 48) u78 78),(R Z7587 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1228,(R u49 Z2526 49),(R Z4992 u36 36)⟩,⟨Z276,Z1421,(R (R Z2834 u103 103) u120 120),(R (R Z5612 u36 36) u48 48)⟩,⟨Z594,(R (R Z1628 u24 24) u64 64),Z3207,(R Z6328 u80 80)⟩,⟨Z1020,(R u108 Z2178 108),Z3613,Z6696⟩⟩,⟨⟨(R u65 Z71 65),Z1307,(R u49 Z2577 49),(R (R (R Z5122 u14 14) u48 48) u78 78)⟩,⟨(R (R Z401 u80 80) u104 104),(R u29 Z1468 29),Z2956,(R Z5838 u48 48)⟩,⟨(R u49 (R u1 Z840 1) 49),Z1712,(R u124 Z3297 124),Z6428⟩,⟨Z1041,(R u124 (R u108 Z2280 108) 124),Z3756,(R Z6817 u64 64)⟩⟩,⟨⟨(R u65 Z129 65),Z1354,Z2626,(R Z5342 u36 36)⟩,⟨Z489,(R u29 Z1502 29),(R u124 Z3035 124),Z6080⟩,⟨Z926,(R u108 Z1852 108),Z3353,Z6500⟩,⟨Z1122,(R u109 Z2320 109),Z3874,(R Z7489 u24 24)⟩⟩,⟨⟨Z185,Z1396,Z2777,(R Z5489 u48 48)⟩,⟨(R u79 Z550 79),(R u29 Z1564 29),(R u124 (R u108 Z3095 108) 124),Z6212⟩,⟨Z988,(R u40 (R u39 Z1982 39) 40),Z3500,Z6588⟩,⟨(R Z1169 u24 24),(R u109 (R u79 Z2421 79) 109),(R Z4476 u36 36),(R (R Z7684 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1235,(R u49 Z2532 49),(R Z5014 u36 36)⟩,⟨Z289,(R Z1437 u60 60),(R (R Z2838 u103 103) u120 120),(R Z5653 u36 36)⟩,⟨(R u108 Z601 108),Z1643,(R Z3234 u64 64),Z6352⟩,⟨Z1027,Z2209,Z3619,(R Z6712 u64 64)⟩⟩,⟨⟨(R u1 Z91 1),Z1322,(R u49 Z2590 49),(R (R (R Z5143 u14 14) u48 48) u78 78)⟩,⟨Z406,(R u93 Z1484 93),(R u124 Z2984 124),(R Z5984 u24 24)⟩,⟨(R u113 (R u65 Z875 65) 113),Z1761,Z3306,Z6444⟩,⟨(R u93 Z1070 93),(R u124 (R u108 Z2287 108) 124),Z3794,Z6876⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z1360,(R u124 Z2669 124),(R Z5368 u48 48)⟩,⟨(R Z506 u78 78),(R u29 Z1509 29),(R u124 Z3080 124),Z6120⟩,⟨Z933,(R u108 Z1859 108),Z3373,Z6524⟩,⟨Z1133,(R u45 Z2335 45),Z3881,(R Z7506 u24 24)⟩⟩,⟨⟨Z189,Z1406,(R Z2782 u120 120),(R Z5511 u36 36)⟩,⟨Z565,(R u93 Z1581 93),(R u124 Z3100 124),Z6224⟩,⟨Z993,(R u39 Z1996 39),Z3531,Z6656⟩,⟨Z1177,(R u49 Z2496 49),(R (R Z4790 u8 8) u38 38),Z7789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14330 ok14330)
