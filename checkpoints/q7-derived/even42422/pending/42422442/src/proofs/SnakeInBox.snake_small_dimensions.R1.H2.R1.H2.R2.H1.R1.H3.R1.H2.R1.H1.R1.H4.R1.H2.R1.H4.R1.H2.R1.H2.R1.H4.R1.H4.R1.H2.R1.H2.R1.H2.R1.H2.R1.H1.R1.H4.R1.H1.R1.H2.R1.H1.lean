import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s37416 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358772929) (lf 7305739405685070168100) (lf 57349)) (node (lf 88255274414894044026257412) (lf 1080973869248479299) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026932878448541828) (lf 7084360466799689891884) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 876645) (lf 140754334580840) (lf 876645) (lf 876645))) (node (node (lf 9739988966106397196292) (lf 3457327) (lf 7969885253729721565240) (lf 9739988966106397196292)) (node (lf 61027123585063) (lf 810727103401459728) (lf 61027123585063) (lf 61027123585063)) (node (lf 1679437) (lf 1135012667535818816) (lf 1679437) (lf 1679437)) (node (lf 7047274569) (lf 1153029265873731592) (lf 7047274569) (lf 7047274569))) (node (node (lf 1140973577) (lf 3375457) (lf 9002983994349209714758) (lf 1140973577)) (node (lf 134702322458773) (lf 8855446045267516456984) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 1130533258238197772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718443) (lf 8707836057283482812428) (lf 17114718443) (lf 17114718443))) (node (node (lf 1677910025) (lf 900803493189935128) (lf 1677910025) (lf 1677910025)) (node (lf 2056371) (lf 139650862661696) (lf 2056371) (lf 2056371)) (node (lf 761931) (lf 1062950677531951160) (lf 761931) (lf 761931)) (node (lf 135805189939383) (lf 1098959680724140052) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1335435) (lf 3326211) (lf 8560181053094384680996) (lf 1335435)) (node (lf 100617059360903) (lf 1144046255204073539) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 9372026947921477763116) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 140753998405750) (lf 1925283) (lf 1925283))) (node (node (lf 7379382255801213173892) (lf 3408193) (lf 9076843020541638803512) (lf 7379382255801213173892)) (node (lf 1581231) (lf 8265060158517142978576) (lf 1581231) (lf 1581231)) (node (lf 130305886871693) (lf 9372081008709192351820) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 8707836055084459556872) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 3359083) (lf 140751984590928) (lf 10134659219)) (node (lf 101717107859607) (lf 95669054717996) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 1130494775867523092) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419363565) (lf 7969732108252646506510) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 101715094462613) (lf 12215148598) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091061) (lf 16107044948) (lf 16980091061) (lf 16980091061)) (node (lf 1827019) (lf 1130537660042870852) (lf 1827019) (lf 1827019)) (node (lf 7047159865) (lf 8707601875600417259542) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 11074084997) (lf 3211535) (lf 9002983975657512042532) (lf 11074084997)) (node (lf 1908921) (lf 105562780467216) (lf 1908921) (lf 1908921)) (node (lf 57730333810761) (lf 8264961099116549947444) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443580645) (lf 6789077433839769534472) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217674757) (lf 3342663) (lf 972885277557784644) (lf 42334217674757)) (node (lf 1080969475363537040) (lf 109961363914776) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 130856783528134) (lf 1130504670667014152) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104127639757) (lf 8707538819708075819020) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 810731505810817156) (lf 3449251) (lf 1153049062452035672) (lf 810731505810817156)) (node (lf 3825655833) (lf 112161863598126) (lf 3825655833) (lf 3825655833)) (node (lf 9076770979996205891734) (lf 140747555692566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16309182643) (lf 6051207677487115059220) (lf 16309182643) (lf 16309182643))) (node (node (lf 253979) (lf 15033172003) (lf 253979) (lf 253979)) (node (lf 12819292335) (lf 963864884028997662) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 140750776918086) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347516) (lf 1153029266813255702) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 2617434119) (lf 3227941) (lf 972868784883367974) (lf 2617434119)) (node (lf 11068316684945203691532) (lf 963849490866094096) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906121) (lf 8265006136212335362102) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798663) (lf 7305739390291907379208) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603766799) (lf 3342673) (lf 1153049061109858372) (lf 25840603766799)) (node (lf 64324987412517) (lf 9297933715856727310360) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396644407632368042000) (lf 1130537656016338952) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9298240007367613317292) (lf 8707691942095406694412) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100615582834823) (lf 3441023) (lf 9076897092324469669996) (lf 100615582834823)) (node (lf 516157) (lf 139650057355316) (lf 516157) (lf 516157)) (node (lf 5973385241) (lf 140754334023716) (lf 5973385241) (lf 5973385241)) (node (lf 134706416615604) (lf 828743700665794580) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1297089471254298640) (lf 112155286855710) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 1630403) (lf 1144019866924613662) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 1130531064315183192) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 1153051257046138902) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 286739) (lf 141303419248833) (lf 8707691955289546227748) (lf 286739)) (node (lf 125906229502117) (lf 112155823800387) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664485213765386246) (lf 9297969755648862617644) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 106994141370981130044981282) (lf 1108015258624950299) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205143287027277830) (lf 3408183) (lf 972878680488017976) (lf 9740205143287027277830)) (node (lf 11142328850567594852366) (lf 7379517363785671557136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132727140421) (lf 9371954901322555981888) (lf 51132727140421) (lf 51132727140421)) (node (lf 13282160193960349040712) (lf 8707754990291166740488) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 44531361882121) (lf 3490145) (lf 9003056051943247773766) (lf 44531361882121)) (node (lf 9002839869819446395028) (lf 11677319198) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1130504671069667342) (lf 1761367) (lf 1761367)) (node (lf 17114718383) (lf 1153051256375050252) (lf 17114718383) (lf 17114718383))) (node (node (lf 48929945346057) (lf 1144003925751349272) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150015983770) (lf 123158724870216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1007711) (lf 1130537659237564472) (lf 1007711) (lf 1007711)) (node (lf 1112522164304265398) (lf 8707908119275567382548) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 872488965) (lf 3547567) (lf 9076689887159191650340) (lf 872488965)) (node (lf 1515687) (lf 6641512492847125954576) (lf 1515687) (lf 1515687)) (node (lf 48933703852103) (lf 7084369475098456277038) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 8559919828922833928200) (lf 1876069) (lf 1876069))) (node (node (lf 5033287691) (lf 3522881) (lf 1153051259327840312) (lf 5033287691)) (node (lf 16174817455) (lf 1134986279256752144) (lf 16174817455) (lf 16174817455)) (node (lf 1062970472097464516) (lf 9298240000213807661152) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224444023324234301610) (lf 9076842994153359736840) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 3342703) (lf 1108013059601662032) (lf 14161207443)) (node (lf 135802505322663) (lf 109962706092076) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 1062934734143586324) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419347177) (lf 882783597659455502) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 119309428007063) (lf 12885450816) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362592303) (lf 131955757547606) (lf 4362592303) (lf 4362592303)) (node (lf 2056403) (lf 140754334285892) (lf 2056403) (lf 2056403)) (node (lf 1693418338057388088) (lf 7305658333195195957270) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 13221601413) (lf 3195157) (lf 8781695104366632828964) (lf 13221601413)) (node (lf 1400875) (lf 117657408552976) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 7896071253637961613364) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 7969669054559328321544) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787531) (lf 3457353) (lf 1098986069003206724) (lf 112709673787531)) (node (lf 92487031301390908245950482) (lf 123155503644696) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130856783495310) (lf 1130512367248523272) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507057823917) (lf 6789140486433576091660) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 30238650343447) (lf 3187075) (lf 1153055659521900632) (lf 30238650343447)) (node (lf 11511056563710617616408) (lf 131953073193006) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 53332287348821) (lf 882795697320525860) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852679221) (lf 8707538824106122330132) (lf 7852679221) (lf 7852679221))) (node (node (lf 4228112399) (lf 16107044899) (lf 4228112399) (lf 4228112399)) (node (lf 1581121) (lf 963865983540641822) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 138003205521488) (lf 6510338135) (lf 6510338135)) (node (lf 141304224719085) (lf 1153030366324899862) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10134560903) (lf 3162407) (lf 1107976775717748774) (lf 10134560903)) (node (lf 15906218155) (lf 6715389541134645952528) (lf 15906218155) (lf 15906218155)) (node (lf 8560262138234951729288) (lf 8265042165009354391606) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577798375) (lf 8707691939896383438856) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961448974183116652550) (lf 3473749) (lf 9076897070334237114436) (lf 9961448974183116652550)) (node (lf 64325255864357) (lf 6715425574329711493144) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 140754333794312) (lf 1728595) (lf 1728595)) (node (lf 69826572574767) (lf 8560172032700990390284) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782145159) (lf 878285499884830736) (lf 1153056760912593012) (lf 118209782145159)) (node (lf 94905178124558540946620442) (lf 117659958689846) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622509769) (lf 1130522264866586662) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986896983) (lf 9076626827968315326484) (lf 7986896983) (lf 7986896983))) (node (node (lf 352291) (lf 138546787147806) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 1080973869248479262) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321745) (lf 1130538760896692312) (lf 6510321745) (lf 6510321745)) (node (lf 141304358887615) (lf 1153056754604359702) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1138821) (lf 1157563658807279808) (lf 1153022670682914852) (lf 1138821)) (node (lf 10847144907794593103878) (lf 117653516222531) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430052551) (lf 7896071249239915102252) (lf 14430052551) (lf 14430052551)) (node (lf 1876163) (lf 140753326931995) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432581) (lf 3277113) (lf 1107986671322398776) (lf 84122371432581)) (node (lf 16040452263) (lf 9371765723749927010320) (lf 16040452263) (lf 16040452263)) (node (lf 59928820162573) (lf 8265105225299742343240) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241481) (lf 972852292208951304) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731956877) (lf 3195235) (lf 1153051260267364422) (lf 9731956877)) (node (lf 31339772796967) (lf 13422362654) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 1130531059349127182) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856946257) (lf 675618014800035854) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5972893717) (lf 548894) (lf 5972893717) (lf 5972893717)) (node (lf 8389140541) (lf 13690896460) (lf 8389140541) (lf 8389140541)) (node (lf 1007691) (lf 1130512371275055172) (lf 1007691) (lf 1007691)) (node (lf 7986913369) (lf 1153055654958497812) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1409392645) (lf 3260681) (lf 1062939679261327396) (lf 1409392645)) (node (lf 15637880999) (lf 684626313834856464) (lf 15637880999) (lf 15637880999)) (node (lf 48933166964745) (lf 864786791604420654) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258149) (lf 8559928836122088685576) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3227973) (lf 1153056756886061112) (lf 11476787339)) (node (lf 1974445) (lf 9298239956233342550032) (lf 1974445) (lf 1974445)) (node (lf 1062970472097415308) (lf 698134917183275016) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722662989) (lf 1153051256106614792) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 46732801122323) (lf 3457393) (lf 140753326932048) (lf 46732801122323)) (node (lf 9076653869361651925142) (lf 123156845821996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1130512368188047382) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153054011731837160) (lf 1044913185855504398) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 119309428007049) (lf 13423370312) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309023) (lf 138553498501216) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956932425629850) (lf 1044943975603830854) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1007731) (lf 8781478923887937257494) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1105927) (lf 3359007) (lf 9003074047650059616292) (lf 1105927)) (node (lf 11745452171) (lf 139647641436176) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 8265042163909842763828) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 9076473698983914684424) (lf 15369543845) (lf 15369543845))) (node (node (lf 774698310208405636) (lf 3440973) (lf 8707836088069808390212) (lf 774698310208405636)) (node (lf 12282388627) (lf 783709901133430808) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 1130522262853320712) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 7969732107153134878732) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47830836371475) (lf 3416479) (lf 1153051262549065832) (lf 47830836371475)) (node (lf 12953526455) (lf 105565196386356) (lf 12953526455) (lf 12953526455)) (node (lf 6510288983) (lf 137999715794980) (lf 6510288983) (lf 6510288983)) (node (lf 7852564533) (lf 6789140490831622602772) (lf 7852564533) (lf 7852564533))) (node (node (lf 6509813785) (lf 16912769148) (lf 6509813785) (lf 6509813785)) (node (lf 17248559293) (lf 1008905279020367902) (lf 17248559293) (lf 17248559293)) (node (lf 6376054815) (lf 138004547862608) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345131196) (lf 1107967979624726550) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208351879) (lf 3309863) (lf 9076861025044543668262) (lf 11208351879)) (node (lf 15906349229) (lf 9297933711458680799248) (lf 15906349229) (lf 15906349229)) (node (lf 7181279307) (lf 8855401025763917086774) (lf 7181279307) (lf 7181279307)) (node (lf 16040911047) (lf 7305793433487435923464) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745239183) (lf 3424599) (lf 1044943972181082182) (lf 11745239183)) (node (lf 99517816152213) (lf 7379517368183718068248) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1130494775330652172) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538450182190) (lf 1153030365653811212) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7896026202252887867526) (lf 107212047630352) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548443) (lf 139650191573046) (lf 1548443) (lf 1548443)) (node (lf 123159866687688) (lf 1130538757541249062) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986798679) (lf 7969876226739257507860) (lf 7986798679) (lf 7986798679))) (node (node (lf 1400995) (lf 1144008874291871788) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 117653516222494) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345474265) (lf 1130533264412213352) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445881521099733975230) (lf 747687703466000420) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 8560172045895129923620) (lf 1204359)) (node (lf 11745419399) (lf 1080981565829988419) (lf 11745419399) (lf 11745419399)) (node (lf 14430036103) (lf 1008900880974118956) (lf 14430036103) (lf 14430036103)) (node (lf 1892547) (lf 1130538762373087342) (lf 1892547) (lf 1892547))) (node (node (lf 10268844169) (lf 3473723) (lf 9002983986652628320312) (lf 10268844169)) (node (lf 131403384971407) (lf 9371810759746200797200) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 1135019264605585484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 1098953083654373384) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 3211625) (lf 1062968266563715152) (lf 1204243)) (node (lf 30239992635415) (lf 15033171998) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511405016791359471638) (lf 140747891392526) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1657386792662171728) (lf 6789140487533087719438) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5972893705) (lf 11678277678) (lf 5972893705) (lf 5972893705)) (node (lf 12953559221) (lf 138552156323916) (lf 12953559221) (lf 12953559221)) (node (lf 1810635) (lf 1044942876092203076) (lf 1810635) (lf 1810635)) (node (lf 7986683961) (lf 7305649325995941199894) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 4630683653) (lf 3195149) (lf 140748494864420) (lf 4630683653)) (node (lf 1908901) (lf 94567664025616) (lf 1908901) (lf 1908901)) (node (lf 44535120437257) (lf 9371810776238875213870) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 7969660047360073564168) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3211591) (lf 8707755023276515573828) (lf 1155085)) (node (lf 1581201) (lf 95667712540696) (lf 1581201) (lf 1581201)) (node (lf 16040845511) (lf 738675560167014408) (lf 16040845511) (lf 16040845511)) (node (lf 68726792233005) (lf 6051171644292049518604) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516071190675) (lf 3252619) (lf 140753998102608) (lf 99516071190675)) (node (lf 1515577) (lf 98967723868206) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1062934734277804054) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 140747018469390) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822186296669536392) (lf 688195) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8523341855) (lf 139654889193596) (lf 8523341855) (lf 8523341855)) (node (lf 8389402717) (lf 1130534361642156102) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 7969876227838769135638) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764803079) (lf 3244321) (lf 1153022670817132582) (lf 4764803079)) (node (lf 1417261) (lf 864770297587548176) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 8855446060660679245876) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 7305658325498614562824) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891447050372) (lf 3178833) (lf 1153040265016705092) (lf 918828891447050372)) (node (lf 31339638579237) (lf 7084324427007554584600) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750363153) (lf 1130533257969762312) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167084) (lf 1153011673955860492) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 84023517438318590189256710) (lf 3539325) (lf 1153055660595642472) (lf 84023517438318590189256710)) (node (lf 106115288703129) (lf 117659824472116) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287332425) (lf 1062939682415673380) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664461493) (lf 7969732111551181389844) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 4362280977) (lf 17046683715) (lf 4362280977) (lf 4362280977)) (node (lf 581699) (lf 918839882200645662) (lf 581699) (lf 581699)) (node (lf 17114603743) (lf 135250333057104) (lf 17114603743) (lf 17114603743)) (node (lf 2089087) (lf 8707908120375079010326) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3457325) (lf 8560172056890246201400) (lf 13356032135)) (node (lf 1433647) (lf 783705505637187600) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 7896125303430559924288) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 8707745983091911983112) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 3440987) (lf 1107994367903793222) (lf 1187857)) (node (lf 134702591025317) (lf 8265042148516679974936) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 85221547048972) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194343) (lf 1071933684510752780) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677910037) (lf 13087473688) (lf 1677910037) (lf 1677910037)) (node (lf 1564827) (lf 117660629778496) (lf 1564827) (lf 1564827)) (node (lf 1008925627905540248) (lf 101165472284728) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140204310421687) (lf 8560181044298291658772) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10773132750418740527108) (lf 918844286085726280) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026932878649893058) (lf 1144037459110920222) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 140752589668572) (lf 1108013062084804712) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002337) (lf 9002758795676143108132) (lf 141304359002337) (lf 141304359002337)))))) (node (node (node (node (node (lf 90117) (lf 141304224686305) (lf 828752496758816804) (lf 90117)) (node (lf 12148121765) (lf 1135017065582231619) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 7527082324569524437036) (lf 1630279) (lf 1630279)) (node (lf 827459) (lf 1071986464089030764) (lf 827459) (lf 827459))) (node (node (lf 79791760533807327459983364) (lf 3195187) (lf 8560181064089500958776) (lf 79791760533807327459983364)) (node (lf 61026049777679) (lf 8264952072126085890064) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 1144019866924777536) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161893) (lf 891787498379329544) (lf 7584161893) (lf 7584161893))) (node (node (lf 44531361898505) (lf 3408225) (lf 9076770970644182138950) (lf 44531361898505)) (node (lf 6936804533563976614036) (lf 9298167903037351002136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 1130537656284774412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040943791) (lf 9076842996352382992396) (lf 16040943791) (lf 16040943791))) (node (node (lf 3825410071) (lf 900809545872900120) (lf 3825410071) (lf 3825410071)) (node (lf 1400987) (lf 112163608428616) (lf 1400987) (lf 1400987)) (node (lf 761883) (lf 1130533261190987832) (lf 761883) (lf 761883)) (node (lf 1144050111280365782) (lf 140747421122580) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1597579) (lf 3350935) (lf 8707755005684329529380) (lf 1597579)) (node (lf 8486322024707295297670) (lf 1144052852273938499) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 9372080991117006307372) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 140754334695542) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3440961) (lf 1153049060304551992) (lf 1138699)) (node (lf 1433745) (lf 8855355968876922372112) (lf 1433745) (lf 1433745)) (node (lf 130306960629957) (lf 1080987063388209236) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 1153040260990173192) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 3244397) (lf 1062977062656868432) (lf 12013707411)) (node (lf 135802102669479) (lf 98967589650476) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881991) (lf 1130504671472320532) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303419363561) (lf 8560027918612425900046) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 119307280507029) (lf 12214362166) (lf 119307280507029) (lf 119307280507029)) (node (lf 16980091053) (lf 16912449620) (lf 16980091053) (lf 16980091053)) (node (lf 2056415) (lf 1130538759554515012) (lf 2056415) (lf 2056415)) (node (lf 1693418338862825560) (lf 8781388851895389683734) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 13221568645) (lf 3244303) (lf 9076770951952484466724) (lf 13221568645)) (node (lf 1908873) (lf 109960827043856) (lf 1908873) (lf 1908873)) (node (lf 48933703852041) (lf 8855256909476329340980) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241477) (lf 7231799291609604079624) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652990688889487364) (lf 3375433) (lf 1044942872669454404) (lf 9887652990688889487364)) (node (lf 1466419) (lf 112160387203096) (lf 1466419) (lf 1466419)) (node (lf 122059348295822) (lf 882790748243132424) (lf 122059348295822) (lf 122059348295822)) (node (lf 130307900154029) (lf 9076473701182937939980) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 98966046916740) (lf 3473785) (lf 9003074076237361938520) (lf 98966046916740)) (node (lf 4362543157) (lf 11677630510) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061472918) (lf 140754333909014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056519836713138) (lf 6789077440436839301140) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 15033720928) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 1080958476085461022) (lf 17114325175) (lf 17114325175)) (node (lf 16980386013) (lf 140754334302278) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675216444) (lf 891795194960723990) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4764917767) (lf 3260709) (lf 1044926379995037734) (lf 4764917767)) (node (lf 11068532865973856059428) (lf 1080943082922557456) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044953874296258756) (lf 8855301946572114755638) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986798631) (lf 828737103596027912) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750411) (lf 3375445) (lf 9003074065242245660740) (lf 25840603750411)) (node (lf 33538930286629) (lf 7084333434206809341976) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396716465226405969936) (lf 1107970729612066824) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1957999) (lf 7305793435686459179020) (lf 1957999) (lf 1957999))) (node (node (lf 118207768879239) (lf 3473791) (lf 1153055660864077932) (lf 118207768879239)) (node (lf 499755) (lf 105565330604086) (lf 499755) (lf 499755)) (node (lf 6510288969) (lf 1130504672680280102) (lf 6510288969) (lf 6510288969)) (node (lf 138554908639412) (lf 7969822183543728963604) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1297089473536000016) (lf 5637693470) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 1663171) (lf 918844280247222302) (lf 1663171) (lf 1663171)) (node (lf 6510338137) (lf 1062968269717995608) (lf 6510338137) (lf 6510338137)) (node (lf 115457101795695841518534718) (lf 9076870023447705403414) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 548883) (lf 1157564759124345056) (lf 8781478931584518651940) (lf 548883)) (node (lf 8412526040113556504708) (lf 963882476215304259) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736542807803314182) (lf 8264961094718503436332) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892581) (lf 1108015261108060268) (lf 1892581) (lf 1892581))) (node (node (lf 9740205143287027277828) (lf 3424567) (lf 1044936275599687736) (lf 9740205143287027277828)) (node (lf 11745452199) (lf 8264961079325340647440) (lf 11745452199) (lf 11745452199)) (node (lf 59928820162629) (lf 9298239982621621616704) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145191) (lf 9002902895471056437256) (lf 16175145191) (lf 16175145191))) (node (node (lf 5435957261) (lf 3514795) (lf 9076843028238220197958) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 12080021534) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 1130512367651176462) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372026984762366017710) (lf 9076870017950147264524) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 48932092846103) (lf 1143997876692082712) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548349) (lf 131954818023496) (lf 1548349) (lf 1548349)) (node (lf 778267) (lf 1130538758749208632) (lf 778267) (lf 778267)) (node (lf 1144050110474928310) (lf 9003056024455457079316) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 1153030367264423972) (lf 1409359877)) (node (lf 1368201) (lf 6715299469142098378768) (lf 1368201) (lf 1368201)) (node (lf 57729796874311) (lf 8264961095818015064110) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 8707493781512778776584) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3547567) (lf 1153052358839484472) (lf 9597722763)) (node (lf 16174669969) (lf 1143993478645710864) (lf 16174669969) (lf 16174669969)) (node (lf 990904631520952460) (lf 9372081028500401651824) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941613) (lf 1153049057083326472) (lf 1941613) (lf 1941613))) (node (node (lf 14161436819) (lf 3375473) (lf 140753058463824) (lf 14161436819)) (node (lf 135801968320663) (lf 112161729380396) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1130538756333289492) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177961) (lf 8707745986390446866446) (lf 16175177961) (lf 16175177961))) (node (node (lf 101715094446217) (lf 13087801408) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592287) (lf 138552827412566) (lf 4362592287) (lf 4362592287)) (node (lf 1728667) (lf 108862053679174) (lf 1728667) (lf 1728667)) (node (lf 1693417238545760312) (lf 9076545764274534137878) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 9003056033251550101540) (lf 11074183301)) (node (lf 3154485291) (lf 123154966773776) (lf 3154485291) (lf 3154485291)) (node (lf 99135164195684672269221896) (lf 8265006135112823734324) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 8559964864919107715080) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787525) (lf 3293515) (lf 1107993268392165444) (lf 112709673787525)) (node (lf 12282405043) (lf 131951596797976) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 85221278613512) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091597) (lf 7231862344203410636812) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47830836387863) (lf 3219847) (lf 1153056759033544792) (lf 47830836387863)) (node (lf 106115288719541) (lf 138550143057966) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603593) (lf 891802890870751259) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389566565) (lf 9076473705580984451092) (lf 8389566565) (lf 8389566565))) (node (node (lf 86441664369572064459407374) (lf 16107462768) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575929) (lf 1008901980485435422) (lf 4362575929) (lf 4362575929)) (node (lf 8523620447) (lf 127553751547984) (lf 8523620447) (lf 8523620447)) (node (lf 141304224719069) (lf 972859988790345750) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11208302727) (lf 3211559) (lf 140748629082150) (lf 11208302727)) (node (lf 11611185293) (lf 7527046280379342618640) (lf 11611185293) (lf 11611185293)) (node (lf 1044953874296258696) (lf 1080963973643927606) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257863) (lf 8781478916191355863048) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448981879765196806) (lf 3490133) (lf 1153055658179723332) (lf 9961448981879765196806)) (node (lf 64325255864341) (lf 7084360455804573614104) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 698136016963354636) (lf 5839167571) (lf 5839167571)) (node (lf 13503584177088541573222) (lf 9076680866765797359628) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 819738705199775878) (lf 10939924496) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564861) (lf 123157516910646) (lf 1564861) (lf 1564861)) (node (lf 123709622509721) (lf 1130531060959739942) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986896951) (lf 1153022669609173012) (lf 7986896951) (lf 7986896951))) (node (node (lf 417827) (lf 139648916504606) (lf 417827) (lf 417827)) (node (lf 42336097181701) (lf 112155823800350) (lf 42336097181701) (lf 42336097181701)) (node (lf 6510288977) (lf 140751984877656) (lf 6510288977) (lf 6510288977)) (node (lf 140204310388927) (lf 6789149506826970382372) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 7305793448880598712356) (lf 1204357)) (node (lf 10847144912192639614982) (lf 131948912214083) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503794375) (lf 8855301941074556616748) (lf 15503794375) (lf 15503794375)) (node (lf 1876131) (lf 140753327317100) (lf 1876131) (lf 1876131))) (node (node (lf 9731907717) (lf 3359035) (lf 140749837041720) (lf 9731907717)) (node (lf 12819226767) (lf 7379562399781945344016) (lf 12819226767) (lf 12819226767)) (node (lf 59928551661581) (lf 9298239987019668127816) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 1044909887320621064) (lf 16175145161) (lf 16175145161))) (node (node (lf 9731956873) (lf 3309923) (lf 1153055658313941062) (lf 9731956873)) (node (lf 31339772698647) (lf 13690830878) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 1062934733740933134) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856913489) (lf 9076473702282449567758) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759285257) (lf 1597470) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 117661435084876) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825608356753915930) (lf 107762542051396) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986913337) (lf 6125057705276382412822) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 1071946878650286116) (lf 2483134469)) (node (lf 15637733513) (lf 8264825971336519286800) (lf 15637733513) (lf 15637733513)) (node (lf 57729259986953) (lf 7896071250339426730030) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 9076437670186895654920) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3293509) (lf 891820483728162884) (lf 13624270987)) (node (lf 12953428113) (lf 9372080975723843518480) (lf 12953428113) (lf 12953428113)) (node (lf 16040681671) (lf 698136016694919176) (lf 16040681671) (lf 16040681671)) (node (lf 68727060930637) (lf 9076897037348888281096) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46732801155093) (lf 3482023) (lf 140753461166160) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 131952938975276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 1130522263792844822) (lf 135804116164759) (lf 135804116164759)) (node (lf 1990771) (lf 1062927584633421838) (lf 1990771) (lf 1990771))) (node (node (lf 828746454143238280) (lf 13690830915) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341879) (lf 139653010145376) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 1130531063107223622) (lf 1810525) (lf 1810525)) (node (lf 1007723) (lf 9076626829067826954262) (lf 1007723) (lf 1007723)))) (node (node (node (lf 1006706695) (lf 3408159) (lf 9076861023945032040484) (lf 1006706695)) (node (lf 15772016811) (lf 783705503086919696) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 8855355988668131672116) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 1153003977105915912) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 3457357) (lf 8781623064364780814404) (lf 918813498284261508)) (node (lf 16308953267) (lf 819738698689265688) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395921) (lf 1044920334828765192) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307497500845) (lf 8560027917512914272268) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47832446984211) (lf 3441021) (lf 9076870068527682142312) (lf 47832446984211)) (node (lf 106115288719513) (lf 109963242962996) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973401673) (lf 1130522264732368932) (lf 5973401673) (lf 5973401673)) (node (lf 7852433461) (lf 7231862348601457147924) (lf 7852433461) (lf 7852433461))) (node (node (lf 4362330129) (lf 16912449603) (lf 4362330129) (lf 4362330129)) (node (lf 17248559289) (lf 1135006070465789982) (lf 17248559289) (lf 17248559289)) (node (lf 8523603999) (lf 134150821412944) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345000124) (lf 140747555340310) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355835527) (lf 3326247) (lf 7305793459875714990136) (lf 13355835527)) (node (lf 15906218125) (lf 7084333429808762830864) (lf 15906218125) (lf 15906218125)) (node (lf 12175328511995280900106) (lf 9298167919530025418806) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040911015) (lf 882780299124572168) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222795) (lf 3490135) (lf 1062958370958999622) (lf 11745222795)) (node (lf 134702322573477) (lf 7379562404179991855128) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 828747552983023628) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735787) (lf 972854491232206860) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 963870386017198214) (lf 1008895936393117712) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 2056381) (lf 109964048269376) (lf 2056381) (lf 2056381)) (node (lf 1008925627905540248) (lf 140754334040102) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986667575) (lf 8560172037099036901396) (lf 7986667575) (lf 7986667575))) (node (node (lf 1466531) (lf 900819991971561526) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 123151745450014) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564942040) (lf 1130534363923857512) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445881521099197104318) (lf 7969741127546529169444) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 9076680879959936892964) (lf 1335431)) (node (lf 12282290311) (lf 1135024762163740739) (lf 12282290311) (lf 12282290311)) (node (lf 15503777927) (lf 1080958476085788716) (lf 15503777927) (lf 15503777927)) (node (lf 1892515) (lf 140754334629998) (lf 1892515) (lf 1892515))) (node (node (lf 110511187435657) (lf 3522875) (lf 9076770962947600744504) (lf 110511187435657)) (node (lf 1433773) (lf 7527172381168909221904) (lf 1433773) (lf 1433773)) (node (lf 100344827939109294114897932) (lf 8855446073854818779212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449960523) (lf 1107960283043332104) (lf 7449960523) (lf 7449960523))) (node (node (lf 1543675923) (lf 3228009) (lf 1071975465952673872) (lf 1543675923)) (node (lf 65424633258023) (lf 16107044894) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 140754333843470) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1657386792662138960) (lf 7231862345302922264590) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5973155865) (lf 11677491246) (lf 5973155865) (lf 5973155865)) (node (lf 12953559213) (lf 139651667968076) (lf 12953559213) (lf 12953559213)) (node (lf 2056413) (lf 1130531062973005892) (lf 2056413) (lf 2056413)) (node (lf 7852597337) (lf 738672807629848598) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 8560262117887677497380) (lf 4630814725)) (node (lf 15637880997) (lf 95667175669776) (lf 15637880997) (lf 15637880997)) (node (lf 57730333745221) (lf 8855337970971087274030) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 8707529810309797806088) (lf 7852564517) (lf 7852564517))) (node (node (lf 42332338626571) (lf 3227975) (lf 9002902928456405270596) (lf 42332338626571)) (node (lf 1974465) (lf 98966247473176) (lf 1974465) (lf 1974465)) (node (lf 14966907023) (lf 747682759421771784) (lf 14966907023) (lf 14966907023)) (node (lf 110016824868412175078228012) (lf 6051198665889813790732) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 99516071190661) (lf 3375481) (lf 8707908156658962727000) (lf 99516071190661)) (node (lf 35737953558581) (lf 100067235512366) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571270) (lf 1130537656955863062) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662547) (lf 9076861011850404134926) (lf 16443662547) (lf 16443662547))) (node (node (lf 972878684850667656) (lf 1597524) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575607) (lf 864785690750451742) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 1130537660177088582) (lf 6241820749) (lf 6241820749)) (node (lf 2056427) (lf 8560172038198548529174) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543626759) (lf 3277089) (lf 882796791798988838) (lf 1543626759)) (node (lf 24741897609229) (lf 900799095143383056) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906181) (lf 9298167918430513791028) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986864231) (lf 747672310303211528) (lf 7986864231) (lf 7986864231))) (node (node (lf 918828891648401540) (lf 3211601) (lf 8707908145663846449220) (lf 918828891648401540)) (node (lf 31339638579221) (lf 7379472332187444281368) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843385361) (lf 1071941932593037320) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855504637150434525356) (lf 747674509326467084) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84023517546404981246148614) (lf 3359103) (lf 1153056760107286632) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 123157382692916) (lf 12416622745) (lf 12416622745)) (node (lf 6510288981) (lf 1130537657895387172) (lf 6510288981) (lf 6510288981)) (node (lf 138554908754148) (lf 8560027921910960783380) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 6509764625) (lf 94568939094046) (lf 6509764625) (lf 6509764625)) (node (lf 614467) (lf 963875879145439262) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 138005219033168) (lf 1827031) (lf 1827031)) (node (lf 14093884496544902529118) (lf 9076843001849941131286) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7305658333200028598407) (lf 3506477) (lf 8707746009480191049784) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 9371729694952907980816) (lf 25841409253391) (lf 25841409253391)) (node (lf 1925323) (lf 9371864829330008408128) (lf 1925323) (lf 1925323)) (node (lf 9076870068535266164902) (lf 8781532959386884407304) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9346855575561) (lf 3473755) (lf 140750776565830) (lf 9346855575561)) (node (lf 134702591025301) (lf 8855337958876459368472) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610181) (lf 1044920335097200652) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114734831) (lf 1098955282677628940) (lf 17114734831) (lf 17114734831))) (node (node (lf 13745439023113) (lf 107212584501272) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056383) (lf 123158187999296) (lf 2056383) (lf 2056383)) (node (lf 123159866572952) (lf 138001057972280) (lf 123159866572952) (lf 123159866572952)) (node (lf 140204310323415) (lf 1153030366190682132) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10773348927599370608674) (lf 109956800512067) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 918844288368394372) (lf 1135039055815114782) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 140752589668568) (lf 1130538761970434152) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304359002305) (lf 9076545771971115532324) (lf 141304359002305) (lf 141304359002305)))))) (node (node (node (node (node (lf 155653) (lf 141304224686273) (lf 7969822192339821985828) (lf 155653)) (node (lf 12148056197) (lf 1144024267454660680) (lf 12148056197) (lf 12148056197)) (node (lf 56630687899719) (lf 8264952087519248678956) (lf 56630687899719) (lf 56630687899719)) (node (lf 827427) (lf 1130534364192292972) (lf 827427) (lf 827427))) (node (node (lf 9740205138888510980100) (lf 3309875) (lf 9076689898154307928120) (lf 9740205138888510980100)) (node (lf 11142112669538808283150) (lf 9297969740255699828752) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162635) (lf 8855401031261475225664) (lf 59928820162635) (lf 59928820162635)) (node (lf 7047258185) (lf 7969885227341442498568) (lf 7047258185) (lf 7047258185))) (node (node (lf 5435957263) (lf 3440993) (lf 1153040265150922822) (lf 5435957263)) (node (lf 9002857885867424759972) (lf 9371954879332323426328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 1107970729880502284) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718439) (lf 9003074034455920082956) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972893719) (lf 900803493190197272) (lf 5972893719) (lf 5972893719)) (node (lf 2056363) (lf 13422461000) (lf 2056363) (lf 2056363)) (node (lf 778323) (lf 1130534360702631992) (lf 778323) (lf 778323)) (node (lf 1144050111280365750) (lf 8560262109091584475156) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 8781541981979301953572) (lf 7158066364012550996100)) (node (lf 1368229) (lf 83572547584016) (lf 1368229) (lf 1368229)) (node (lf 57729259987013) (lf 7084360467899201519662) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 7305541231908302716936) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3473729) (lf 9003074058645175894072) (lf 1006739467)) (node (lf 1974447) (lf 9298077826646756917264) (lf 1974447) (lf 1974447)) (node (lf 121509793800333) (lf 1135039055815114836) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 8707908112678497615880) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161191059) (lf 3244399) (lf 1071984262045827152) (lf 14161191059)) (node (lf 135802102669463) (lf 100067101294636) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653084887) (lf 1130522263658627092) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175194345) (lf 9076536752677232869390) (lf 16175194345) (lf 16175194345))) (node (node (lf 101715094462601) (lf 12885426211) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 17046683732) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 140750642962500) (lf 1826971) (lf 1826971)) (node (lf 1693418338862825528) (lf 9076536757075279380502) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 10000375941) (lf 3260687) (lf 1153040262869221412) (lf 10000375941)) (node (lf 15637880969) (lf 112159850332176) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874249) (lf 7527136372163099492404) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 7305586267904576503816) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797105876965343236) (lf 3408201) (lf 1062957271447371844) (lf 9887797105876965343236)) (node (lf 3691421747) (lf 10201235480) (lf 3691421747) (lf 3691421747)) (node (lf 130855441318030) (lf 1130511267736879112) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104396091621) (lf 1153003977374351372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 98966248267908) (lf 3506553) (lf 9076861052532334362712) (lf 98966248267908)) (node (lf 3825639449) (lf 117659421818926) (lf 3825639449) (lf 3825639449)) (node (lf 9076798001593970114710) (lf 828752501791981604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 7969669061156398088212) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 15033172035) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 1135001672419213342) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 118757658394704) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050138345532) (lf 8560181045397803286550) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4765048839) (lf 3309861) (lf 1062940778772955174) (lf 4765048839)) (node (lf 11068532865973856059404) (lf 1134986279256309776) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 972888033719779464) (lf 9371810780636921724982) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 6912794663) (lf 7969822176946659196936) (lf 6912794663) (lf 6912794663))) (node (node (lf 81604190059559036492267526) (lf 3391829) (lf 9076861041537218084932) (lf 81604190059559036492267526)) (node (lf 64325524332597) (lf 7379481339386699038744) (lf 64325524332597) (lf 64325524332597)) (node (lf 12396716473473078755344) (lf 1130538755527983112) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856929839) (lf 882782498147827724) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118209782161559) (lf 3506559) (lf 1153056760375722092) (lf 118209782161559)) (node (lf 516147) (lf 109963377180726) (lf 516147) (lf 516147)) (node (lf 6510288921) (lf 1130511269750145062) (lf 6510288921) (lf 6510288921)) (node (lf 2023543) (lf 8560117993903508357140) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 117653516083230) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 963880277192015902) (lf 1728707) (lf 1728707)) (node (lf 6510338129) (lf 1130533263338471512) (lf 6510338129) (lf 6510338129)) (node (lf 141304358953199) (lf 1153052356557783062) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157564759124345024) (lf 9002839860469435924516) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1135019264605519939) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 7527136367765052981292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925349) (lf 1108015258960576620) (lf 1925349) (lf 1925349))) (node (node (lf 10268778631) (lf 3506487) (lf 1062950674377605176) (lf 10268778631)) (node (lf 16040452267) (lf 8855256889685120040976) (lf 16040452267) (lf 16040452267)) (node (lf 44535388872717) (lf 9372026958916594040896) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 9076689871766028861448) (lf 15638257865) (lf 15638257865))) (node (node (lf 5435957257) (lf 3539297) (lf 1153049061244076102) (lf 5435957257)) (node (lf 9002857885867424645268) (lf 12214255646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 85221681266702) (lf 48934106488855) (lf 48934106488855)) (node (lf 1974385) (lf 6051198666989325418510) (lf 1974385) (lf 1974385))) (node (node (lf 1677893641) (lf 286750) (lf 1677893641) (lf 1677893641)) (node (lf 4362575925) (lf 138551887888456) (lf 4362575925) (lf 4362575925)) (node (lf 680011) (lf 140754334187576) (lf 680011) (lf 680011)) (node (lf 9372058511608756486326) (lf 1153049057888632852) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 972867685371740196) (lf 2483101701)) (node (lf 1908903) (lf 7084234350616960499728) (lf 1908903) (lf 1908903)) (node (lf 44535120453641) (lf 9371765740242601426990) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852597349) (lf 8781280757807751200776) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 3178821) (lf 9076897063737167347768) (lf 11476770955)) (node (lf 1581229) (lf 8265105194513416765456) (lf 1581229) (lf 1581229)) (node (lf 1062962225558880396) (lf 10402881616) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722712141) (lf 9003074032256896827400) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 1099008059235991632) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 11543412780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 1130494776001740822) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248952557) (lf 891790796914212878) (lf 17248952557) (lf 17248952557))) (node (node (lf 119307280490633) (lf 13423108168) (lf 119307280490633) (lf 119307280490633)) (node (lf 8523358271) (lf 139652339056726) (lf 8523358271) (lf 8523358271)) (node (lf 2056395) (lf 138001997496390) (lf 2056395) (lf 2056395)) (node (lf 1024123) (lf 1153012774138593302) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221666949) (lf 3162391) (lf 9076843009546522525732) (lf 13221666949)) (node (lf 7181033515) (lf 131951059927056) (lf 7181033515) (lf 7181033515)) (node (lf 99135754527527676485861384) (lf 9298023803242437673012) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 8707538817509052563464) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552868493) (lf 3375437) (lf 140750642348100) (lf 112711552868493)) (node (lf 12148170899) (lf 138548666662936) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 137997836746760) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 7305649320498383061004) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447000599) (lf 3375485) (lf 9003074085033454960744) (lf 47832447000599)) (node (lf 12416639157) (lf 139649654702126) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 891802894427799588) (lf 5973401685) (lf 5973401685)) (node (lf 8389566549) (lf 1153003977911222292) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080579601) (lf 16107044931) (lf 2080579601) (lf 2080579601)) (node (lf 1441187619047702584) (lf 819754091852234782) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338079) (lf 138004279394384) (lf 6510338079) (lf 6510338079)) (node (lf 139104664527037) (lf 1044917583902015510) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355786375) (lf 3227943) (lf 1153049059096592422) (lf 13355786375)) (node (lf 15906218149) (lf 8264916043329066860560) (lf 15906218149) (lf 15906218149)) (node (lf 1044953874296242312) (lf 1135007169977679926) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638257831) (lf 9076626821371245559816) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956875) (lf 3359063) (lf 1153056757691367492) (lf 9731956875)) (node (lf 33538661720085) (lf 7379508360984463310872) (lf 33538661720085) (lf 33538661720085)) (node (lf 7718215763) (lf 698139315498287116) (lf 7718215763) (lf 7718215763)) (node (lf 13503521126143666995246) (lf 891789697402585100) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 963853893275631750) (lf 9664225296) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548467) (lf 131953610063926) (lf 1548467) (lf 1548467)) (node (lf 119311441666201) (lf 1062940781927301158) (lf 119311441666201) (lf 119311441666201)) (node (lf 8523800663) (lf 7305793440084505690132) (lf 8523800663) (lf 8523800663))) (node (node (lf 1351843) (lf 139646432993310) (lf 1351843) (lf 1351843)) (node (lf 55531042054213) (lf 1080976068271767582) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517712) (lf 140754334449752) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099734106334) (lf 7231871364596804927524) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 882795692287361060) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 138546787287107) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512007) (lf 8265060173910305767468) (lf 13490512007) (lf 13490512007)) (node (lf 1925351) (lf 140753327054956) (lf 1925351) (lf 1925351))) (node (node (lf 10268778629) (lf 3391803) (lf 8560262128882793775160) (lf 10268778629)) (node (lf 16040583343) (lf 8265006115321614434320) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939109294114947140) (lf 1008918473160163404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992019110461640) (lf 1062924286098538504) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731940489) (lf 3342691) (lf 1153056757825585222) (lf 9731940489)) (node (lf 65424767508519) (lf 688158) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 1071941932995690510) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722695761) (lf 1153003977508569102) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 48929945329673) (lf 11544059948) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107765) (lf 123158993305676) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 138001863278660) (lf 1827037) (lf 1827037)) (node (lf 7986815065) (lf 6789140491931134230550) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 1098968476817162276) (lf 4630618117)) (node (lf 1515685) (lf 8855121781696298680336) (lf 1515685) (lf 1515685)) (node (lf 48933703852101) (lf 8265006131814288850990) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693637) (lf 5534689829625983565832) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3342661) (lf 7969885260326791331908) (lf 13624500363)) (node (lf 16174817453) (lf 10200793112) (lf 16174817453) (lf 16174817453)) (node (lf 13624729743) (lf 698139315229851656) (lf 13624729743) (lf 13624729743)) (node (lf 68727060930605) (lf 1153055654153191432) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182836929063844724740) (lf 3359091) (lf 1108019656671526992) (lf 10182836929063844724740)) (node (lf 9076653869361651826838) (lf 138550008840236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 1044920335768289302) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986896947) (lf 1098956382189256718) (lf 7986896947) (lf 7986896947))) (node (node (lf 972861642219094152) (lf 13691805772) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228243487) (lf 138554572243056) (lf 4228243487) (lf 4228243487)) (node (lf 6510321749) (lf 1062958374113345606) (lf 6510321749) (lf 6510321749)) (node (lf 2072827) (lf 7305793441184017317910) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1543577607) (lf 3440927) (lf 1153051257985663012) (lf 1543577607)) (node (lf 15771984011) (lf 810727101253795856) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906183) (lf 9298077846437966217268) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449944167) (lf 738665111048454152) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046280383705464964) (lf 3490125) (lf 9002983993249698086980) (lf 7527046280383705464964)) (node (lf 8929043885775664726162) (lf 864774695634059288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418129) (lf 1130531058946473992) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127393965) (lf 8781388846397831544844) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447049751) (lf 3473789) (lf 1153052362060709992) (lf 47832447049751)) (node (lf 12416639129) (lf 112162266251316) (lf 12416639129) (lf 12416639129)) (node (lf 48934106505241) (lf 1044925283906158628) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727329169461) (lf 7305649324896429572116) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6509813777) (lf 16913031292) (lf 6509813777) (lf 6509813777)) (node (lf 1153027620231151800) (lf 900819985864507422) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321431) (lf 134148673929296) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513899808129212) (lf 8560262110191096102934) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208417415) (lf 3375405) (lf 882806687403638840) (lf 11208417415)) (node (lf 130303739076749) (lf 7379481334988652527632) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679563) (lf 8855337980866691924032) (lf 1679563) (lf 1679563)) (node (lf 16577781959) (lf 7969876220142187741192) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222791) (lf 3359067) (lf 1071965570347958342) (lf 11745222791)) (node (lf 134702322573461) (lf 864774696976515096) (lf 134702322573461) (lf 134702322573461)) (node (lf 1089988771729391762) (lf 1130504670935449612) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194347) (lf 1044912086343876620) (lf 16175194347) (lf 16175194347))) (node (node (lf 963870385950048390) (lf 10939990040) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564851) (lf 112163071557696) (lf 1564851) (lf 1564851)) (node (lf 123159866687640) (lf 1130511270958104632) (lf 123159866687640) (lf 123159866687640)) (node (lf 69826975031351) (lf 1153029266679037972) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 105558753960000) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 138546787287070) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709958095064) (lf 1099005862830047336) (lf 123709958095064) (lf 123709958095064)) (node (lf 9408965512754617893054) (lf 8560036937906308562980) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 891802891542118436) (lf 1597575)) (node (lf 15503646887) (lf 1144031961552699459) (lf 15503646887) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 8855446056262632734764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 1130538762775740532) (lf 1990891) (lf 1990891))) (node (node (lf 13490069641) (lf 3350935) (lf 1153040264211398712) (lf 13490069641)) (node (lf 12953444525) (lf 8265042144118633463824) (lf 12953444525) (lf 12953444525)) (node (lf 130305886871749) (lf 9298167931624653324364) (lf 130305886871749) (lf 130305886871749)) (node (lf 109412288176133265261412394) (lf 140746615816200) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 3422724115) (lf 3309929) (lf 1098997064119550032) (lf 3422724115)) (node (lf 65424633159703) (lf 16912449566) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 698140415546802196) (lf 119311441748167) (lf 119311441748167)) (node (lf 1657386792527921232) (lf 7305649321597894688782) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 48932092846089) (lf 12080930868) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980123837) (lf 14362001492) (lf 16980123837) (lf 16980123837)) (node (lf 1810587) (lf 1062957274601717828) (lf 1810587) (lf 1810587)) (node (lf 7852597305) (lf 7969732112650693017622) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 9463472261) (lf 3260685) (lf 8707836070477622345764) (lf 9463472261)) (node (lf 15637717129) (lf 98965710602256) (lf 15637717129) (lf 15637717129)) (node (lf 48933166948361) (lf 1008901980485746734) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 1153002877594271752) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217674763) (lf 3260743) (lf 9076689904751377694788) (lf 42334217674763)) (node (lf 1974417) (lf 100065759117336) (lf 1974417) (lf 1974417)) (node (lf 16040648847) (lf 1130494775062216712) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091627) (lf 8559955859918876213260) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 83572884127876) (lf 3408249) (lf 9003056061838852423768) (lf 83572884127876)) (node (lf 3825655861) (lf 105564793733166) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 1107970730551590934) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662515) (lf 1153051256509267982) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850651272) (lf 14362632278) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575599) (lf 918828887084204062) (lf 12953575599) (lf 12953575599)) (node (lf 8389369941) (lf 1130538759688732742) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 8707745990788493377558) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617368583) (lf 3178789) (lf 7969876236634862157862) (lf 2617368583)) (node (lf 33538124849165) (lf 918813493921300496) (lf 33538124849165) (lf 33538124849165)) (node (lf 119310502109321) (lf 9298239976024551850036) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 1153012773199069192) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 3244369) (lf 9003056050843736145988) (lf 1171471)) (node (lf 64325255864371) (lf 774702704428941336) (lf 64325255864371) (lf 64325255864371)) (node (lf 62128917192721) (lf 1130534357481406472) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368015970476) (lf 7231952416195958210572) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100615582834835) (lf 3383707) (lf 9076870070726705397868) (lf 100615582834835)) (node (lf 12953526425) (lf 131953475846196) (lf 12953526425) (lf 12953526425)) (node (lf 5973385289) (lf 1107975678689460260) (lf 5973385289) (lf 5973385289)) (node (lf 1135041812513980596) (lf 9076536755975767752724) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6510092313) (lf 95668450738206) (lf 6510092313) (lf 6510092313)) (node (lf 680003) (lf 1008911876090232862) (lf 680003) (lf 680003)) (node (lf 17114587351) (lf 17181139024) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529086) (lf 1153049058022850582) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1122313) (lf 3359023) (lf 1153029269094957112) (lf 1122313)) (node (lf 61026049810471) (lf 6715425569931664982032) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663115) (lf 963875879145603136) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 9002893888271801679880) (lf 1908841) (lf 1908841))) (node (node (lf 1140973581) (lf 3490139) (lf 8560262136579375169606) (lf 1140973581)) (node (lf 134702859460773) (lf 9298059816646293913624) (lf 134702859460773) (lf 134702859460773)) (node (lf 48933972254741) (lf 1130531059214909452) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735727) (lf 140746884251660) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 31337759301653) (lf 783709902542848024) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 131954281152576) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 1130522266074546232) (lf 778333) (lf 778333)) (node (lf 140204310323383) (lf 972858889278717972) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10773348923200854310916) (lf 963880277192015939) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412634141899923931268) (lf 7084333445201925619756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140752589652184) (lf 140753058881640) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304358904033) (lf 1153012775078117412) (lf 141304358904033) (lf 141304358904033)))))) (node (node (node (node (node (lf 155659) (lf 141304224555201) (lf 8560118002699601379364) (lf 155659)) (node (lf 15369412773) (lf 1144024264971190339) (lf 15369412773) (lf 15369412773)) (node (lf 12027736550504451858498) (lf 8855247897879028072492) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 843843) (lf 1130537662727225452) (lf 843843) (lf 843843))) (node (node (lf 9740205143286557491204) (lf 3359031) (lf 1153030368606601272) (lf 9740205143286557491204)) (node (lf 11142328850567594852390) (lf 7084369458605781860368) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388921869) (lf 9371909865326282195008) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584161865) (lf 8560181037701221892104) (lf 7584161865) (lf 7584161865))) (node (node (lf 1140957193) (lf 3473761) (lf 8707908146763358076998) (lf 1140957193)) (node (lf 9002857885867424759956) (lf 11543085086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726246480931749908) (lf 1130538755796418572) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16040911023) (lf 9076861010750892507148) (lf 16040911023) (lf 16040911023))) (node (node (lf 31337759301641) (lf 83568521404440) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056347) (lf 117661166649416) (lf 2056347) (lf 2056347)) (node (lf 778315) (lf 1098979474550980664) (lf 778315) (lf 778315)) (node (lf 1144050111280234678) (lf 9002983966861419020308) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1089541) (lf 3482023) (lf 9002902910864219226148) (lf 1089541)) (node (lf 15637733541) (lf 684626310210977808) (lf 15637733541) (lf 15637733541)) (node (lf 40136939708425) (lf 8264952088618760306734) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 630578719991365640) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885804043) (lf 3506497) (lf 9076861034940148318264) (lf 2885804043)) (node (lf 12953444497) (lf 1008885487811330064) (lf 12953444497) (lf 12953444497)) (node (lf 130305886822541) (lf 9372026971011221946454) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 9003056017858387312648) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013723795) (lf 3285391) (lf 1099005860212703312) (lf 12013723795)) (node (lf 135801968418983) (lf 105564659515436) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881943) (lf 1130531059751780372) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248952559) (lf 828740402130911246) (lf 17248952559) (lf 17248952559))) (node (node (lf 119307280507017) (lf 12886237248) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592311) (lf 123159664394326) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 140750642700356) (lf 1728715) (lf 1728715)) (node (lf 1693418338862694456) (lf 1153011674626949142) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 11074117765) (lf 3424531) (lf 8707908128071660404772) (lf 11074117765)) (node (lf 1044936279761125512) (lf 9664364560) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57730333745161) (lf 864790090139303988) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443613413) (lf 675614716265152520) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121270329483268) (lf 3424585) (lf 1071964470836330564) (lf 9887797121270329483268)) (node (lf 7717969971) (lf 117657945423896) (lf 7717969971) (lf 7717969971)) (node (lf 130856783528078) (lf 891797947497889800) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057823949) (lf 6125057699778824273932) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237015) (lf 3539321) (lf 9076897081329353392216) (lf 1237015)) (node (lf 4362543129) (lf 123156980039726) (lf 4362543129) (lf 4362543129)) (node (lf 1777753) (lf 1130504672546062372) (lf 1777753) (lf 1777753)) (node (lf 7852679253) (lf 8559964871516177481748) (lf 7852679253) (lf 7852679253))) (node (node (lf 2080563215) (lf 15033983072) (lf 2080563215) (lf 2080563215)) (node (lf 1144019871287656622) (lf 864786790262095902) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1826911) (lf 118755510911056) (lf 1826911) (lf 1826911)) (node (lf 114852565098911132447113276) (lf 9076689879462610255894) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9597689991) (lf 3326245) (lf 1098969576328790054) (lf 9597689991)) (node (lf 11611234445) (lf 1143993478645268496) (lf 11611234445) (lf 11611234445)) (node (lf 1044945627757707400) (lf 7896107283534492270646) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040927463) (lf 8560117987306438590472) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961376916589078724614) (lf 3424597) (lf 1153051260133146692) (lf 9961376916589078724614)) (node (lf 31339638464533) (lf 8264925054926368129048) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078722576) (lf 140747891343368) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856897071) (lf 7969876222341210996748) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118209782145171) (lf 3539327) (lf 1153056760509939822) (lf 118209782145171)) (node (lf 417835) (lf 112162400469046) (lf 417835) (lf 417835)) (node (lf 5973286937) (lf 1130512369261789222) (lf 5973286937) (lf 5973286937)) (node (lf 8523800691) (lf 9002839851673342902292) (lf 8523800691) (lf 8523800691))) (node (node (lf 319523) (lf 131948912074782) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 1008916274136809502) (lf 1613893) (lf 1613893)) (node (lf 6510321753) (lf 1130537661385048152) (lf 6510321753) (lf 6510321753)) (node (lf 141304358887647) (lf 9076897045045469675542) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1106053) (lf 1157564758318907584) (lf 9076626836764408348708) (lf 1106053)) (node (lf 10846928735012479320070) (lf 1144026463994478659) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736550504384708614) (lf 864785692092792876) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990885) (lf 1130538762238869612) (lf 1990885) (lf 1990885))) (node (node (lf 13490004103) (lf 3522871) (lf 1098979471933440056) (lf 13490004103)) (node (lf 11745419407) (lf 9297978747454954586128) (lf 11745419407) (lf 11745419407)) (node (lf 59929625501773) (lf 8855355999663247949896) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175145189) (lf 1153030365385375752) (lf 16175145189) (lf 16175145189))) (node (node (lf 79724190736521) (lf 3162467) (lf 9076861042636729712710) (lf 79724190736521)) (node (lf 1499191) (lf 12885426206) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 1044920335231418382) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856946281) (lf 6051207674188580175886) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3825410069) (lf 1335326) (lf 3825410069) (lf 3825410069)) (node (lf 4362575917) (lf 139651399532616) (lf 4362575917) (lf 4362575917)) (node (lf 1007699) (lf 891820488761327684) (lf 1007699) (lf 1007699)) (node (lf 7986913385) (lf 9076861015148939018260) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4630585349) (lf 3227913) (lf 1044925280483409956) (lf 4630585349)) (node (lf 12416508041) (lf 7379382255796850196496) (lf 12416508041) (lf 12416508041)) (node (lf 57730333745223) (lf 7527136368864564609070) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 1152998479547695112) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3195205) (lf 1153055657374416952) (lf 13624254603)) (node (lf 1417361) (lf 8855446040869469945872) (lf 1417361) (lf 1417361)) (node (lf 1062970472097464460) (lf 129752774959212) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722712109) (lf 9076861008551869251592) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1220629) (lf 3441009) (lf 1108015258624950352) (lf 1220629)) (node (lf 9076653869361651925158) (lf 117659287601196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1130504671606538262) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248952553) (lf 972855590743834638) (lf 17248952553) (lf 17248952553))) (node (node (lf 119309428007061) (lf 13422362691) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228309039) (lf 131956428636256) (lf 4228309039) (lf 4228309039)) (node (lf 1663131) (lf 1130522267014070342) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 828744800177422358) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221798021) (lf 3277079) (lf 1153049058962374692) (lf 13221798021)) (node (lf 15772000427) (lf 138548129792016) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125765) (lf 9371810779537410097204) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547813) (lf 8781325793804024987656) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 3391821) (lf 8560262135479863541828) (lf 112711552835717)) (node (lf 16308936883) (lf 139648178307096) (lf 16308936883) (lf 16308936883)) (node (lf 44535388905489) (lf 972862740790706184) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127590605) (lf 738667310071709708) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 30238650327059) (lf 3391869) (lf 9076861061328427384936) (lf 30238650327059)) (node (lf 101717107974297) (lf 100067638165556) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603545) (lf 90170356006948) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389566517) (lf 6125057704176870785044) (lf 8389566517) (lf 8389566517))) (node (node (lf 4362330137) (lf 16107724912) (lf 4362330137) (lf 4362330137)) (node (lf 17248559295) (lf 98961684070430) (lf 17248559295) (lf 17248559295)) (node (lf 8523604055) (lf 129752774836304) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345131228) (lf 1062931982679932950) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134610055) (lf 3260711) (lf 9003074048749571244070) (lf 10134610055)) (node (lf 12684992653) (lf 8855211853688846254096) (lf 12684992653) (lf 12684992653)) (node (lf 1663051) (lf 8265105215404137693238) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 1153022668803866632) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956871) (lf 3408215) (lf 972886377069412422) (lf 9731956871)) (node (lf 64324987297813) (lf 7084369463003828371480) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 738675560435449868) (lf 16309215443) (lf 16309215443)) (node (lf 13503584177088541540398) (lf 8560181039900245147660) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 963870386017198226) (lf 13087408144) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548459) (lf 138550679928886) (lf 1548459) (lf 1548459)) (node (lf 123709622395033) (lf 1130537658029604902) (lf 123709622395033) (lf 123709622395033)) (node (lf 8523800631) (lf 882786896194338836) (lf 8523800631) (lf 8523800631))) (node (node (lf 1368227) (lf 783720904101576748) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 1135019264605519902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345490649) (lf 1062977065811017832) (lf 141302345490649) (lf 141302345490649)) (node (lf 9445881521099734106302) (lf 7305658340891777351716) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 7969876235535350530084) (lf 1138823)) (node (lf 12282355879) (lf 139646433132611) (lf 12282355879) (lf 12282355879)) (node (lf 15503909063) (lf 9371864818334892130348) (lf 15503909063) (lf 15503909063)) (node (lf 1990887) (lf 1130537662861443182) (lf 1990887) (lf 1990887))) (node (node (lf 13490004101) (lf 3440955) (lf 8707836081472738623544) (lf 13490004101)) (node (lf 16040452239) (lf 8855301925681393827856) (lf 16040452239) (lf 16040452239)) (node (lf 100344827885064449117683724) (lf 1080976068271833164) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 1071931485487497224) (lf 1925227) (lf 1925227))) (node (node (lf 79724123619464) (lf 3178857) (lf 1044953867785797712) (lf 79724123619464)) (node (lf 65424767508503) (lf 14362001438) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151126) (lf 1130534357884059662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657386792662171752) (lf 6125057700878335901710) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3825410057) (lf 11543273516) (lf 3825410057) (lf 3825410057)) (node (lf 8389107757) (lf 131955086458956) (lf 8389107757) (lf 8389107757)) (node (lf 1810643) (lf 1130522266879852612) (lf 1810643) (lf 1810643)) (node (lf 7986815033) (lf 7231862349700968775702) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 2483200005) (lf 3178765) (lf 1107975676206120996) (lf 2483200005)) (node (lf 1351817) (lf 9663922192) (lf 1351817) (lf 1351817)) (node (lf 57729796874309) (lf 8855301942174068244526) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 6789068426640514777096) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 8560181070686570725444) (lf 7453250302387237781643)) (node (lf 16174653585) (lf 94568200896536) (lf 16174653585) (lf 16174653585)) (node (lf 16040681615) (lf 698140414741495816) (lf 16040681615) (lf 16040681615)) (node (lf 62129722466349) (lf 1153056753664835592) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10182981059645284720644) (lf 3506547) (lf 140753863868496) (lf 10182981059645284720644)) (node (lf 9076653868811560468630) (lf 139649520484396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 1130531059885998102) (lf 122609976533143) (lf 122609976533143)) (node (lf 111830139851395719213236274) (lf 1107963581578215438) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 972878684850667668) (lf 1335380) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8523341871) (lf 139654083887216) (lf 8523341871) (lf 8523341871)) (node (lf 6510321741) (lf 1130533262130511942) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 882787995705966614) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 828753596270444582) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 819734300642754576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 1135006070466052148) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 1153011673687425032) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828891648401546) (lf 3539277) (lf 9076770969544670511172) (lf 918828891648401546)) (node (lf 1482805) (lf 900803493189894168) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 1062934733338279944) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167116) (lf 9076536751577721241612) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 84022336846697872777953286) (lf 3506557) (lf 9076897090125446414440) (lf 84022336846697872777953286)) (node (lf 12953526453) (lf 12080283700) (lf 12953526453) (lf 12953526453)) (node (lf 5973401625) (lf 1130531060825522212) (lf 5973401625) (lf 5973401625)) (node (lf 139104664576181) (lf 738671708118220820) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6510092319) (lf 17046986878) (lf 6510092319) (lf 6510092319)) (node (lf 565315) (lf 918834384642424862) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 138005084799056) (lf 1843423) (lf 1843423)) (node (lf 9335178535360133824700) (lf 9076770944255903072278) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355901063) (lf 3391789) (lf 7969876246530466807864) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 7527055287578597376016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 918839882737614912) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 8560172030501967134728) (lf 16577781927) (lf 16577781927))) (node (node (lf 783705509597364358) (lf 3391835) (lf 1098987168514834502) (lf 783705509597364358)) (node (lf 101716973625493) (lf 7896071238244798824472) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369477) (lf 1130512367516958732) (lf 48933972369477) (lf 48933972369477)) (node (lf 140203907735783) (lf 1062926485121794060) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1253401) (lf 10201096216) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 12885590080) (lf 1564843) (lf 1564843)) (node (lf 119311374549144) (lf 1130512370469748792) (lf 119311374549144) (lf 119311374549144)) (node (lf 140204310421719) (lf 891794095449096212) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 55528894341157) (lf 963875879145463872) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 1144031961552699422) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564942040) (lf 1130537662458789992) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304359002353) (lf 8781397866791225835556) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1204363) (lf 3260675) (lf 7969885242734605287460) (lf 1204363)) (node (lf 15503515783) (lf 1135039055815114819) (lf 15503515783) (lf 15503515783)) (node (lf 1646665) (lf 9298167914032467279916) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 140754334679156) (lf 1925315) (lf 1925315))) (node (node (lf 13490135177) (lf 3375425) (lf 9003056044246666379320) (lf 13490135177)) (node (lf 11745468561) (lf 8855337954478412857360) (lf 11745468561) (lf 11745468561)) (node (lf 112713566560397) (lf 9372026965513663807564) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 8560262102494514708488) (lf 16040960235) (lf 16040960235))) (node (node (lf 82814444134824463330082835) (lf 3342697) (lf 1108004263508508752) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855638) (lf 17046683678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 738675560972320788) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507192107241) (lf 738668409583337486) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84122774184073) (lf 12080144436) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 15033172052) (lf 12685058221) (lf 12685058221)) (node (lf 1827027) (lf 1130533261996294212) (lf 1827027) (lf 1827027)) (node (lf 7852466233) (lf 8560027923010472411158) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 8781623046772594769956) (lf 10000343173)) (node (lf 1515657) (lf 100065222246416) (lf 1515657) (lf 1515657)) (node (lf 57729259970569) (lf 9298167915131978907694) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 6124994647185017716744) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217707533) (lf 3293511) (lf 1153030369411907652) (lf 42334217707533)) (node (lf 16174817425) (lf 105563317338136) (lf 16174817425) (lf 16174817425)) (node (lf 16040845455) (lf 828747552714588168) (lf 16040845455) (lf 16040845455)) (node (lf 132507057873101) (lf 6051207673089068548108) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 98966248267922) (lf 3424633) (lf 9076843038133824847960) (lf 98966248267922)) (node (lf 4362543159) (lf 109962840309806) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571222) (lf 1130538756467507222) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880275) (lf 1153052356020912142) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 94563637493790) (lf 17114341567) (lf 17114341567)) (node (lf 8389369933) (lf 140750777180230) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 9076680872263355498518) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4764852231) (lf 3195173) (lf 891803991053746214) (lf 4764852231)) (node (lf 59926403915789) (lf 79170474590224) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 7896071254737473241142) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 7231952413996934955016) (lf 7449927719) (lf 7449927719))) (node (node (lf 17043571204103) (lf 3293521) (lf 9076843027138708570180) (lf 17043571204103)) (node (lf 29140480991253) (lf 8264916047727113371672) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716473473078755400) (lf 1098963530357309448) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298226494919463764140) (lf 828739302619283468) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118207768879251) (lf 3408255) (lf 1153052362329145452) (lf 118207768879251)) (node (lf 864792845495992472) (lf 138550545711156) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48933972287513) (lf 1130538757407031332) (lf 48933972287513) (lf 48933972287513)) (node (lf 138554908754100) (lf 8560036929110215540756) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 6510092305) (lf 109955994902558) (lf 6510092305) (lf 6510092305)) (node (lf 1614019) (lf 1080969471201902622) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 17181925456) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902398014) (lf 9076861016248450646038) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 40133852274697) (lf 3408175) (lf 891813886658396216) (lf 40133852274697)) (node (lf 34637770711055) (lf 7084360451406527102992) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772246155) (lf 1080969471202066496) (lf 15772246155) (lf 15772246155)) (node (lf 7584161895) (lf 9076680864566774104072) (lf 7584161895) (lf 7584161895))) (node (node (lf 44531361898509) (lf 3318163) (lf 8707836089169320017990) (lf 44531361898509)) (node (lf 134702859460757) (lf 8265060162915189489688) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 1062934733606715404) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194287) (lf 8560262104693537964044) (lf 16175194287) (lf 16175194287))) (node (node (lf 48929945346069) (lf 810731500307120152) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466523) (lf 138551351017536) (lf 1466523) (lf 1466523)) (node (lf 761939) (lf 1130531062167699512) (lf 761939) (lf 761939)) (node (lf 140204310192311) (lf 1044916484390387732) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10773348927598900822020) (lf 1008916278633300040) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026930679425286276) (lf 8264925065921484406828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843877) (lf 140753058619496) (lf 843877) (lf 843877)) (node (lf 141304358904001) (lf 7231952429390097743908) (lf 141304358904001) (lf 141304358904001)))))))
set_option maxRecDepth 524288 in
private def p37416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x714069524f88162a5c0444c7580b231d2926c3150425492e4158815902a492645b840aa48f006c31351478cca102e1ec840aa15b0f7c1fc509ba15a1e743cd909aa15b42b43d09146a48b1694261524387b20194206524187be010c200523d85960e22911c10d020e3bd2718c1051c6142563c987912129484e026813ca2fb07bc33986269abb079c0c0831d010235561098d45a31220aa68fc1290a4213d2682c42d12b533ee2eb84c2950b20ac40a88b708152a0667d8a850e9a2a0267dc74f0ea62aa2679c08519df217c676c94b1059237e47f88de92b708044ad808491b348ac46c4c7587b2102c0428a97916e256e4a4882a927f1404473c95b12ba238a41dc44508563322412c501103b254c40cc94111cd13963d6917c89430f7c22e82f980860ffa134c6270f721cfc2d8420187b2079c43488b704261dcc20640c78e42191c3e486d70db2120412c8269094e031c27287b70fce1f9490981c5104a1a1c34184a10bc21d8c16b820119f220ec17c8cef03ca07ec42f881911b6138407c8105021a33ac40e8cb084031a1c13681c5040203e408580fd020e3434665881d852e019c07b420185ae0964100881911b6138440e44a18c8e1c843e484a10db120ee682879719e5209625187c90c8e1d8c3e486470e421aac41282ad102217d43ad8617247e09b46aa4825873e0dfc0e186e303ea1c5c4978825127e12841ef87450bea151c3d58339060601341ff856f0279139640692231015031e32387210f921b5c13484a3094e1b6412c848118ea1784911880d0f6e1f9c3f292130bea1d8c3ad861704da48fc54b80f9107633ec6aa8dcb0066139446d88191072031a41dc2d70402206446d84e519f220766a78033247a218440e883b018d080616b885f1a3e3414677879703ca18c4679820105f600dc6764d1f90be20e416b923d1aba1e5c6a282fb1a3e00c4063523d83ca00cc3188200952f0dfc1b8923d152d48fe22d8694a47b0f7c1ad856f060648ee02683fe952f480c54b522390021d6c30b829d0e1531d63e4872109430ab440842698c8e1c843e486d70db212843db87e9244631d41388269071248e639e875aa46f0ea41e6523592a648ce3d39231904a24fa917c3910f8148b61eb83ee880f0f64203522b929222da63ac59d0b5e12aa5f4cc7517d2073c57d522983ca07f2913cb731622073c56047c18f5a1f02912c06901413d0e0c68181032e3d0a911c6470e421f24910c2730db11efe3d687bea43b01c490e4d1d9a3a32dc0bc8cb49a3b06340c08d1ca43f1eb41ca87c0a433199c34a4a97946a2a5c0e78a628943486439086470f921b6436b880b0be2487c250521d80f2130a250c7c90e42202c2f885ef23ae191c250875b0e771ee439d52198e42191c3e486d7243a202c2e09218a43b191c39087c90dae1b6490e859d243f16bc13984aaa43b1c8432387c90db209cc3f487b70c8e1c843e486d70db2485439e91d50b8220441cd82690711486e1eb862f086e0fba90ac7c90c8e1d6a909c7c90c8e1c8424e84a3242a48643f39212a433202c90bc5d70be948563e48721242a17bc3f3880aa42b191c24e84a324271d6c39dc73b0b6148461738631006e07fa06dc1210279035e06b801101b5483e3db85dd0efe1fc23edc7af0eda1f6a904c3970d721f123eac7b7077e176440087f10cde0e742e187d50d3e47f224dc5d92411125e24b8581093548362da85590bd9482e2df86b322f948263db8801240f0efc3f95205a37a2152901cacb039a2c6a900c1db03aa2ad28ffc5c50fa947f63da87d30faa1ce40a2c6470c4d04fe09f8013028947ee02683faa3f3003440c8816a3ef45d448051f5878a1fd28f9c64307f147c631881fc8fdf0f0c3f751ef8a5210728f6c6750e720c943c451eb85a60e228f4c2cb065d479e0268140a3cb4794844908b0f2a42428f2d1e5222e1e6489451e58f421e5c88f51e385d640d28f0c12102e11fd63db87f49123249c44851df87be07b40278024a3bb19242518400a3b7194402783fc916723fc45951d99296217a433c7390f11208e4118866816f071405b51d78b82475623a84aaa3a7007c0ba51d18f6e177c38487f2a39f07bc33c8222a39b22c48e5c9391075212e493884a924724e449151c98b862e628e3c7390eb547162e183a123871ed43ea51c1929622ba476c95d11d921de4a88876a37f23b44ae894c91e7242c47951bd904a23c2446c8f3121622328ddc8b311fe21923f7c7b70fdd46e6457894b123146de3a783950f8546d634f86d8a36724c438c51b18cd21a528d7c60b0f0946b633787849263256c4ae892a904f209c49851aba2ea25328d4c1f103e60e228d3c4790b6146963da83a30daa1f5a8d1d195079946861f183e50b61467e2a684eb0a0946762758516a33745ec38e51998d6a09928cbc7ad06861d3c1e687c1232b45e4450519389ea16c28c8c2c5063d463e1aa81baa31b19341ff518b90ba46264a488689153259c1e68829905222a2487c815121e18228c1d1830fc1461e1aa808d02c206ea8c2c2892307258c440c93311014606144892b10fb257443e517f840a091a8bec7190f8a45ee496917992a2253a428c95d10a145de4b288579216215a8bac95d12b545ce1b6832ea2e3256c4ae889ea2df027c0de516d88ee12a21c1c6a9070616c28b5c47b0981) (ReplayFast.packedGroup 6 0xf5c375532987c20214993c027005e4054228864307fd1bae01783f125ae13f4375903505f63d5a004c009205a015c0ce8089264b20b44a588af106623fc43880570f321e7c81c9037206a1ce4320931f061e0c4c67685391f354c7e0f3866b0426197c81987230fca1a54208878284a7094c1c44ced8cd60f8420e878908a21ce480a876720691e2e67688ae8ecf00bc96b46eb805e4b5c81a86410f15002633583e108aa107429585291f3640dc02a9317105a20d4419882b1296227447f8949122224a4438884d00123fc432dc1e70cc60c7410940098cd60f8422a841d0a5240dc2958f9b00120c5c00540098cd60f8422a841d0a5240dc2958f9b0a120024005c2312005002602a81870f26056c81a90390016002432086950e1a1c8c81986990cb61bac3b38608a57740bc80e92bb263e40ba991d31518e94c460269310a643079c3328212a63f016498a8085106a2274460822d228e3fc298ec22d1fe14c6e81993198fca40e298bc085262b009c017901507be190c988c45b07fd35560f381870626355404452bba03a40b495d9003262208c47f85311a05a4c4480e52bb80b20f640ce87990f3e022481c9037206a20d441986690e72227447f88c110e24c4c7f8931506564aec7cd531587b21e2492e850920661974206531387b2079c3328213081a0c3c2848788a62301640cc930aa5c740748168059206e4a3445b894910564b8a987c7e50cca079c1ec925d0f0e1874284870b081a09e4986c8bf25f60842985c089261320d497ac89d1182451a95dc50d08114a361ec86610a161032937d28d24de4aec72a806d203a10bc98452bb820210cc78f8073203949be946805125ea3954036806900d6019c80e8f9b1fe249bc78f92bb261340b4983d2cf206a1e7497f52f5a06201440808f1f00e201cc0378ff124de40747cd92491292245c344870d0e1e40cc81c92d525e94aee0f383d90a1a103445f88ff10e22474108868905061c3495d5305801e00748c652bba0664bd481c528da062014480a928d1caa00bc21f81011e3e01c4039806f1fe249bc80e8f9b25ee060495d426f8cb206240439039106a20cc44e88ff123e21c4344870d0e1e4bd4819426784de099c1c4530390ce40d2980d1c111714a36028806d00d201ac033926f1f363fc478f928d000a071c95092ff847e400a96ad2d510e54a860f381830626055c9508212a51b4054036901d00d63fc40348f9b24de40c4028928ca5fb1e1c3c4866f09354bee47f8870a5f316842544815902a22b2946c425251a4bde0f3842507ae1a24386870f206640e497a886b10e6252c44e8911115e23041f7840d257a1ab428490370c1219bc3f287330f054bd60f38213258e0844187903704f24bce33787e525e34974977c61d0e154bb613980d50902129c80a802f07dd4bae00780170c564baa974c27325d14bae818862f04e64054974c4a701a9493e03a8ff100ee407433280691caa10c40378f1f00a20664080924e8a4f149c29085b0a5cf48ac48b52e5805e405422d902d083e0a4c971c19901110a4e07c802b1eae0484017901507be4b0c0138d511a9e040478f80ab004a07cc0f892e107120a4c93552e184de4a1296fc1e70cb2182296ec7c925b71b6496cc61d0eb54b5e1eb863909f60fc296ac89d1182102a2a1c3d9117a102217cc3e108a60be22a0c5410b3e150a969c7390c9a189a968c4fd07e14afe1eb8063084a144495e92bf02b54b3e32684a0a59b0f7c8c652cb80aa056c0028086a593060404352c7863a4a9a962c7a10f36400c17d9034a58700b40148ecea5830f642068159257f0c3445e52bd8cc2144420652bb923a021c95cc8ff10650cd633a806d08390cce199837506694ade01e810f24cd48460f29210a54f079c95352b590da4ace49c8842a563188c30b92af8a561072956c013001e05aa955c00f02d94aa60f382111a8a021a953c65900c2084a952c1e7023605f418982132547056c950c86f061b249c4274309861a0db4184529f8bb6104429d529d8baa17d294dc5d70bf14a662ef86fb0fd947461e291d0a52f1d8c626839718011d8e1c8838d071e30220b9c59b0b2a0f0c3f8416f82e600640b7475f88ea130a370c7630c1e1d7a36ec6e10c1a1b7294ac5c3100617e2949c7ad0b7e02fc90486b904ca4a464aa8879926621e2947c74f0ea63202059c4c9098202cc07b494f8e9e1f044a7895512a224cc49688790e32042c132528d922e252445b9146a517092c14452898ca2082a943c69f0e154a1605580d0a5071ce43ae5281a402485a93fc4d5017e3bda93ec3c1065949ee3128024a4f304840b652778c161834385518385121ebc8c15275913a247a42fc1e7081622e445f894b11fe217c43881ff067a084a939c649236949c640a8916a4db49b489391170f3e422a937c6570cb2417a0fec1e50066097c0fe526da4da44743ce9088a4db1e843cd908ea4d702ac07b52698bb616c2933c0ab01a91e2e39c87608f0f1e1c30b878aa4cb07bc111c6770445498e2e09216a4b716542cc84c0a4030f7c2e084008bfb480492d45fb8bfa16542fd526192ce226e1b488ab1135497e18f896111172504445525d8cde1f943c2525b959249660e68b18a4af1e143c1832b0a7949561de870a83b349540ec81d31569495655f81cd161d494e05580d2a4a3)) (q (ReplayFast.packedGroup 6 0x1cac819903105061a6410891e38dda24a6439889d125118ce32193108a8740744498ff1205e002421390150c86400c98a8065083e3d5c0c986330cd240dc3758869129220ac040854310930f7c02483fe8c6740744498ff110923e6c8178009084e40543219003262a019420f8695057a0a94392872b206640c434c8633010249ac2a146338cca01940f383d9105a20cc4a588ff122221c43759321206e0c3c29687890e661ce43048633206921268178009084e40543219003262a19940329357030e21ac4a5884926223d5c952811b0a12144481b866926b6478c09a53098ffa4af62ec85f8912708b4817483192ba224c1b44159909e249c4184009a05e00240ac824100ee01b403c8e5500a201cc78f8ff120063e6c0c38313257a198c32f903720661c94984902d19da40540178087105a20cc4a588ff115e21c496b90352072190439c931e99db19ac67653098cd6115429486950c1e4c643c152bd82023552927c4a1202905668178159001121362eb85f2902f1ce43c14219a0664c643c341598482090c801901d00a239549858159205a08b47f882191f36493c81642198a1a4ce20acd00300a2056403a8ff1262a065c9844159a62a400c0288f9b043205647f84219830e4d620acd0031f36061c98a8051001e00640388f1f0202020c09e866d07b2014441688351056252c44e8949115e205c460884d257a40dc0ac845b202a0864284935c881317fc2054219906a227446083d9081105667ab811b00e23c7c336805113024d340068739043608643c48ae50a12038c0ac530ba03a014498e807500de3fc472a8f1f02ee0404985533987b24ce29aecf5726b640d431c84ff07e14d6e32087390ec21d6c3c482cb07420c0a98ed31d20394d660438d4526ad4c7698e81baa673199499c9356a63b3e6c0bb8e552006014498a8087106623fc438931d26af0c4c9905355835a4d4e01f80a0a5eb019497a9320a6a3060c578534f80ca1bac97ad2f510e54d367ab9003206a0c241758aec801300249a5ce55048640ba9a4c1791ead28c627e8a30a6830f7c1ff5339a5c61032997c5a70b4214ea995d33320614aee457894b00ca4aea994d26b1e3d14d64a4884c801340bc29a8008a64f0c4c10951ef87be01248f753258a5a0c940b75309a612021a991c475098d1bae0f386eaa62f0bec09f47cd8a121e1a29ac53500ae4c722a1c1071d9d14d62a1901d262e14d481b822d1fe2198c0f393231f364c4c81681990f9a021a991c66303ce0c741098869129220ac96453138cd60f84989531787c24c9a989c455255d4bee30c861b00494b961ec831d257a4c84971d2fb117d47be25383fc8a6b08b47f88543203a14d48f7932a8a6b0f843348d511a9e009c01792c3202a190c228841d07fa14bc29a928d894a127c2d851ef8c0a40b402b819d264a021a676c6432681256e043802b1ead150e1168ff100ae0904801930912b640b40ce8087000a150c1498f9a8a87067402b83130a1a056c42789270a85256e1168ff100ae4c241209003262a065c043460587c219a422a91ee801719742054009a05e002c00446038b86485a005c6050bfe256c00590370c063fc402b93290f9b20cc47f88712691180e00590370c52180c4ad928d262e40b2005c5ff0c52180c4ad928d205a18140058ff100ae4ca44168833129623fc457887104260c3c1208ced200614e46aa8f9a8017002c314860312b64a34816819d01124cbc416894b115e07bc314860312b64a34816866b07c235446a7869508a2405431c90350e72189c34f86a30f9a4b8c8e78ced0f0a14d41e293330fe54b8e193832907111f3631487cd0eb54a3633584552671256e2ff901d12b619a499192e292b74074946895b25c54a3680e860312b640b4946901507be01643149313011202140c4802725863e6c25392e507f94c4e2ff924aa51b01640178639010a4c4c81a495b8bfe4c8a301c6290c0a17fc81886330c6a40d480a83df0c0619ac228841d12b640b494690372696015c98b8ff0a6974ca441988ff10e24c5c7f8934984260c54995531784621e64801528d8cd60f7c228841d0a723e6c02a822d1fe23554995495b8a1211441ef93110a5614a41ff91f31eae3e6c81b804908ea015498b817b023612bc41585c50b822524370857b109a0d6c0ad83172005180e2ff901d00b2180c33686691fe240dc971931512b5180e02c90310c6a405431990350c52180c2ff9349205a4cb441a889d11824a3481b93138e724c4a996c19901114c4e30185ff106a20cc44e88ff118221c420693130a1214349968ff0a69301641ef931508b648fc04283ff23e620d4024889d1182103428485710b8212bc2d0872f0bf14d1e4a589110c114d167ab934385f61d8299fc72f20714cf617d933b831a3d5a95dc8b9228d022e00f80d8801340bc00492bb01164caa926c1e700ae1bae331924c81174cec81686eb0f3240da044c0890002022a375d33b205a19ac31f933f1fe2015c994882d129622bc99e90030dd64054228872b0d294d062288694a67f002c99d902d267b18fc3cf9039266640d299dc66b08aa18fc99c51e18342478299cd32f0d294c461ef9310a66f199463a5335a5b21b5a999c73926631f243ad532f8e5240e2996c78906563e6a004d02f20624aec1168ff100124cae12090028dd7) (q (ReplayFast.packedGroup 6 0x219c33a901d07b24d6a8c6c6770646219a488c0050e6705fc81646978e7616c409484f48aeb04942d84329a5de1e0a100c31d25c100160048e55040214240028529206e14ac7cd8797200608a47f892c7063a21a44378949124e20ac42781812595080672a82010652015c97043ef83ce0a0c108432987de1ccc7cd82011caa002419490370f1e40d498e81a9262d0ca61f780050e663e6c03b82011caa19d4192924906510fbe00287331f3601dc10081a91caa00244168835106615d44a5889d11fe3fc448888af123e21c40f3865904260c3c8f081711eae004c01592c1206e0f84004876b0f1e40e481a83ef202a113c8c643ef80120f5c31783ef0c121a2424086970e1a1ab4818864726214b0603b91e11eae002433a889310ce113c81a90150c5a485627f895b87ae0fc2399c95b206e3954100873300121e3c81a8181010e0ca401586170c164d124adce550e66001433a818106511cce00283e1001220b441a88331296227447f8911123e21c42ba8ff103ce19649638211254e40dc187867510ce1e1c3c490350e6618b4344931920660a0c3728f1f25be01cc1eb9343083915d611482018012400c99f8e550402015c02a80531fe23e6c78f828f260508060028675040239540cb8329800a0f8472a80090112021c07c802f00564b0c80a8f57089e47ec20e84a725d649ba100ce550012080402b805500a63fc47cd8f1f051e4c0c99f4201800a002441988ff10e2080499f867500120c9c96e830f065640cc7f886550527079c1094201800a08047cd422383ce19649934201906623fc4388835113a247c1f080090f3a1e5c81a9037207219d439c832725ba0c3c81992a70caa3fc403c841d089e405431786890e1e485481840059caa407402c82230012195c1ec82010a12103445b8949105615d445f88ff10e222e44a588af000a14b414990370f1e40d481c83d304523fc40f38213061e4cf41af40059f36395480e80590446002432b83d90402142420688bf11fe21c41148ff103ce08440c082790012195c1ec8e5500b2103445b8949105622e44a588af0112021c07c8027000a4b0c960832901c24ca22bac177035e256a100d01d04464bb47cd81a90aea40dc72a80590012195c33e878f206a08a47f88201129220ac4568293031a3d5c17d81210aee479c23352ed8aea40dc80e82231caa016497292e184523fc22bad01d0aea4c2c1115249a3c24cea005c1e700160a0c9864575a03a3e6c72a818126c2088c72a80590012195c1ec8d510112021c07c8027005e00ac96190151eae06bc9958575206a18b481c83d30be2040478f924925c202ac4a488ad122e4bb434490310fae1c34387880d0fca40ca149ce5500b20f641498089010e003c19492c2a5bb00243ce903520721ce4133c7e50f05088e8018e5500b2002432b83d90cfa091c1338509081a22dc4a4882b04463e6c03a93668447002432b83d91caa016420688bd124e213c45b8949105622fc47f891d1172252c45781ef030e022404392cb004e00bc961830f062e4054194903704460a9414d82910f3a40cc98f903520721c3c32692dd2061099e004867d048e400c72a805904ce01d49af889d106a4d9e0cb8292a6cb03ec042429380b20a4a981c07503de0cac1114267801219f412390031caa01647cd818726c20224043802f2586405499f867704ce0c9a194c0f91caa002400b92eb25da49ba193c0090f3a4c0a133c67701f235446a7821706520c9c13380090f3a40d481c87390c9a1e0c3ad87fb0fee0b029b1c64726654d8672a8059106a22749afc8c100124d7632b840aa6b3013401246018c021a220bfd3590011056602a819502b205fa0cac02b032a021a079c0f300490a4e0448293010d4d6e286840ca6b31e8480151938b82107400c84750bae464a9a5c79d206923c6289859311e2250447c5343889e405299fc797206d4ce63c79036a6571ce4992c64d26854c7e00486890f3a18a43159035265640e298ecf5700564c6e0c68086a62b14ac0b75313809a036a988c7c90dad49d641a92750d110fe60048d511a9e1e3c81c90350be219342d8847507f147d638491f4a54b06bc2bb417f823605fc0ad4009a6220022817c077262512ee25d85b091270f8403b85390839150e03092a4801340bc12188931fe2395402b8543205e4c5403b80731f363c7c98e8643202a00bc00490370cc604046ae4009801240bc3219015087a40b431f90310c1e400c7cd88931fe20c4c78f80570a8619ac29487830fb24c6c378c1e70cbe0a0c34c821312521bc298ed0031caa150c98a80771f36224c7f8831300e63c7c02b81e7205e19ac004841f0d2a1c34392872b206640c432f82830d32478c1095315a0063954817854300124c5481a8793206e1814816843d202a4cfc67653158a86002420f902f0cd6190499f86948a874d2c2a18009203a109c80a902f083e190c00e800f07fd132623a85b0898b13142d084c88a874c442a1483f929220fa988c241205d249649c8924a54701640bd811b25454c2e0d49324a5470c7428892a32641150e80e8009205e150c81684312615150e81785432617090c72a4543a03a224c7f880652006002420f902f084e4c5480a86430c663d5c2a181931e3e4c2c34a8669206e1bac434894910560404040530b8cca01940f3870d0e4a) (ReplayFast.packedGroup 6 0x8560f38214841f079c107440d87b21032108c1e704211f763d787dc8fc71ebc3f147df8f5e1f7a455c7ad236d1f0e3d687c2881f0f6420747c58f5a1f123f0c7af0fc115ee21d857a911f22ac447489592162252475c90b1211235648588ea913b242c46a4821913a208241ac89d106911ce47f8472917f23fc45f48d39266234a464c9331191047e4a0811e918f2504463488592a22212423c951108d233e4a888ce91eb257447a469d92ba1a7244bc95d112d221e4ae888690b7249c42d48dd9272237242cc93910b1207e4a5881e9073252c41c48139292204a39bc9370e6d23d649a87368d3b248434e4609922a1822465c9130c11164e47c8592913323ec2c9489791ea164a44ac8fd0b25221647b859288e7232c2394369912e0da2441c89906d1211e44a836885932214164481f91060b2208fc847023d003640f800c9037206c006481390260032410c821001940563e4864725b5400e30e86d89fe301dc9584d1f80ca4c8219ac3e1066918de0f6928883fb18dc0fe43e587ca347a7cdc7b725313d5e03291469e3f1ed48ff4ecf87be47ea72ac7b7240d35461ef91dc9a9f0f7c8f94a858b824722096c1c302591d0e3dc874284af07c412b47ed8f6e1fb23f8c7b70fe11fce3db87f2841707b410543fb87be0fea200c3df08011aa63dd86a88fa71ed43e947d18f6a1f423e7c7b50f9d10761f0841c85ab07cc16a44f587ca13d23ebc7b50fad0ff61ef83fc923f177c8fa48938cea224a472c3c3241d0ffe03c91ce864f0f7c8ed42138b8a4692100c05f00ca3c5a0bfc37d06ee0cba002c005203a084c03283ff1fe1002641f88ac800b00140bf8327001240b40d38200864f001422b902d001305fc00487a10f2a1e6c8019037206a14e48f6422f85ea0e220bfc22f200600147cd8009064e018c0bf901c8d0316642634327842600141179003001205fe0bf88e5205905fe0bf822f800a08bc34083269223044c07b43278012400c1938f9b1fe2400c004806104260014472c325267d20ce05280e88af700e4419432588ae0f84294833484270014004901d04260c942178425205a405496790350f3a1e3c801930b206d0c96192857a916f1a7c36b4325864a002480e865706820ffc7f892d52641084e1928f9b269240740028009116e40b41098425260e405245bc00500121e8497f48af8b2a21ce2cc84c290d319248f7432580120c9481687a10af71a048014325864a407400280091aa2353c0d68869083e109480a83df259e47ec81a85770af617043c785d5206e147c2644869864a084e002901d07fe3fc410992fe8e67227443942138e66002432b83d90f3a1e5c81a903720721ce49b1903104263e6c1118873113a230448f840d0d12142438782672065084e3998005035a002432b8069024214b41098267129240cc48b918c8427079c1ec8869116e084c206830f0a1205c2427c1c7014a039a421c8bb1272210c0734733800a0024314862f249d1a1623a84ae864b1a0419242678cde099a340c23f000915ce34f916a87f3195c9384325864a1cca193c7a120590c968018009203a00141928425202a4b3c9a54325a006002480e8657000a0c947cd81a707f2405431783ff1fe2079c3cb903724e21a2496a8213061e00243ce90350e7240e4296832724ba182c819870f266240c21ffc22b00090fe600292cf08ba4d32192cf5720064074002832504563fc21f8d2e70d110c960048657000a4b94111879d206e21cc81a889d259e247c80a862f00724bdc8189363207108668fc88b882b70c5c95f415988ea1302002ce550012001420f843f0866111c80a901d205a0f7c0ac805100ae01547f88f9b0cf24aba0acce550012001421f901507be111c8168433203a107c6a88d4f02b2056c0d7804d23f60ffc307860b0c9a40d410c8529267108668c9857282b7056472a8009000a111c8168433203a107c0ad81a9040314ac2bb415b9caa3d5c015815900120014223902d086640747cd811b02f608642848529206e08040ad884f124e21bc95392e0843339540028009087e40541ef8447205a10cc80e841f0d0a1a0410c90370f1e40d432693050ae20ffc20e85d70026185c27a83f884330f7c0048675083a01cc03c8f1f1fe2086443489491056020493780fb0c9247bc767421983ce084c108830f050608620acc005083e3954004843f202a10cc80e8447205a0564801426f92a223920acc3df00121e743cb9035206e4c1429486750839001672a88af1fe2015c4578ff107e224441928005205a395428480090f2a1e6c81b9035207214e439c8f9b02b23d5c962932b202a18bc017826f2062191c3e4875c915f08a448841598e720024015819502b220b441a830f1296227492e88af123e40cc32a8833202a2a14818862b231b1c3c3444a858c9a4cca419c3d70c5e4b421f8c911064a1424002902d1caa002480e83d90cae016420688b9116e252c4a488af10561e6c81a81951eae00243ca903726564054317802f010e15841f84325922200148168e5500121e543cd9037206a40e439c918d1fe2196402b88331f360c94433925d0cea40cc80e800b07b23c7c03791e11eae2a140ca483380121e5481b879b206a46347f88057031220cc0ca80871eae00bc9959014906700248c68ff10cb220d4419889d11fe230443892a7061e)))) (q (q (ReplayFast.packedGroup 6 0x205632b805f006a20546ae4009800a2b6c00491f3026a0034439809915393d0646e88b0801300148f98135001a01b419a82f918760022768cec90f2e3b5a634c31301322a224aecf9f1f2a1e5c7d24009800a2b6c10c800903560ccc7aa884f17ce257481d484f9f3a3e947c985eb062a31a2004cf4100b62f9c80b903b1da2213c01a80091ab92f9e0e385eb17cd3d0675f8f9d1f3e3d047cb80a50af600c424691cd018904d609a806d0402451c80b8437207547ee790800d1e1e47bc78e850d192300142f58873192147d619a87951e49213e768884f1f392a7654e8a5b038e17ac7ce51f39e9e010c457934107f647c632486849e9f010c57cc06d15f1352e6a58f4ea3df01b410051ed8c864d028f1c1c71f3d47767928f230f2e3c628edcf9d08823e7a530c33314c2295c5338775201e46947fd51cf838e3e4a8e4c1c71f29469618983151f493416246922c88131024916400d801a4692048c06902d90036682800d007a02440024d0580d23414100800d0086004c0028135034e05b28dbcf1d08423c6a682cd05234b01a4006801302d93416002800d0026010c01e8d050123024456d8a429a0b01a48a38d4d11260be40b681a5034e34148025199a37240d26a6cd4d204210dc809519380ba039c959886d0526347c32c9020a31b3b4c21b8ecaa28f110421a9018801b090c00645798bae15e284ac47d098d413632c8210a0733fd481bc2db25e940d63178688987719c420e4afb8e260a0c61d400d95f60032819cf23086e3c6a816cff5086e3fb257cc41d0c164d02006d02d001a21cc002895100d208fc1158f19200a3fac80081050bd64bd454e830f013205c457c812103223d42816c00d112608fc7aa501b9e4211047914f5d9fe611047fa4f55a00a3d3e8078795200d3c369718d1e9abb123490d4d4d8856108480c497d92fa3d5a6a5c7990f42413257dc1a70aed2bce2cf85a709852b961b5832e907b029401880c503c6216c41e4adb820a042c75c4aa78b8217e24c2c283130303a495a821092a3254480f842b207525f646087330421086690b85d70d0104d609a901f0842405a09ac4350852404a093c5d70ebd0036093806901422a9c0b681210232001415e824304560a8c1578115057225f426286e3001a04d40c78f4f1e1a3d6c7aa805d0cb2352a09ac98513022bec5728adb15e60ea41c781351eb63c8c7fa90211da601747ab8031014a086209ac24b1302261438a826310ea21f4143828900ba196409a8d4b9eae2304399897f85260b6e187816e826b3d546a58d4d1d9a20c401880a505b63572006c00d031e3d6c2158f54801b25fc7ad8f2320763fd48108ed303ce01741ec842100620294006901910964b3c09a82eb209525fe19c842b086e407c7f78f1d1eaa3b3480981e700ba00c405292cf0612409c175897f1abb04d4425800c92fb05b409081190806107444986530c1619c44be901b1582063c3cb8f5c92fb3d6c7918ff51aba3b4c824818f03ce01741498031014a0a0c435897d23f1406e0908005086e406c0c793411ea5406e0028437205a2b242eb84c708ea0ff43cb901aa05b135c5654d059e4240ec7f9904300ba34143754aa7833600142f58069048608ac1518aa715f3151c002887312a22be2553c19b000a10743388aa708822b02553cf231fea41241418ab8824f049c04c819f034e01a4002824304562a9c790903b1fe6017432c8d0505260c3c0ba4d058cb2017443888bf1a0a407c215840a954f00142f58aa710e640cc214902c954f2a9c0ba5033800a17ac43990211e3a11040828a9c954f0c3c00285eb06720f8420e88930ca6186c338817f004a11f405b84c70bae40cc3d08f5b1e46406427e8105154d40ce2f58869171211047918ff52092411c02e829305061c4434c91e2a06318fc34a4951888210a481042f98cf21072100c66b0839049e0ae81190132067c0d38005048608ac09382011eb23d4c7868f5b0bd610dc0828a9d0f2e21cc4498f5c84030014100903b1fe63c8480b81e700ba196408283d7086e00e452d879720860cd480f8f5725aa22e410880e381c647e2100c0050bd60804201842910e640b2100c0050f42357480c843516c9049e115824302ba049c0e18099034e001417c8403040213144a88873206240ec7f98f211aa6195c21583151eae041482188c114b62a74337873303ae0844549904504f20aec1e883cf0fca0e24353870aa06310a42f5902d953a1e840828f2292a300144a8903b1e4210ac80ec105151125462148b6485f301a44a88d5d05f23fcc80f83151126410a17cc0050bd6110417c4d5d9fea408418a889320990be600282f91e3a041454e8873a42e175c43942f980d2107430582f892a3254481d901f1a0b224c4aec7972085254600285eb16ca11047919021020a1074545860b2501252e337930e9293198c6824697a3421a5a4a0c3df247524e633b9256926f01546ae46f180ba1bc249ac659254124ce02b92a8924f1eb490543298cde0ca2005c65d001524861cb9292818f1a7c06343838f760e0a48ac3972331244e1ef92d292170194972490980ca4d5a47fc78f212923f60f291f091f7076c92c48f98f5a48223eac7d509351f6e2e787da91ef190c91f47c78f5a1f1a0fdc1e503f507e60f281f883ff07940ff43f387ae0fca0e5c1c10395) (ReplayFast.packedGroup 6 0xc3c337879b10ce4032422c05b044621c445f8f570f42407a08cc23f0012027c20f81191e1e3c5c7918f1905b640dc78e4843a5761bb2300d22b1ead0b6e22b8842823308fc004841f000a04647cf8f931f2a017432c88451f323d5c97a860124560c3c8d2891705b63e5c81a870d109d0b6e22e82da909f252c7d348459f3e08fc7ca845705b71e847ce4119847e0024047809f013a025c20f811905b622b44278005108a3fbc7f58fed00be195c205922b122e40d438987970f3a3fdc7fe8ffb02b63fe2422c005108a24948008fff1eae18bc97a88b924560c3c8e0891702e240d400f81210e2a3d44804803904e62572492c05d000a24944bf495da45a120406a492590e2462445f89171eae404c81a87970e2a40a43ce902b20464d8c81348ad85b60464004809f083e213c11f808f013e027404b841f000a22b48008feb0cae3d5c97a922b061e245c0b8801f25d215ec80448ad88ba210422e808f013e027404b841f000a21143d0901f1eae4bd4915830f122e05c400f92e9207a15ee31587150d110b6e11f8009011e027c04e841f08ae114c16d8feb00ba49e48038659200a3ffc7a88f550af619d4456879b231240341498739061e1e2216dc00505b624940cd903a924b24940cd8ff2924b01743d090170682205216dc00505b60414492816c92a317042544925a03240ec0908a311eb50b6e16d88418f423fca16dc05d0f42405c16d88158f2e410c32c82930f3a46248209045122e1ce481a82670e2640fa08cc23f0012023c04f841f000a21044278951124a257408c8fef102a3fb208cc1e7206e04641eb901292bb3b347638ecb00be195c7ab800b25ea48ac76a8797061e245c76b90350e1a252c76c4119814a01744229037202600d408c4925883e027c427845d0f4224924a8d001206e3faa492d01f206e3fca427d0392041210611f8009011e027c04e800508ae210208cc6ed115a4624409829302320c3c0b84841908249e44278f5903363d42427c18f03224012420cadb1449002611580088ddb00d46ae4639a04e40ac0adc73904cd031631c895a8013090c004400d85264b8c206400980123c8c00680c51e1e3c5c0ad8f1d047e213a0adc3351e4a1e5c11f8f1880131bb40628009001a001411f89251082056c07c811515ae2f940a6895103063faa4a8d2f5232602947664925847e3e647cf8f931f2a017c0058f5725ea19940828fa3118246943378733042209e449282bd05722fa438a8fa71f421f949434925868228ba376c005001a0024062823f00da30ec20e86530c020cd419981c715ae2f940a68bd48c033e7c7c98fa300ba0a0c389821110da462449289170c021bb249ac043117b190c1fe40c5801215dc062485b8b4217e2422c6590cca408241bc60b094103160028837018a406c79091ef08523c7241bc06b05f208cc4a840c5847e00140068009018a00141218950818b01b419a82010666476c7ae80c50626060c018c1c715a5002641b884500620034004822b1e1e3c5c78e81b1109f054c78c4845801202640028105148520de01888371e3a00347878f210a1a002464848438f423c8241bc0310012003404c8836908347248e7831323c6473c32c805d052621c445f8f57038e3e6241bc00510e6041454e415386264bd2018c009001a0014036833504020be401881b123ba02640a983332392473c8d2901c9037131c23a8135815e034a018c00d001200c40368c3b05f2080419a8005043208fc09a415b838e054e0828a5a826b0ccc7aa884f17ce04146348ff2806347347904009800a00340188009026a06b40d881531a9a08cc0028031001a002409a81ad0362054c04c80051a9a131433388af23fe46dc0e3810502b629843c185710bae17e430784098e461a520adc4c50bbe1bec3af8a63099a29720a9c06d066a080417c8333206647d48168841086e478c80381050626045452b40eb8cd2205a062d00708824012018c0c50062002401e83fb0ebe175c2b840c58062002401e800523da2542018c009007a2be2004c177001a00148f98009035a06c456d803102a6031475c8f1b091a22bc8ea8b82818b090c002800d23e600240d68adb02ee06c40188153018a016c204881b1da63b3475d8ec90cae046c0e3840b02b624d445d88bd1dae3b1c959830d00d603ac0ab8279061e499240dc00523e6002456d800d02ee06b40d8803102a60314204848d115e47540e38be28813016c76590192026029432b81c71086102a062cebf1f323e5c0528035091a017c0628837239648ac458840882a701b419a820105f20ccc0a98f0f1e3231a478b41538666257402d8841108a2f945ea815310363b44769481b87ae029401a881a908b472463491ce9037039c4ef881a908347ec7f6403195b600c481991ef236d00c68c691ff00b6481c2108ecb1ea6029401881c701ce2104422883910b6031426581e0a40f016c8098ecd006a123405281c7018a20dc41f80e6a3ff3e642108f96a31b01b410082f9231a40b405281e700ba47d48fd83d7086e00d47ad91e30236039c40dd2b3103547ee02e8f5320323ffc08d81c7126947d67cf84371f2d00268f9800d000a04d40048eb91e363c3c79091cd1e3a018c28691f51e46001409a91faa3eb00d432b8d5d260210328e6c06d040247d479151478b4217d2004c2430011)) (q (ReplayFast.packedGroup 6 0x41c432f825d05023cec05280fb13090a0620f80bb1d5e32448878073040214248978439088643948a28633205e29847c7425d84ba44ba13ec63d245909768ae822d20e2197c12090a70472414c05d8eaf12663c1c0148ed11c12383c7058e0d02123b6475d8ed7010a355479d910f105a20ac7ef8073238247648c4902f04023c3c1088293228a14dc29884b521ca09f41408311033a16c432185b312823e3c17381f903fe097431d889b12b21f1c6a785c5037a2bf278bc63b03fd3b6620f80bb1d5e24cc78380291da245740848085105a47047878ed921c93c3e31e8d049db31144887865d8cba3b5e014810918e93b5616583309da740bc0de4ed181763abc02b8ecd845a41c2765c199228924ce05d8eaf225e24cc20f843921ca3b2602491ec9267457411690710cbe02ec75780570472414c0168241214e44bc75d8f3b022202ac4998ec7010e20ac8c48be51fbe01bc07b4ec78176065c757493381763abc13c819712653afe08680849d77197c02b8103050602146a282109d7340bc8a24d5da42a45826a5c45107f9020e32e805900520424041840a992302ec757842d225d020e54b808298d3069c91243f187e2102a5f4d22d23721a225f3c03905ce07fa5f2c06106260a4a5f1c2cb07820cc257dc5950a7d04b60af812c95b7476448c8688953b00ec31e84fd05ce298e45a882303fd13f627e895a8813199c20440bb8176298a52ec1c714b9217e02183fa90871c9c8b2415387a6459205dc0bb153a451205dc15301763cec02e81e710863e3c42f845d08ae1184872910f225e453c1eb80390c5e3d5c45c91c123b2486c376895b09023c1c01e811515b6035405191f9026208dc57cc1ff20a52b6e12c826b14b723f4829485f94b6210c7c7885f02a6063c04c8ac090bf08fc853815301763cec02e88431f1e090c11b914f20a619649088631006e217443291d9231222cc48c8adb04460a4c34490e51fbe0d0491681a7145e13548974153a25e217c8a2844102a528c62ed932290bf090c11f914f214e10dc56d90e4908702ec79d803f153a45140d6885f221e01b422b9355022a090c115823f046e44bc783914f20e2429c829805d0c6200cc421843721ca4b348b082e901b607fc5188fde9087217c887806d153a451422b823f214e08ac8388243229e4d5489782bd054602ec79d8afb22ba30ec2958fdf0306210a42fc85f14c52bc631990e490bf199405d8f3b15e244bc08a8f0700be090c11f8237229e429c829842b0c6200cc42f4af1953a45140d6822b20e22bc49aa823f00d2090c85383331fbe453c57c842b225d2be6189935095e32a748a2845d21ca11848a780bb1e76017c32b841f081622e4460873323b218bc11f8237214e347c829833d007607fa56bc22d229d2a76121823f13be453a421c147045608fc04c809d20e20ccc853831315e102ee121914f1086439405d8437225d29862a18fde8177210c8728243229e02ec530912e9463462c1114843847e429c121914f15b62a7205dc0bb02a7090c8a740bb95ae0f5c0a9862f1e0e00d45189145035a06c40d38f8f214e3f7c08d822b20e20ccc0f38061044621ac8e091f9245a02ec4218c6895af044c03380a1048608ac8a7907102a63c1c54e884388ae44bc421910e95a71e848a24153822600f48978153045608fc11b907120a6196456b90e5086e2b4a56bd0a715ae11048a28adba59e1e748b04ad78c62196485380670d12246448b91d90c0248448878f8f08a64b349aa909a95a700ec3188689123247048ec922d2452120412c92b694c708ac8384153821e00f4033871322ba08ac83884bd221e10ac53180a1047e28c4853914502a6069c7ef4a6394c6439422e8a9d94624512531c71322ba08ac83884bd221e10ac897862f0e26457411f8237214e414c25e803b221e4bd4300833d10ba07fa530c041007e00f48298f8f1e0e1bb445a88232422296e11f90a6946308fc4efc7a1214d25fe20f844f21ca44bc389903486430c844bf83fe911320b441591d9231207fc914821105260e4c16f824b075e211c258c889063d065602b8194895b12b42cc84b092ff085c0b7495da3321bb20abc11b02fa055a4a5c2cb060524a62cf85a7098d24962d285af098522c630a86d6915b1a9c427c0ad04ad00261158008908b122c90d48419e82138a378cf5711b21382377c3c3071118e6252840085b7170c3e7414580c2088a08cc8b111ba17ac27040098486002202dc73f04cd0026004841f047e04640a3805b1e463fd4803831302a640841f084572076352c3cf86752096413c39c815b0f121e0c82487d90786177c378832d098e411c0f9847b0289016e08c823f0012107c02d8f171e320c4c97a82db1e39016e08c823f0012001431c8feb00b6195c7f784571081016e11f8feb0dde3fb4317805b083e1e843cb879d1fe63fec7fc8ffd08ae1ce47f782671fee2056205871307e11bbe22e88408c73016c11f841f108a18e437790011216002c97a900f20160c3c3c387e520211bbe32c8457200a352c3cd8675201a404439c878904ce1e0c187900b0fb24a9c141871312521bba31cc65900b6107c111831310e2462445f89171eae1e8440a8457202640d43cb871320521e7431c9024902b205480b484580b608fc20f845308ba211480090051216002c97a900f2016) (q (ReplayFast.packedGroup 6 0x44bc7c780bb1d5e0bb4853819304ba41c40158f3b00a603a408180812572247419d870d0e4a453c32c84450d110cee444914f01763abc7c7802b04ba41c417690a71e76014c0c98103010220ac8c4882d23b229fc13c8211041e0c4c7ef833b0cca110c75c910e86770bb4853825d20e202ec7578f8f00563cec0298193020602044159189105a4764444914f14fe09e410783131fbe48ac8e08f57221e40bc8a284fd21ca1144549823906762be253fc2c1047209649149052911302ec7578f8f0056097483882ed214e3cec0298193020602044159189105a476432c9211209a0a4c829827905820cf419f820314fd0bb605d8eaf1f1e00ac120914f04ba41c41769145088e065441691d91e76014c41591890cb20a4c18783391c1238340a9823520a618c40ff888905ae051c0da835e94b70b0411a825914b524ee7cf8f3a85db02ec7578f3b02020bb247ad2bb24590bb62a38241229e0974838865901763abc19c802b03ce3cec02980e90dc6383478e8085105a20ac8e091d923124134149827b04fe3c5c887912f1f460c6447a90e5089e0bb4487c6311ea50bb619c82ed121e0bbc7a9490f81763abc01581ff1e42414a176c54701763abc0158e091c1a45843d3864d12764d04418804f20a60bb40ff48f587ae18bc4ad922d09fe13e424187a712761a7447a890e9f473cec120914f01763abc015805304ba41c478e80850672196478b910f01d238247068fdf00ee14ac61d844f21ca18bc4448f52911b223428b4321864202127d0cf57221d3e7e05d81011d5d3e7627e90e49f3333bc0ff4f97883e1a5239ec73d05a93e5631e90e51ea31a5405d8eaf00a6114420f8f509f2701140a14f599aba2f9c8294d5d8c5219443278d5d21c93d5647785129e831294791c04907f52b4e5698f1b889e4d0278bc02b18e93b6622783fa9daf194402784009d97195c219802d15af18c479146a78d4e095a12ecad71e7602ec757825d064202ec7578053044a414c0168f16897300bc043425d84ba0894829425d81d2210c074829101763abc79d80530ce618c4016882d23b207fc16b8229214e14c48b092111f1e097488783ff1c1e382c25c84b312fe1c2c1e187f115a61b843e585b115e21cec57ec12509e90976415922b01760974757497f8c3a18343b0425d88664d72074d15d04ba453c57e897f20a603a431886551db103a67a08fdf15fa03a4783915d04ba453c32a80bb1d5e247495c8a611e7601bc76580bb1d5e03a47838afd123a4ae47aa4a618052014c9b2497fa2ba09748a78a611e3645147ac92b9123a2bf40748f0722ba09748a7865501763abc81a868921ca18a4897804f1dae25fc8874f1b84ba3c6c8a74f599e823f7c57e80e91e0e457412e914f0caa02ec7578f5900a23b2e02b810700b241c4044910f225e1c4c4ae90e51d963d76295844f05f13d6657e80bb1d5e03a47838f558052041c0424f4195fa02ec75780e91e0e00a402a92c91e82414c05d8eaf00aa2bf40748f0722ba09748a78655105a4ae48e0891d225e3b5c79286ed221e18a4872804f1eaa429c3d0914512ff25fc9a04f559e823d4e11a90529e371e8478d4f518816443a7a0c0bb1d5e015457e80e91e0e457412e914f0c6244bc792c0290caa04243898f23a4ea0212790c651009e4d0278ec0bb06423aba57ec0bb1d5e0974190914e95e3148c28e85b081d309748a780bb1d5e03a4190c445225d03a605d8eaf01d2014c79d80ab00ae41c40288111051e03da074c32104ba453c57890530c6203a48ae865501763abc78e8086864309748a78af120a618c48ae865506422bf478ed2b9123a3b663448a618e2644ba190c17714c2443c05d8eaf00aa015c7ef90710332065c8a290a70a560c8257ec0e901763abc57e808495e303a405d8eaf15e23e3c78c8f3b00a63b6404381931e3708d48534ed99e323b6479d4f198222011c135928495e3011c0f680e914c2443c1f0915d04ba453c32a80bb1d5e3c6479d80ab00e600940908fdf00aa2bf404292b9123a3c6c8978713206a1a24872862d15e2458278dc0bb1d5e011c530910f07c207b478c8f3b00e602ac01281211fbe01540748afd010a20bc46e825d229e4574897871309c612049294afd95fa44ba78cc0bb1d5e014c0748ed91e2f04040424ed981763abc029825d229e45744159189044a41c431cc283209903a6530910f04ba453c8ae80bb1d5e383c7058001004e000c016802f0056414c8728f8f225e2bf431c8f3b044a41c414180e9256a4132768c19d011118e632880ab00e6477c092863909752bf605d810d1d5d2bc63288301080203341054a61a2ba09748a7865501763abc02c8af101f2102c63a88bb004e00b401788dd20a64394328912f0e262982578c0bb1d5e01648ae825d229e195457880270092011c02290e520a63e3c3178afd07e132460bd808695fb02ec757805915fa4ae498d4afd84ba453c8b2870d0c5e21c44328be711fa429c12c83d3058208a413c904d20e12bc689780bb1d5e01648ae825d229e19543898815021a102c314862f1176439446e8a6189c612042004985846a3b1c85348158caa20524a0c04d259922664698898926711449a0453781763abc221843915e2451225dc4b5097514c61748f168503190434a425da2ba02ec7578ed112663c1c120822d214e) (ReplayFast.packedGroup 6 0x55c05d8eaf1e76014c00190e5005e24ec042882b231209748388fdf12120c4c111910f229e0a54853825d20e23f7c18980bb1d5e061c0188f3a83f3429c05d8eaf1e76097483881f9032e14d429b8fdf062600c229bc1f9094a14d605d8eaf03f2055c79d805300064394017893b010a20ac8c480c304ba41c4074830f06660f041e182931a3e04843298659221e453c03b872502da1c2c208860d0d2907e6853815701763abc79d805300064394017893b010a20ac8c4825d20e207e47ef833312120c4c111910f229e0a560e381bb08aa2f520fcc321214e055c05d8eaf1e76014c00190e5005e24ec042882b231220b48e080c304ba41c407481a3228a4b5c8b0834922ca0a5439381f90fd20c3c14987a10ca6453c385864109fb18743b041f981d2459414a81f8894b030c090815701763abc79d805300064394017893b010a20ac915825d20e205ac0b780770a12443c332840c86930da40ab80bb1d5e3cec029800321ca00bc49d8085105a47641a480c2864302ec75790a7032e0f240ab8f3b00a6000c872802f12760214417885905720c842f081e286930b5c252432181763abc853819702ae3cec029800321ca00bc49d8085105648ac061825d20e20c840908349145e3d5c8878415082205b21a4c0c312760c8405d8eaf214e055c79d8053000643940178085105a47040d1914506d2256c27e834886d3000c872863d0c5e414c11c914e823f0da408f91f889fb02ec757800321ca00bc0ab8f3b00a624ec042882d23824b5c8b091d90186156c19e8a83094b07fc18090528693156c2a68a8b02ca2ab2190d0a704ba41c479d8fdf06660c4c0e38a5685d7061c189834882af02ec757800321ca10e489740038186097483880bb1d5e3cec0298e091c1a055c17591450c66453c0019053005a0cec7cf8320867718c4016865900a620b441591d9231223f40ff904d05260b141c9827b04fe0bf6418887504c9000e12e90710186013417591450c66453c32c80bb1d5e3cec02986511dae3c6c9a08481221e107c8978f57020622ec4608c750de24acc41a800301ce074404442eb81863cec05d8eaf05fa453c89781030a6e0baa17ec0bb1d5e3cec223810105d70bac05d932d1d5d0bae17e914f05d6243c4ef42fd905648ac061804d04ba41c4321912f0a6e3d5c499910e85d74ae448e882b2312055c78380c3009a097483880bb1d5e3cec02980e91c161964223904d0d1209e43d0879b0e1a429c8b091650c9a4c9420086170c3a129424f870b0fce1cea0abc0c3009a055c8a782eb259a458417e879b22890bf60ab914f0186013417592cd22c218b405d8eaf1e7603ec01480532682194482982fd105a0c8217ec0bb1d5e00a48ec853103fe429c176c2d7035e04fa175c25d20e202ec7578f3b083e2984415922b05d645142278fa085d7055c8a7841f0f42429c12e907101763abc79d805302ae453c32c8a611056462410882792572247441691d9005202e448786890e1a45941e9811714b5055e79d80bb1d5e03ec01480c304ba41c4319914502ae443c332843118e9055e0618643009a24ca061c25d20e202ec7578f3b00a603a47c7802b05da429c0c9815701f2020441680e323823f7c06185ff0cca1964887914f205e451417590e505e71c9467642eb805610f427e40c39e7602ec757805304ba41c47c7802b05da429c0c9815701f202040718fdf105648ac061914f05e6439489784391eae443c8178239228a2a74829413789fe0bac09b42f39f1e02ec757802b1e760bb4853815700a6064c07c80810186453c07487250c8603a4333882b24563d42061c25d20e20bb485380bb1d5e3cec0298f8f0056064c0ab80f9010220ac915882d23b2484482980c321ca013c328912f088a3d5c569910e818744bc17690a701763abc7c7802b04ba41c479d80530326055c07c8081087e18bc8b2882d2382256c27f91611056462414991d92422414c6ae830f042209e40748e0f1c161bb40618f07008e22b4421820b05e60bf41c481f98fd20f1a0abcf8f01763abc17690a7032609740158f3b00a607e419d912f0206020441691c102ae14d48a782471112439437688431e0d14d605d8eaf0056014c0c98103010220e4415922b105a476407486670472414c17381ff0c523e520abcf3b01763abc029825d20e23e3c01582ed214e064c89781030102038c7ef882d238217fc3328659221e453c817914508862a247ce40e3905614d48c4882d03ce2f94189811b0c0e083c0718156951322248a780bb1d5e3e3c015825d20e20bb48538f3b00a6064c8978103010220ac9158f57221e11445178ed3214e41c47ef833306262a22444c0bb1d5e3e3c015825d20e20bb48538f3b00a6064c8978103010220ac915882d23b211149088f5720a6443c328804f15a5210e41691d9238202ec757802b108618a43228f59087e453a421c047105a03a47078e0b04160e641508239115a453c1799165079e0e22179d1d9238202ec757802b087e18bc7ac895b041613fc179916086770ab40fccf8f01763abc17690a703260974838802b1e76014c19d85ff225e040c040882d105647648c4821104f220e41608259018607e48294839908603a2061c0bb1d5e3e3c01582ed214e3cec029819302060204416883904b209ac78380a5018507e617381f88677))))) (q (q (q (ReplayFast.packedGroup 6 0xae445d888b165213dc1df8801093641c43718867171a410435a8a4316a61d3c90f895510f2209c38c810b0542401459f486790020e742e187d31cb240cc2b5886689ef2e3c58888bb11162ca427b9037072e0d4c2e983b9136225348ba87df209a1d943b68b8702ca085c1995037971a40ce1ce880704fd13de5b2903711162ca41cb8b110ba640cc27b50a7851222044b19046a0e30e641ac83d4a0a7224c17c832ea09f3fb44a9504d971e2cfc825c6e9208d41260b28330a08f0ee42e987e0a08b026408b5043877e1fec1ea5041872e2e3247ac4d111e940fe40387d32386191c27ec4fd0db540f640391c2a073185c97750298b7e1f1280fc24b05f926b639f84f4917740a4588888b135a407c59488bb206f403c5c648bb872e22ec819c95f158345e44d8c843170922ee2e983b911761f8437482a7167d26b6588901f20521c344458ac1165226c44d68b8f077e1f5440085d9171a1fc41cb86b50eca4a6c2d985c10f8a1b745c289530ac21d3491891630f4e1b8419c902d87320f52814cb1111760afc5c550278f4e1bc43ef5025a2ee072a811c80125794086418887504c5407e56081d1171122ee45d8ac0a03b170494d501b8b824c2280cc57d0f89126624c85870bd9404e37487dca02316d42ad85eca01f201c806c5c32535402e2b087a6a0130eec1a883d4a00f156c282500584960992800c5bf11f1235e41488d69fff4b347fec47509513fee04c835b03793fe60a38f949fef15343a687a69feb13ac2a685169fe717542fc4fef90064a6a704c3cd113e45d4704488b91162c427f6c8190a093fae0a38516816f11f405b4221844249f27efc5cf1c113ea61b48516913323d438c8587113224b27d1c6e9124d3e862e584f69f3f13ac2a6876d0a0a239c3ef4f9d8bb21fe42fc4f95813206ca7acc39f1eb13e3e2e085f49eb30b2c10183029ea71ba43f040b781da02da7a8c2cb060d3cee2d084ae9e3b225c40c8f1789061402783c64926813b4e44a89569d9b468c3e14ec78ba613da75fc3cd232a1f12445c2af11163ae60e98a4286bf0d7c24a4eaf8ffa17ea72cc5d90ff217da71fc6b30929222e1568b7290ab0ec42e881550ee6072c18f888b10a9383e41489469c1b200c2fd4e098eda1f7a6aecb7303ae2e22433c49b077e17643f8866f10cd2f564a987c295f3466c3df4ad386ba0f52556cb8903aa290a54bc66f25e12a4e101830495171d4c3d34a89882e189a53fc1650ad614fc52dc597242d295e04c81ba945f15ac90b49df8dd223d24c2c60f052924ee26a89269267255c47585ec921f16f445548f5a3661f8245dc1cd14852266467849891134a44131488391020a1a421c5bd0e9a1f0a41cc6b917691f9e8d587c28de348c44b045379032140229ac4eb0a25141e3ba87de89ef0ecc3b787de894b226424a436991e625921afc89d12ad0d264a98321a4621eaa171c74d22850a5630e86d684ff0eec1a983d484f709ec13f806500c638fa13fc27b1cb20184722427b80aa015c02c8fa884bb015c2188665010e2a5c20641af833e49e20a9c45923dd03a6320864321c5030e01d853123764b5a05dc5970d2d000e0d7815301763abc0018027005a00bc82990e50c8a4d02001c25d01d2000c25e910f01763abc897842d01863afa12ec0e9000612f488780bb1d5e44bc216827b02a506be0a9841f035e1144887825d04f720ac9158f571d990976897841f018602ec7578ebf02a602ec757802d0472414a111c665042107e644b88e30a0d06be20f80bb1d5e439401781530482429c001822d20e2030c07480bb1d5e12f48878f57118220d47638086818703a400180bb01863aba0a9c00301d202ec7578153018701640614153800603a406180bb1d5e06bc013802f21ca00ac7c780291e0e054c829823502a6414c328914f214e1e748b0830104d6082a0d7c0bb1d5e453c219865702a6414c92581ae83c71a9c1c441af81763abc4c2808682af18c4016882d105647648c488fd03fe41341c9824b02ad054e05d8eaf229e06bc88784330cae00b40a941af800612f407441a1820e02220abc65900ae413414982c5075e0a24440888282a70314897411f89aa23d2062c10d18e9030e25e910e806313fc062400d8a120c3c006400381763abc00190e5005e055c79d80531276021441691c10062030c08f81af228a0da44ad81a11fbe071c0bb882f10b2156c0f0411f8062055c05d8eaf1e76014c00190e5005e24ec042882b23120974838811f05260c3c0f1914f0c5e07e40a9835e83f300c40ab80bb1d5e3cec029800321ca00bc49d8085105a476406182d705ee2be20f1c2410061047e018825d20e21964120914e8063055c05d8eaf1e76014c00190e5005e24ec042882b231220b48ec91c107ae030c097825d20e2079c7048e0d214e07e4018830f06660cbc16882931a3e083c111814705860b2c2ff8659221e09ec13f895b229e40bc0a091451f26012c27b8f0720a602940ff82e3023d00c601884a5018600c4853817703464514111893b02ae02ec7578f3b00a6000c872802f010a20bc42c882d23820da44ad855b067e078a111c0c302ae02ec7578f3b00a6000c872802f1276021441691c10346451496b916106d20d240908321214e20ac8c491d904ba41c4074820f0f4209e48a7872514fe3e4c08b4031a14e) (ReplayFast.packedGroup 6 0x16940e2802507c2130c0498cff038a011c2ce85af0386477c25481ed004a0f84928810f09ee089c2334093812603a407f82251ad903a604980e919ae16bc2ce80b9095e107c21c83271b3903fe04980ff047237ba07fc0e919ae04240148057010a20b48e080930b5e167405c84af0dda046a049c0e919ae00a40848093195e06fc6ac80ff1bde111431881191ada015c7928157010904666ac80e919ae03fc6f784450126344c0e181c503de01c41148d81032e068441691c123b21bb49088d9d1a520f7c9ac40ff81fe08b46b640ff9ab203fc6ce81190b5e167405c84af083e353a08cc0e919ae015c0148109010a20ac91584f708a23d5c6da40ff81d2335c014810908723c3c45a822d106a35b402b808481d3024c68985af0b3a02e425785a512220a5c1478e031ada13040748d9d107e197c38980e5886e2572020c1c3038a0102049c0930b5e167405c84af01ca335c2d280dd098603a46ce848d01fe107c22c84571bde378c08c86ec812716bc2ce80b9095e039466b85a501ba130c0748d9d091a01b41f080ff038607142ff8025012620fe1218dee812710dc04945ff93f2090c21b8dee81d301b4021921908a6184c1fe40e581ba16bc2d284c70bfe36040728029038603a4112822d14c235646f7882d0c6247048ec81ff1e1e484416b8d9d1a52181e02681428bff08a4072411b9dae3672072cd6d00a603fc052883f1c0603a45308d4501c903a62168445087236d46f782f31b39039605280ff00a635b441f8e030bfe34e40f3802914c220b441591c123b248ac0728f571b6a260414992a70c0e37bc8fc811b048234a46c080e904723562074c5af0b3a02e42578f0f0a623674074804d1a95260613c80290b5e167405c84af061e0c4c18e8d81000609046f786ed1b3a3b5c6ac8ad70e1a4bcc70945ff9ada00a402991f314c220b441591c124563d5c6da85ff23120a4c18789808bff17fc32c86631bde382c44984511a0a36728f9c42d088a110c6da8def205e378a4c0c82b2456070c7ab8db500ee47cc0ba483f8506197c4c040e583ce20fc8c48211041e0394303814f10252b5e222865915ad24460e28067122148fe669919909ed48ee33a841c9a1b18ac3444a95a4762a5267cc879114933ae6758cf901f603fc6654cf99962040c67c4ceb996633ac0848d0ca47728dc0eb8a4a8cbb10b432e520fa41e4bd28b0c8311201150e3328542952b458454a5239887613da913c6110c26009256dc63115b5363e21584371b1d487e1f084c0a433070c0e283df00860092049c093148536662108d98808307b40208024a42b109427b520f883e2bb631f871f2431064e0c982e715d9482e31f86db0c2a1a52180c04b06014666905843f2331482e66584371985482630e86de9d97016476552078b5e169426051ff8f1e337a8fdccdf19ce4d8c67151f58386012c09e517d8d3e45f28f9c41109ed47be0e181c50c4649ea8f1c059033a021a8eec1c3038a4bea8edc42109ed473e30a86de89fb120416b84fca39b06640d051cb9a3e472643888bf081d46ee0e1837906fe05b40ba81a9065d46de22184f6a36701540bd80809083210491651a5892610fc9164d499a92013c0218cb89a93330c0208d48a33311146c9515d8d26119a0efc1df22b91afe35f86c70c4d38263dd86a50b610c061808e08a3270f7c1f184a88d8b1b1435e8626a31b1d5c3ac8626a2ef185c3058760a2cb172c2e68be0a2c329048aec1d5161d453e8618e93084e43c28a2c42108723982897c439086e3aaa5c2d0cd1d02111487047638f5a2e1227bc4f70ec6489a824caf10985409627585149abb0ee4812476389ee2c443b18d5c9fff48e41814fef871e40127cec0730a893826327820a958316342418502936301cc20e48f98b6e24cc47c488b838e145a3b1c76309ee2c4444589b08dfb1ff437e8ac0970b3b4c3e24b658efe412259fc0dd022d2ab63ef86f1151526c64d885c3155a3fbc5c54a8b86862a2a556c9b10b862ab47ce8b8e955b2ab45b98b29075626c43868603170a15ac5c384eb0ba2151c2e1838f0fb21db470487df06860cfc4af896116a62d9443b91bd24620b2c1d080990a2e051c0d9813b25363ffc897830503ea098c12582a3167d44be3a2912f0cfa1e8a7ffc6ab0d6e1f5c7ff8b82a25f1d5c80a83010006091c10e8782a0a71db47fa4ac1878a1fca4d8cb7307562ab48978ac1171e174c4d8894d22ea1f7c3b2876d170e29fe2ea8a7e93632dcc5c68b29071e26c2560cb73171a2ca41c789b1171a1eb45b983ab129a254c4ab885110322b041a18b53059602645c285bd0e9a414c0de81bb025e05948cf8b86a0a70f0c2ec81c10a8e15ac5c385d109d62254282846f025e06cc0a3816120a6072c06e84c2a25f2dcc1d58b65067e2b065b98b8d16520e3c560476386b61d8a560c3cd158222823b1c4f71622222c3b1910f0b8628bc5b9833916522d4c5c38b8f07263822887c5c31f3938262e883ab1c1143962e18feea14f0f348b887de8ec713dc588888b214e2dcc1d5876316522e2c5a98b8d0d6a465a853c2bd15593ae62e0929c955b3ae45b944f789ee2ab2826c3bf100241c2820c8090bf540f62e1903ca06f16e4455492184962482556c2bb171513de58882b909ee2ab245dc3b50496038437490a690cf176c20c875e89ef)) (q (ReplayFast.packedGroup 6 0x2052018c11b0062030c66985af0b4a1304337870519c606fc8ff4275a3821bb208dc031083600c433a8ce30cf2030c669811b05e61e54667411b806219c466d83790cea338c33c8cbb0186334c1bf8cb7066e0c74665871316d900c60618cd30062046c8cc41bf8186334c13a8040823700c420f80c319a606fc02085a506f2046c66f8ccb085611046638ccf260a10742948ce30fea09d63cb8ce709f232fa08dc03107ce030c669837106fe1d1408d8d49009a013c65a830b05de1a1c5ae411b8062107c78380408063030c66981bf19b619540e181c519961c4c2418cdf0c5a1a2448c91d90062330c1ef82751972046c41989cb0049046e38986550d12245c8c4800f00a22054663811b00e632ec1f78cb284eb030c66987130caa1a2448b9189038607148ef8235044a014465f8cbb102a2f946638077196d00c60618cd30e26195431686891236237448c91c1091201040e282ed12ba32e4658803101b209d424080f909c5120e0618cd319b6195466587130912120c661895d206a32c448c91c123b221a427e8cb890d307141808047196a036401c8481243513f60618cd30c5e0104323803b243613f40ff44838906030c6698cdb19961c4c4348b8a8913030c669804104da122456d8cb890d316bc2d2844f0981120e0208ccf0e8a030c2418cd28063009c02580309067009c02681ff05de32d2241c79523f50bb601d8a63196a47048ec92d70a6207fc66782ed197d0bce29591ba806300c465a41bf99ce06fc67180410186334c3c780c719bd06fe67381bf05e620cc2278ccf0186334c208815b090520ce17981bf083e010434f80c319a6330c317846d0a5212f420a8cb319ce17fc3f2826705221e1c30791ef19760c3c013865900ba0a4c43591c123b248b453084898186334c020825904e609b46588cb9006623f2179ccc719ce06fc20f80410bfe09e41488ad7197506fe67380c319a601042ff827905220a5c65d8cb30cb20174108886d256613dc8cc88691065030e020863f0e5606fc3338f9700820bcc0df86670186331c1168cbb00ca341449b42f399c606fc0618cc7045a32ec0208241197e0c54907427d80de05d20dfd207018708b433580410e5618fc0df869500e6332c2d785a50b3a071420f845508a2333c66180c301ee044465884ab0bea12342f58b948187330c020872b0b5e1674078823904820a6c65c8cbf153a030c65a8cdf04fa12ac24486dc84fb010402282f2837f32ec659805d008216942d784c70d3e09f413c8709047232e40df8aec906733ac4198cb0837f010420f84510822330c67f81bf10d533fe108820f0cc60c3c3c38ce284fb344c2288cc3083e010434f866b0472090465c8cbf037e21ac3758cff19c506fe01d91c123b209f44fc848104b206fa689c66b00821cac8184d0584f233fe2ff8ce699e710dc27b4cd784b2035a657c33107fd2f9e6c78dab084a364a13ac1c504ea034256bc065126d002e032800a94c700c41778a6294c3120436d49f9807618f49144981803a491a4bec1d7156924de332897c922318f45f348b5947a04cc51248598c9201242538400907f11ac27b482f8b4a0de41bf85ab0e861f243f846ed8c5e48b22ffc69f0fca1c84385407b882a01ea27cc7c907a62032244c7c919cd120e3cd8cde85e70714179433b8c9242b20f0c1e11b950bf60b281b685e709cc0684227932626ac0eb89c683cb077c54a41e19b3236c20e4c1d9144906fe395863f0db5055e0e181c5244d04c63318936818b10fc27b40a7a31648a2020c0411b9d024e21384f6808316bc2d280c5098601040498cff014e01241ef81c3038a01b422980250c264d02020c09319fe029c02483df018a344c0208d59195e06fc66b802d0206014c098811b1ada055c0428ebb0676380c1798dee82af029c0498cff009204c466b8445088637bc6f186431e3504c606289248237070c0e281ef00f20092053c0411ab2367431e803b07ae16742d784a9018a344c0f2809319fe32bc0df81c502ae03e408a8cd70872014c042811b105a20bc12c91c123b2216406c827d12b607fc022848909060e4c69484f905be04cc09891f9014e0bf413281c910ea07842f2889682af16742d784a91b3a031468980411ab2024c67f80e324a2096401e8cd7020610e4029811b8c7a00ec07fccf32451031607f809319fe044408c80711ada36d40498cff022204640338cd7085a01046ac802d0cca031208cc5af0b4a071407b8297098103fe0498cff0222038c0e2807301d30a6c07b40e38b5e16740e280d701a201242544041812633fc2d781c30b3a07140f68047008235b407180e923be00946ce84a907c249446da80f901fe043c66b802f266d03fe0498cff038a011c2d781c301d207b401283e1248903a607485af0b4a130c0498cff008e0714088826b01a103a603b807300da335c0288d13020634e407180411ada08e46f786591aaa08d46c040e3808235b4074805101fe335c21684450872110c8f98db51bde36746f18d3900e618cc6898d29020600ac11d91b301c6360207fc0e900da36d4215823d1bdd03a60498cff008e07b40e181c523be046401240418386071407480ff19ae01ac02091df02330f846ce84211b6903fe07481c3038a10b421c8db51b3a01e48ef40e98b5e169490e809319fe011c0f685af0386) (q (ReplayFast.packedGroup 6 0x96e1c9825b05d20b6497753278d6a4c9a54ec6b515394cce1c887c4a66318ec914532d89de16c296fd2df23e109a633a8268a65713ac1f48500a653092c1c98846a64f1d3c3e04d59a2f21f04170c877108e0b841314c9b8d6a0e5c8bc8c9b1953160c3e24c9da36a1a7c9864c9b84960e5c3d68877108e0b646da4c1d983a327460f86b71951307660e86b31ab1307664d8c1ca64b19343b053218042006c07b531f8786177c63087010fe94bfe9808b9e8cff1b9c33f871aa55f1dcc2a687a686cf0d9c16192af050931862ef862719d61c143fa4c4b98c24bfc6254c6186860cf4630531d85a60cba340c5950d0131be3b78c6ea637007c00980d2a633007c06953178ada4c46208846aa5ef0d9c16192f6a61f00f4069530d8c161c2a985c95f1fbd40a639c87848ea30f0c81447498e921d4430453078cd6189a981c4eb0a054c062a68a8aa5ff0cfc62052fba2ea2d9278fc6ab0d6e3c7c5ca495d85be0982353c2d112b90a6614c86a6a467254c1a29232a5ef0cbc978c20d050d497e1d9877524be141a977c89b12b21f02145c28b02fd42ae37490aaa5db46ac7ef52eb8c821d72023c047008a0c0a974c38f04c54b9e31e8d12a5cb18c40ff52e3801e04f2970c30700960c1296fc017001e035296ec5c50d09382e1028e0aa5b7036c9074c9b8d72326a96bc6450c820c2296ac6b504c94b4e32386d8911f223c4a352d1904e1c5a964d2910f814b162ee87f48e0f192c36c42538f76094a381c7030e0e189a961c6150db135163dc8d44a58301140238308a57f171436586848d4f02c435352bb8e7246bc3ad52b586d2144a958c4f10b614abe106832ca5531d943d14e058d6a1ba47024a89898e131423d8a88a54f13d425d52a18b9e1dd4283854f09d605347d44f1b8e8a3c6a94ed17910854a664a68842a5270c0c327830684cb0e5c13292910f8d4a261128304a50f0e5c421447788ee0e2293ec03f027949ee2e286cb0fad1cf61db887d0e793cee09d8f3aa4eb01bc0b55247877e491a938c049250949be1df87ff20e14966935800f2509495e40283d4a30b1ba41db918516c949461db86e90511493e343871ca49719d43c245178ee613ac2a681550a2d492633b878497f30ed41db8bf8a48f1ffc75d52458b0a09bc28251fb8cce47ea44cc4d5076e1ba444c521b8e02486a8f7c1f523dd08860b08220a44f1dbc3d3500b875e402a90fc6730e1548762ef87f30fe21c04675521b8e0a4632637c76d18dd48662128e82a41f0b2c1965207903a1efa104c39f041147fe034816aa3f719a43fa51f9882247ce2ed84c0a3e300f405044798bb611e2104c2090c820c128f7c12f0605478e3348784a3bf004407b4feb8dc63faa8ddc4db23671a1c38d519d89ea16c28cdc3b71fbd05c60348170a33319bc81c8784a32f0efc1ea4945913a251284dc5cf16c942663718288a0870b340908302a07b0df4185503187221f0a814c77f0fe9404e1c78b30a0171dbc809447988f214f2803c6870f553fae3b287f49f2f33e47f74f5d882211927abc7651fd53d4e8d091fc9e7708141844f258d561f241318f1b83ea0c12787c24d0dca0a2275dc6fb1b5539660a381b29c27177c9914e0b82760c0a701c6cb1e3d37be20884c49bc7124c83a4dcf8b2a3cea127c7bb049e0e2218cc31905091cf639e82869b6b1ad412582629b6326c42634dab8bbe1fca079c0f501e5367619f8b6a9b331d6c18246c9873e1b2410482769b1f1d6c1834d818c9e1d6a5e5c3a907562f2a6b6c37d06de0c123a1c2cf0e85356635a8c149aab0b340124d4b8e9a402a675c77d19d511e62d384c088ef11dc23c825681c716742d780e3095d35261d483a71855351616783889a73183c3058788999f333c1854d2987c6487a689d18b03fd343639f86269a0b177c3f64cff8162095a675c7790c4d338e43c8fee99bf1acc26a919b19b71acc8144ccf86fa09da178c2f104ed1bd637a86f90c4d331e2ed84c6998710442a049df876e277a08fc4db023d02ee2d380ba997f10841fc4cbb809e034241ec0fd107932e62eb86ec818710ac0614ac18cb234322c0c58115812f9e21891e2826f16d48034039807204da40ac42b10292d961db8f5290d311d443445498b921522179c1cd05e506fe31d81be83c32f9c0f04a9387862d923d9c39f152506562238194810710b4041463980ae18e23d8c0331e1d1a763d9869c859307ac16447378f621cda40fc1eb103d11ce1ed847294c3174c53045078766141a65bc5d7264532d62eb87e09967170434241e58bc207922ffc66f0bfd088e032822299630e748214767887a1d9a0d7c069035d2bb62e18e5895b7013478d4ad780ee3d7254ec391232d122684d878f0f2e1e5484c42f585ea1222241c64d0905298e1ce903c926b117c49a42f980f20be231bc04f0c6d29861dc87de92bb085c93e45078b9e141a49bc5d907861fc247ec6750a5e1072434d1f1095520ce40891d08fc317042f9473da2ea1f843ee858b063620c2376c4c70b3217ca2a4c549233913f61c8884289f3131c93580730981128e24e84a30b61138e03c844f0a520be2045c04501163e4a244c1230e79120e02684008837191c99a43ef8b4a0de43f993630fe90bce0e88a4a85db01dc44982f2837f0bbc0ff4031808200c43968ce682370b5c37040c380ca) (ReplayFast.packedGroup 6 0x1f3611b940719910c3613d87b90f6e0c343c28ce4861b20ac18687cc90571ee43db87851a7d0c361898187061a24240a28db2861b1ee43db886f10e20c3495c92cb010e1424017878d1b451f363dc87b727d519ee11b827b04720e041bd832d0f6e194c33d8d6b197a34b46b38d71086633c4415922b0f9a1032678c187086606840438cf1005609ac690830127c119ee11b827b047219ec3378dfb19ca34fc6de8433028a061c43892b9117f0684043879d1a0e00ac70e826b060234aa33dc23704f608e41c0837b065a19ec45f83131a6e182c3dc87b50f3a1d6c69d48bf8ca608e411b829310de21c418692b9117e4fb4284940b1b6634c466481872596107c21f8f211b21502e11b840d083e501c21994099e423682a03c41f046e33542128f21198950166d4842719d1242e6b18d2f1aee242c6c55403a80633142188d90a807108c21e8cc8a3c71ee43db91e2a7fb4ff46cb84371b9150066be842f1aed4f769ee8d8b27ff1e7470e53dd8f2e4f729fec43b088236529fdc7971af54fe63cb8d74a7ef07948558a4aa7eb077456493f39632073c5bd53f19b1a1e5c71153d9a7be4f629f7d3ef085610dc6c853ef9b5a10946ca53d9a7b235f29f6c7b70f0d4fae3c28d70a7d31e5c6de53e78a56069c0b753e58f761ee40f683df0ca2189a9f1c64f0f2637da9f0c79d1add4f7e3d087951b154f763c78d88a7b31e5c6f44da19b66366c2138cd4956318bc3168da0954b0e749ec4aa3954a2ac435c8aa2954b1adc35a8aa480c7018c288840ea7b7462c484524380ce028264bc6652485323e1778f6098370dac1b6889305f20cb254fcc1b0d72325a27dd119225a13ec86244cb991e2a7c2658aa2991f13642698c8e9537135c26e8a9aa5c7006497153d9900e1f4a9ebd23520614f564138906a7a71b2c3fb87cea7a30e744028e02a79f0d0c45453cd87723f7a930c7af049649845b2504f921e1d5482745178ba2145a5f3c02d17cd4d361d8934c8d4f0d543534f3b86b63cea0dfc037037d4f2e0168004a07f170c81f476387221d8a824c5db20913e7e2e78f9e929301944a44aad875a2ab2614c3b318514f2629593aaa78f11f40234c2d875a0ea41d38c2ca78b39d421b8e9ea7870c144a08302a7830e5c3e153bf803e04f29dec4c708fa03629ddc5e1044d4ee65868507163d4dde9bb89a6a76f005c00780d89c670af471953b58ab62c52096c139025926ee4dd874d13a938ce15d81e4820b04340828e329e6f3a6c0808f36a76701d493c53b18b4616b426353af8bb614f29d6c4831ad94eae03b841ca753005c00780d0a74f19e431353a580920ff212ac2550d51333e66783faa72f13c473a93971d3d4e8e305841ca7430e843eb539f86ea0dac182539d824a04f29cdc46707be0fd431352c19dae119a929d2c124a50bce2f082f2a73310fc86044f189e2433c21390fca72f109474244f1886610fc85a412d89e204b29cac165241d4b6619390ad1d9e193418446df8c8e4b6436f53938c8219141824205840a013418453918b6e16d45c84ccf809e333a179c5fd05e617842fe8a3685e70bcc512538f8ede2da29c6ce271d2a124c739538b874246343eb53898b6a291a904c5c509510b3e16682cea33b183c90442cf87020b3c8ce538783da07bc123538586ea0c2a9c1c3fd002a189a023c04701b14e060658024a6ff0b2c1e1832c825b0b3409651cf8c16473a9bed37d03ae15445bc537d8aa22c5a9bdc04307f90046008800f01ed4de60ae81b2a6ef075c4c753758b7216d45d14de39bc642323ffc2bd0ffd4dce877911708663a429b8cb7503ae2c4a4bec483060907760ee9371161e07760ee897ca6e3074455f4fff873e3ffa9b7c3c30ef24c729b6c38f07222cd23ffc7ff03c94dae05f8b128ddf1edc16586eea6d319343ad4ccf873e01240268ccea6cf107430b84f4a6cb04e409d80f2a6c301bc038920e9aab46a46aa8388a6bf185c305875a9b3307b40f986250c2636629adc41d09814d662c4858b10614a4e18387391b1d28ae19f8a2a9b1f4a4c6c753578b92144a9a8c341150d4d362e8815503954d2e266924e91530eb44548fdea5f74bec80253498752174c3d7838d04962d944af896710ee4ca441492e905b20f32968d2d112c54d160e5814706cd4bee97d8874a6872d948d58cdaa67f46ac3e2533d858a4ca299dc68709ed4c86327875c9e3f4c8478f8626a3bf019c8ef80a0841718dc105864b09514ce68488faf0a2241fa13ed33504f9078e00f82d103c524ae85582ad12554cd600f801901ed34368d08d0d0b613c7e4c0802301ed253e25e8462925742ac4a7892b0bfa0d74658494fa15617f449583bf20e22d6c5d88b31054224ac1df8baf168e092c4a786e31b55253e35a8397129d24ae5d990ab055a24ac2fe8baf05420e745988f1f04fe2dac5a3824b0dd20ecc99a533783822c6299ad00b12c622044138289020a1c62977c597253d465627b83e9219924ae49590aa8d4f057435350ab96f6074c58c4c9ba32a48da495c2ad0bfa0d745d88b310bfa2ebc8558c9b12560ef48388b5a92570e5c5a3892b16d542ae2fe83bb20e22d6c64dcbaf0d6a0a845a386e9076e42ac64d895f125a1f743cb8716a4bf055492f502d86ae40b2495c6e90f5e1ad4125873d10ea24ac802810b0e3142ae8558c9d2151)))) (q (q (ReplayFast.packedGroup 6 0xb40c3808695630e5c35a85b90f892a9632387c92505297634f930d0dad24762e18aa4921719d448948bf9b1a1e84700486f8b4616a429d8cbd19ca332466883150a16319a41dcce10f1e1e6c67281a119a120ae6eb878f0f36376c0d08dc880bf017c9ae4815908a46e432b871520690a463dd87b70522487a3e6ce010f1e387a383c82b19921094662467b8bfa0bcc5254651907633342198dac8c9f36cc6cd84211b9918e622084291b6518de07e8a5c8c571ee43db86750cf5129e2538d890f3635f22bdc7bb0f720f849d3430d8f323782005c225046a002a0d0c7b90f6e068212ec7b90f6e492a0d0c6750a521e0a0cac43f1b29009e6968d9a801708e40d08195061a1eec3dc87b703da002c01383e10c4e193c6fb825d0a721e0a12ec7931bf5009e11c81a100164f946b58195046e36cc6d0800d1bf64f8c315400b8af6068411c8d6b00ae065418687b70ca6182c31586750cde36cc6f980270f0e0c3c14988712572002c67e8029020e08dc042841f2811002e6f98db31e323444005842d1b99009e284852d1bc20674218825d0016009c0148d1119fa09ac08892848c57068411c81951bf61ee43da8d208c03174c6ae457b834208dc11c8cd4881b14b43c1400d8cca01943dc87b70f0600343c243f18f761ee41f09306834306541868237034215ec65e83f119890fe6088926687e308dc1fc8cc90f42334429583f10f721edc20643f98cb208dc212879719ca0fe43d090350f3a33443e68ce119d214b40ad8cdc87f3109403283f88af706840ca830d0f721ed43d087970f3a36042bd426987c209a22bdc7b90f6e2ac46f38e1d1c3e35bc296826700ae1e0c70b86751b7620546eb44a78f421e746f341a18ca206543dc87b503421e743ad8d6e834315ec0d093e50ca206543dc87b50c5619bc3ad8651009e1004253879d1bad129e2198601122e1e7470b87130cba2b0468184a71c0d18ae0d0857b032a18ac9ff86510f721ed43ad462b88664d3a2bdc651032a1ee43da875b046e1e7467041a18ca20f7c11b81950f7616b41c385a30b3607b40d08cc904d20fc63cb8ce4834306841f88db70e0e1cb46e143f18342065432883df0f7616b41c385a30b3607b413483f10e0e1cb49f843f18f2e000a0d0c195034221bc2d1865103da0f7c2cd87bb0b5a0e1c134879727be37a20d0c19507e24f94329830d1ace015c3cb8dbd0cde36e42bd8917123a462495c82930c720c3c685862b1b5e111c0ce81a1011233dc07c826b015632ea315c7b70a5a1e1a2bdccf115810fc69f2870d0e0e0fc46db870f1b7219bc9f443f1a7ca19441ef87bb0b5a0e1c2d1859b03da09a433887971c321c3c0014195861a08dc6608d6307e235d49f2862b1aee19ac3388d7f1b0a18dc9f286711b0a19ac6bf8077009e0f7c0f6857b122e24748c492b90c7234244378d7d088e06546918121004a02ac8e68cf490df113c790457ba7ca19ac6bf8cf10af518ae31582391afd18ae11b8cc11ac6015c219862b07f215ea316c029021202122bdcac11b061c1c3968d8c87e3358c2bd8d77047235fc31782371982109c332805707e218ae38687071b061c546bd457b8f761ee40f683e10af635fc32293068af7358c1868237198215ec6c5866307c210fc31586711b0a18b481a86378e1a1c3c3838d828c5b10fc0178057123a4ae4042810d1af518ae3dd87b903da189c103886e8af71ee43db8539081b19d43c1430d846e1ee41bd87b707020cb411c830d1982358c6bf8d2f00ae19642bd8d8b0c5618b46ba8637123a103495c8d77097219d40c4878d0a5235f231bc7b90f6e40d43868707235a341c6c1440d8cb2015c48b891d231248ac95c8d1f081a053425c462da7ca19bc6c285a303da0f7c2cd87bb0b5a0e1c32882691aee08e46bf87b90f6a18b46c4863704064c82316c62d018635ea31bc63706e61ed41c08301252518ae21f84331aea35dc33a93e48af708dc1868cc11ac6015c69782391afe4b1c43892b90af618ac20f843f1e4235d2315c78f1b120c04691802b192115ee11c830d1afe358c69792c72312245c32c8237198209b43158d83088a15ea437c7b90f6a1e3c9908d888c5708e41868d7f1ac634bc963886b238208dc660826d04d6360c67a886f1aea33c43158d631a5e4b1c8c489170eca19644858689117e341e3878d8490df00a431591a4861b08e4186886f1a0e35ac69b8057249a061c43892b91a56366c01780871a5b10e46e64d2b84721ee43da86511a431e4c3ad8df69a0f1e5c18647078f761ed438348bf8ce24f946ca486f847208dc3cb8cd48f9b1eec3da870d0e1e3364383c26d0e0d0c3611c838106f60cb411b87b90f6e0c343e6924b19c91f361f087bb0b5a1ee41c385a30b361edc0f687cd1ad634b46b88055030e19d413493e50f1a193c6b285291ade12e46b4886f10591f3602b87cd0cea37ec69f8145030e21c495c84b91b4622fc678c41f1e4112e621f84b88f9b015c1f087bb0f721edc0f693e50c4e193c3e693ff0f1a14a43dc85a30f6e16a43c2853e8f9b1f343dc87b71a6e37ec6cd8df7030e1e3401780870a5220b46f0886fa3821d9a3e6c7b90f6e1f346fd8d9b0f1a10f42948de08f9b1ee43db8447087e368c6cb867b8a521e32186c23907020dec19682370cf64f941868da10f9a20ae219843f1b21) (q (ReplayFast.packedGroup 6 0x80433585470f761ee42d1859b0506189c2f98222850719043c88e1e843f014410f866b0506388a10fc0511c46087c141c7951c01087e00e854700a2388c00687bb0f72168c2d486431302189c9c1841d196a14fc1118245043d088e3db8a0513fe1dbc2b289f302ca260a028c4f7034237b4028821f99d2110c6ef4051801a01441228e0080a306846f684f70882377a006c00d1b1a01448f18e230f2637cc70f40519b1a1ed43db8e010f3a4fc495d8e1e801b087c1118dc305f2003470088bf27e214a46f6400d843e07bc1118dc30af619e40288d8d001635840068ce9005a0dec1c086410c86387c6d4853110ca22cc3b38ded0c0a4f241984223843e088c1168e00844736340058d61001a33a401684330c62088c6a18ac1105a47646f481fe8447087c19593f0843f0c3c6c6800b1ac20034674802d06f61edc1c08d73065e0cb44498dc31a3e21ac43891d9257214c45f38e1f1bda37a429681ff01d618c470040519b1a002c6b0800d19d200b41bd87b707020144187821f044635cc196816900ee370c68f886b23b214c470f80eb1bd24b9470042238436014210fc37b07020cbc03a833080a336340068ce90f761ee42d185a900a201e403a8dc31a86088c7118545062e1444633821f280a10cc4c086431c01088e3dc87b7249101460288e23044609746e142239ae636342d685a308061994111887117ca350c03784c2844735cc33280511c4636340058d61001a33a401687b90f6e4ae45f38ded1c2e387c298885d2312088c5f28d4300de14b468d878d050619bc70d4e178f6a1edc95d40519ae601446c6800b1ac20034674802d062a1bac43591d90a62387c70b80771b86386497a4e179b1a002c6b0800d19d200b46b980510dd621ac8ec85311c3e21c495c8d431582061c0408e191c2e370a70cd3052809385e0398d1b0206377a206c7b906f61edc1c0832f065a19a42064df38f721ed4320875a9bd3002c6b087b505ae0ba43708e1e9b7b00fc034819f0141030e3058782801b36346de82431c024fc46ef800d045635ca006c00d0f4237b2006c00b1ac218c41928dc30186386c337800c9b7b377c1218e01085611046e18ded064a4fc26ddc3bf25892f8e5f18b309b731ed43db880c9a9b35340024db7803a03249c04daf9e8638dc0bc8e409b43004c9554d918e724c72696cd2d1b223bcc2458ee69b23124424990c09a5b4464780848d21a1341e9b88b949a072cc435b8bae97c72c1c0eb8b26955b0d3c5f149c78a2242ca254c76d1559007600e84a91a06271a664c81911a12e163a685bd1f3d2a6e26b897916c927562ec87ec939f0f0c3f94971877625c24ddc34b23d126d62e58b64935725e47d049938ff639524b8c34b1da925be1db92608e0f24cc558466181263a52311c6b713bd187e33084f68c3310ac2228e7087c3033425543df887213da0edd1ab2001008e2de84eb0266413a00ec1db057626ac69683df0952271c00e80230ade13dc04c83e087bf34b40ed84a9138e0074011856f09ee0f7c30c87270e4a1c1a30cc09900450f860ed83e107be364439190cd21f6109c74e44259d0210947474611846e0012254c97112dd0f8e1cb8227a67e411a0f0c5df0ebd076e1f181db044e443c2548d070f6e184431181e11992273c4da89d50d661d6c4dd916283c3186430883e107be167481180230ade1a540f084f68953187c30886d70b8212a24b8c2b92775089e4b882b9044d25ee4bd899322b61e4c85149938f1e1e74858497ba15e45a43cb9158884b109475540238046264a383d12f17090f8e30f861907c6175c3858707054e089a383c3e30bae25c21f1c6190c3e1c2c1f083e3052e130a330c7071b41076e330801d138e0f841ef8465013a027c0ed4971938e25be4b781d5132525a61c88cda83b725a44bd81db12e125a60ea81d112d1132e26584d1153536461f083df1b22453c2128dad886639ca6c8c3e107be42cc67b90f08fff1ffc75d4d8b86960f526c0c753233d35c670787aa9a130e64684449799b61acc4aa88d3092d359e1d083069acb1d346aec3911d9934ee1ca91a3121d34a604d81bc9a130b2c1a5830699bb0b2c1a583bb065912a630f861107c60f7c2549221095525e68fb85ec803b00746948d090bf5008e4d581cf12f1007666e85d707c200741f180230986340c14b80f69a6316942fb4cdd9a52186430883e107be337434a4d298cc20f841ef8462997b46ac27e466189ee34c465e8661048634a2698c661086a10ec2118cbd07c2090c8784d2d92de074c4c94d2987c20f7c69490b7088242ca694c42f0852430a330ccbd07be34a412186609a57170c2ea85f29a530f841ef90b5197a090c87e843721dd198633090c1084a445a330c42b0842433a031c66100c513c62788431088e10f485b4d238bba16c2685c423085e39da65eccbd1a15348621d8e869a170f841ef8d0b1cea3a142108e909a170f841ef8d0b085a10e485a4d0b87c20f7c860842721dd34263918d029a0f17048c94d038bae34a267ac5d70b6132f665e83e107be33d267bc43f243133d667a8e71085239ca67ac43508463a0a65ec43d197933c61a7939499bb02742324cc98be217bc8d04cbd87c20f7c2218431216532ee30586150db502160298103088a0212560c055158103fe02c802d01fd324631886889583) (ReplayFast.packedGroup 6 0x1a41bd8381065a18ac12e88bf02360bbc21b93fa85df22fc9fc425d80d20dec1c0832d0c564f72034c3810ca219f432792cf00860dec3da87b700d20cb49ee87b90f6e0972034c1a700d1097641b8784834313dc0068195004e00dc0d0822b0ca108a697684fc844716f482741a18cf20be41c0837b279214a419883ff0f6a1edc15082a51019046e6d184371bb500de01381950f7600dc0f7811b27b2129c485825c8237068401b81ef004e065400582231aa635f46cb825d0af6046c41693d9112634cc560822b19a1046e0058d53007618c48e091d903fe046c3238228844700dc0138195044609763dc85a30f6e16a449c93d88447009c0ca800b04461e846a34223806e06840138195001a07bc2bd87a10c5235d401d822304ba1cb43938d831af63614245865517d1097601d82230c521ed464982911b0a19543cd903517d2362448c864723b2360c35c89f884471c341488d850e1e1e6c6c186471b1106860ca8027006e06843a284a6834307bc0d08d7d2802362421d857b0c9a35d20d0c7a11bce4ff400e81ef0f761ee432686270cee4f6201bc0270cfa06540058037048d064e8d58a60828b00f49424037806e0af415d85a30b3617d49fb4037804e0654006800b06e61ed43db8381006e05140c983030dc105160d087bb0f6a088c6be8d691a66051443591c123b2484469289411b2e00ec4fc825925a608a66f288451b91088e3d0822300160e041b983030f6a1b82111c941247235d20d0c00b1a8e1e846a94193807e067c0344037832a129c013c027048600da08dcd7d05d2379a043c0870236300c3598c0682371ae435a8c52810f315460486b718b900de013800d032a00dc0438cd119821cbc00587b906e60dec3da8381045a046c67092eb05020c0c334866b12820cbca01886e823733443cf8cc0810f33046f9822d19c210348f1879319c900de013800d0e5e06543dd87b5045a021c6dc840d1be60ae415691e3006e046c6c48d6f1c3a375c7038315021a2a3454786b514d1046e6f9811b00160e041b983050f6a064c6ed810d1501064e01687931ac635ec08681311a5e40bc4a48d768237002c6a38d5b0f26357a043c027001a1cbc2d1859b0f6a1edc11140378c7e1ca436c40278016065401b824709ee33540438871004e07bc2bd8d7f1a6e061c02a800b1aae00b41bd83810c9a37dc2988865257202046e684430206378468884e3051e32ba043cd7f010e224c17c852b061a37ea043c00b1aae33540168d7f0f6a36cc02c8871032605dc043882d23b214c46fb81a11b3618f408d41a180161ee41b987b50702250432683030eb9064e4388cd50c3e002c1b983810342064c4a0830523cd064e0058d571afe0dcc1c08303032506860058d571afe0dcc82181210327064c69341138f621e2c3164037832a003401b81130456002c6ab8d7f0f6a1edc6b58069002600fc0218d271b36244442e9189245606840b882291bf61bac03287991b664f9c6f042298a12224c2968db31bc2108c64b41a19ad60dec1c0830f065e347c4498db280d301a405082bd05722032089c00b1aae06546bf837306f60e0469b811305ae0c1418189411b3608ac31e803b065a35ac03081ff10ba462437589091bf609746d941139a6e00dc0058d57032a35fc2d6837b0b360e040d082e905ce37dc6938941007e366c115832d1ad60c4c11480a1022604546e68d1119fa12ac0e3848d17ad08a601f80190281068601b8195045634dc6bf837b07020cb46b5831303062ba201bc1951b9a002c6ab8d7f06e6168c1bd859b070200dc0cf81a70606349c6f085f505ce17ac6288639112637ec1158d6b065e0c546204037801a00dc3968727276237c46e6800b1aae16b42cd806702260ac4152926b19fa12bc08581a0806f168c27b8d37032a37340058d571afe0dcc2cd83810452366c01b8de10bea06dc2f58941060a37dc1748bd118b2071c26d8d1102262a0a01bc19509ee08a46cd8d370016355c6bf8373070206b496783031a4e37dc01b82e705de36cc0058d57045635ac9ed853085df34dc6bf837b07020c946fd8331062e2d3a114cd371b9a002c6ab8d7f06e60dec1c083e7086a193c6f08325035a37ec19883031a4e0c5c1738bcd1886071c26d8d11022629f20cac19509ed0686248825f14d5065600682410452002c1b98381032a355c6e68d6b07a620ac11f8db910e233540d08439021a00b46fd8d9b026222fc69b8df7035214ac9528d270616063417782bd145120ae6e68de1088608fc66a4195847e20ac45f8195088a10dc6624195832a3332415c6511076111441548bf8f721ed49b4464fa7de193a438c6511b9a33542168db28f9b195c648478d8e4232723b3c44509ed046e08d81fe8acb1d4c0ff4283887a13da111c5f5101501463328065239500360288e0104820032028c05119d208fc006405180a2370c10fc43309ed014600e87bb0f72088c0288e010cd6190c313801526810146111821f1bda0144711867d09ee377c2228ce9259e1f32111c4f71b52088c70084371bbd088e6d4822319d210e46ef4223848a003210fc0511c46168c1bd83810b52151c10f8da90446350c29f850f05f235cc19b831d18ce10ec21e8e0102a633a2111c21f1b520144711800d0f2a3804111843d048a33a2111c01d00ee014471187951c02))) (q (ReplayFast.packedGroup 6 0x582315c0150c55189600a86c48c4300543bb461b802a18b20f9c01503e5184e00a8db687e300541f8401d802a00722d2c015273515ee00a857a84d3005413444a7802a129a206c01508190ffe00a83fe87f300541fc4381802a0e021b9c01506e50c5e00a831681e700540794315802a0c521b3c01506cd0c2e00a830a85df0054177425d802a097225fc0151225068600a81a0832b00540ca411b802a046a012c015004907c6030865a83df005434f866f097e34320f6c3b72305066e54187ce8043092c928401b86f216943f94015930600540cd929b0b86008200ac1ed131e006c0f880150222066c4c08974802b07b400d85c523aa184c00a819b12ea498c2b7934083db260c010401b83e20ae400d802183de269a00dc01b0ff2066a00dc1f1054625cc4078973136e26644c485c312e6005430d8613003618940f68975242e28bc2b787830d2a0ff420e84f7270e35341aa8021140a000a010c021002a03644ca861b0c4a1e0c310870b13ae2814785499584be26524dbc2af03e126660f886210c260abc36d4989930607c404c897493070ae40f849818bae186c00d92630ebe15ac4db4973857a07c2444c39720021ae4444496b8d6a139235ec6fb1c2507c635e82bb03e11f9e2dc8933121d1afe3f393cc83e3272c4c189d10d7a260c0f8839b07a225ac15086130c421b6400a802101a2186c3128f1f12e63cf407e8f0883e3260c310861b0c261afc4c482a1130207c48d4870b055a1b644ee89eb1c0a276a4c0c9830c42184c4c08041055a1b624c0c98113130a8435f896b0c42186c30986251e3e266407081d5138626244008d1903e12626310861b0e1603840e689892352275c68a49898b36003468b86e915d2262235fc96b079e0efc1de89ef0d7e075426e89eb13ba2a3c4c0c2ad130127be31286130c42186c1de8f1f077e2f341e7896b13060ab436c89ef13d627744ed86e90d6a457a4f7c015004227c44f786b51e7a03f480e80d51e1127c60708f3f1e7a1ba435a89f098bb0d0c6ae4c598b8a1f5a20dc7c9083505c60d3817098ab182c1fe47cd88661f3201bc42d006d314e2dc874f246a22aa628cb1d121e2c52621d29d1205167e2188d0a886f10dc67b40bb8b3e02ea1bbc7f706ed26ee1dd89ba80bf10ac02f42e187260b8212dc25f04b50d9e3da8f5286cb0d941b34c4186ca4bda604c39d207d301e0e0934883c7070c0f143818bb60e02601c33b199d0b3e1bf82ce97d30e4c99344a78786129a5f3c3971b6902ee2d580ba83bf077c8554bd786b6382a18bc3c3062d2f462ee8993873a0efc3bdc7fb0ef6264a381c7f71c0507ce3fc870283e307c40f987b7077e0e225e6c6210c360efc92a4ae98ade485a560c2c524bd25d64ba89a6954715bc2fd498f8572260e4b58983138607544c74a8f8b96277a546c569198519462088650951315a490b4a8387421d8253ec3e50b61260e80688071305275e4cc89cb0dd2275a538c1a5036214fa537d2d1208d29ae26684f693e7167469849bd817232ca4a4c34d129126de2b7841c83df07bc4bac975039e263a37ec5d90df926861cf8276933b16f46b243a78b7a1d342a693d683df274453789d103de26841d3833f1aca26da0f7c35513a2263c53589bd02ca29c44ce81d7138627cc1c881ef03e62a4c19989d70eca29844af91790f8616cc5174a7183de0d3c907836b1b3129ae4c7835514d529be2de89b694d70eac4e88a6b133a26dc1a18d3a94d72744309862503da26dc3ad85bd09d613f43a6854d0612254c0978fec94d315a42fd4a298b8a4f4a39ec7af04961ba439e4a0593421dcc4de49ff886e2fa24f9c74f13a1066e9bb89c2833327cc0c88199033638da4f9c9f31cca063c71c49f3832e06347b14185830a27cc0c0818d1e8927ce0c28e3902f239220c2c1910332061471a498381f21af635e898e93031ad44ed497393a21ad44ca46bd934e074c4b546a9901e470a2d0c36b06590dde35e83770fe616542d091c306de1aa21bbc36b06ee470c2cc86a88fdf0c543f74949842e47a249cc0bf166d244648890970f224292488c7930f32450a485caa314d629bc3598a70917f342c7384871802e003c069486f8bb610443af484582aa0cf43b983b1232120ee165834f060d20de3d685bd110920ae1c693ce8fdb19048e3477b8c5a1fc23bbc77b0eee046a0b8c171002631a23eac411275d1ec62ec8801077e1fc23c5c3e909291d762ee87ec8e0717642e187f10c5a1fca37ac74f06864f5a362c7050e02046a089c4390225029e0168057014e0a4a040c0530202065c04046bf925625ca33cc11912491946579929e8c9f10ac26f88d926b918e621e8ed08c5b19bc8e1869f032918ae34f8671023504160828f3682c305740b08db68c4f177c23d8701098d187e3c486ef0f05168e0248859080219343eb401d803a4e2a2bdc01d26c9138e00e8d54894f0074630440d803a4c7a1ffc01d0e050fe600e921a870300745444373803a1bd218bc01d243903ce00e80f2862b0074675430d803a45f2185c01d0d890bbe00e86be84bb00748c641a1803a1f520cac01d23f9046e00e8626804b0074012405580aa061c040406984e60fe201bc10318e9009e3328065023e32fc648400d801a06540138037034213dc33e800b06f60e04034811b11260cbc9f382468237) (q (ReplayFast.packedGroup 6 0x491c872899113b2278c4e948c5918a26dc2e38547032226644dc89af12da261c4d388e91192276c15f89cc93c7174c4ca49db87ae0f644fb4999925e23a446489b70b8e151c2ea819107ae0f644d989af08922a9c3438809139924be4db85c70a8e17544d989b9134e201c55348c5918a26cc4dc892f0b8e151c4c3899911d2269e4d389d29333318449785c70ad6151c4648c9712ed261e2dd89b70b8e151c1eb83dd07b6298c48e86ab0e8a319a497c191135e231426789b2918b171c462856b130e07344f148c5890226dc2e3856b0a8e06444bb89af13b6325c46288c704de24bc4d389d314c62664355924e934f0f5c1ee89a693b706444d785c7136e151c26d89cd248e4f444ec899113a6174c0e08994894b0f5c1ee83db0b7e12922e3c1f91352171c4e189d88b8f171c4db9041139926de0fc89a88b8f175493185c7136d17de2e188070bed26de0fc89b10f5e06441eb83dd07b626bc4d989a9099a403c4c889d30ba6129635984a4936307044c845c78b6617dc0fc85c7100e26a22e3ca0513a50d7e1ee83d90b8d07e64d881f906be498c2a389d9136e26fa1afca9324c615ac4bb41f983f20d7c4ed910f1419276e1af81f918c228242ae89da936307e44d9435f86be151c931435f95060d7a461d1fb0d290d7e88789d283f307e44d88a13032227ec4618a0115da0d7a4d8c9fb11863aba376c7fd0bb21bec7cd86ed0be6496c33a89b0910b154c4424a078b8628824fdca07142e324c4f181f91426230c0c889fb0aa628442b389870ba638345178a150b662f32649c191152f157427b4a018aba280250bc1f9139a26e44ed88c3142d288640185f6942f38344e94a07918607e45108a17140e38346494a078322157450348c3918607e454b8a210a8e285c4ed90e514452a5e6578a970b864c2254bc547152e26e24c0c9811ea932be0fc89cc992f0f5c1ec807f0895324e4ed8a229187151c461856b1926261c0e789e2992707e42ea89cd252a2a5e4ed89d29187151c0fc89b71432230c4ed90e51435230e2a388c28ec70fec856800f27450d7e50989db143d07e64c881c103f2174c3b189d306be16ec2e181cf242e261c2a3856b118726dc508435f932207040fc85d30f5e12040c883d707ba0f641ed88971302230c466895f208e2a5c24a870f09ee11242a3835e8ec70f741ed87629923010c03680a098eb0f5c1ee83db0b76152c633c49519921402630c19109ed2a5e0c88a6a83f32644240835f0a8e07040c883d707ba0f641ed89af13b2133454989770ad626e44df85bb0ba207e434389d308921fe446188971bfe353c6d34a93839e26424fbc68708910d7e1af89b313ee174c4e98aed13b127de4fb8aed13a527de0e0819107ae0f741ec83db135e26e44ec84cd0b761ebc44a889712ca230c4669047092a1c3c2ae844886bf28141c8819107ae0f6c4d789b319b61acc266835e93eb15a454485fb13bb170c40648f391e6229a4e5c241047e11b24dbc3ad110b0f741ec888493171db495a8fde910b1db47ef85cf256920de165834f15252096442930a8df3165c3ea45c7930223bc28a45378e9a20920c8c191132107e62de854d0a6d06460c885c3136d06464ee89d30df206442e989d88323171c0c881c103f226e20c8c1c10322272a37cc7d90b8e073c4f845c7906e1be42e385fb101226a22e3c9d30df220dc93185c683f31eb41eb83dd07b616f43a681f88b8f175c4fa85c713161eb441b81c107ba0f6c2fa85b3110a257c4d489cd13b20a9c5b2899a931720dc2fd87d913e1171e41b85fb0b8e17442fa85970b3227dc41b85c70bea16642cb85d10ba617ec4c58a1d08224a7c8fc88730a7a03c40b28a9693eb20dc90b85fb0b6627d463049f790022f444fb4c618f5a07041eb83dd07b6225c46689b312da273426a8e3e8df320dc37c85fa8ec716fc359876298a3225c94c4bcd8f5a07041ee83db112e22144a6895f20621e4453046f993a631445e68837242e16cc2cc85970bae0f244068c61082247e494f88730a7a1c8c37c894f08d6010c900860f0f0a05944bb4c618f5a07041ee83db1422287427e85d31da531465e68837242e16642cb89bf17a347e43f2929e979b20dc90b85b30f5a07041ee83db0ba2225c4a690310e9a26e2547c09b022d2a0e4ed89b8940b16fc4d949f58ba627c64d489ef900227624f5c1c113ee284440089950ba628724eec8370bf5276e1eb83dd13af1d342de882509f927460e089cb932a26e24e1c8010bf526de90b88378ade20dc4bb49958b7a14da41bc5690a8e26fc0e78837132a27640d089a8932b17444ca91bd12c24f324ccc9b327a2273241bc569133226fc2a385d1132a073c8de8961136e16cc41b89f520464f3450b483783820f741ed883713a526de2e881c113021eb44e949a78e9a16f428049998ad226642e889be933323bc2a38995137d14de1eb83dd07b61eb43a685370b2526561ee83d9029614524c9c3992479263e1a68f50887f10fc8708427221910fe21f8433217d26266288b0a93070b2c6b3498187b60f7444249758d82046a498c71b1262411a4b9c0730401244e2e187d68fdf010c22f91ec8f9f011498c813c8ef70e3c1e64015877e0e742e28014847b0c2411e81bc8eef175c0ac4015802a1dea362c0151325196e00a8bd08c5b00543f74161802a) (ReplayFast.packedGroup 6 0x300e2ca92f88ea317743a84bf789de284a5f5c4ef09452f3676b93ac9727183c8d748af882222ba0b5d2ad10e205aa2a0c54109de49720b5d31902d522c630588b095f738243854aad8b5a47e40064a93872a2dfa21dc447087639ca0acc373082e056206dd2ad01b52a0e856864d180511e620884788d9340f43644a2d8b8a0072515c5b516ed27862b689e0944744ac3879130944312cc5784a1f8ea628f250ec391149d286e89b909314331e4c89c4a1783864ac250ac043009a06d2509c475098221a43124a118b2e1a1245ac8b5148d283e23584650c861002506ca2b1459282e1a393509413132c89049e188222782234c2471dae11a2502c56d0d26280e04f931094034a3c626874d188d27f62cb8afa93f7297c52c84fd14c90bc61be82f08d871b4c361811a93ef1d34282424f849e1b5a4f8d14f086e36b4859443f875a0edc6144425887e109207dce9d1e7203ec77e49ef82ca2ab20afc16302bd27b62da85b717d527ae2ad8a4693d31d4c58a49e78bc2279615693f693c7404458a415f82be00924f0c0b302c611e2411c58504451826411860893b740445bb49a9919a260440389a893b347dc4da49d385be458231ed2711ff9009e01d863d004d27462ae87530f5527362ae87530d0e35c24e2c0190839257643b838d0752092c4ae93288d631cfc09484f48d071a0c358871c937f321c3b78c5e9373329c3b78c70919b23345d549b78c1e400a4d9c56f1f1d23364c082a11352234c4c08a49119a249c5a28b17175a170480e8ae910122e1c4db8ba8919b26a44c08a49119a2d145d68b93162e038446889b2936f1ba434384db1261233624d86e3168a2e4c58b80e1119a26ce4908ba9056a2cba4c0cb79130229224d8c829135f0cfc91b49a993462e9a4d3d2911229268e524899f83aa2c5a465c4db249d11ce23988ca878b0f143ff499ba71e2eb24cbc5bd26650fd61fa8ffc932b1ee48f54749875a0eac5fb419183221d22410c1911041204e0c8881291970644465499183224d1a304c1910c1126060e98b1691a7234c56349778d0e1ea24b6ccb31e0e475a463ccb3118e475a497c00d0975249e400901c91a729240e68b1691a31ba4466c6b309aa249c38c836306c24602463c0111e0d23161e188978ffa3aea442d119067643023a1c3e70a01160e8bc87ad266648bc2c182e08c3f351430f47318e9a2be2379c74f18b91b164b893b31375186e1d181f28b8f25cc39845938722249a0fcc3c30efe07e22a5c64d215912963a28982892b02e4355868486cf13bc3a1401b8f6e1fcc00d836b06ce16c435091c286ef1bcc1bb43d9882211d48f941f98bbe0f620c8c1f9032227120fcc1f90ab626e21eec7e50c350f6e12581ec87b31fc43fa86fb10210f5e06e886e86bf326c80041f98322271424a8191138a07e42e587af07ba0f6c2a589a906be26440e085931032269c4dc435f832227140fc85cb0f5e0f741ed835f100a27344c881c1112a25940ea89b512da0a9c4cd435f93620e740c889c503f2172c3d783dd07b622544b2835f132207444bb827f0ede268a1afca61132107e60fc89bf032227141eb83dd07b20f6c4ec85dd132207042e6854b13520efc1af84a513a61fec3f889b903a225dc2e38593103214048388753133d171e6e085291bd512960c889c5132217344e8435f832227142d985b90d8a274a0fcc991094a07e446289d883f3152c4d483bf038212940c889c50b9207e41ee83db06be051c0aa89a306a632c44e987ad1302225c3b2894d1daa22ac4cf435f8a9626a42528191138a17240fc835f0f5a274c3fd8cb11bd606a46a0454b832227140eb8990894b06444e284958b6a26e20fcc1f912ed112e19c87a6802b177c00a41f9932206440e889c48323171c4df84a513b226dc0fc89950f621d940d08885137206441eb83dd07b20f6c4d789d30b7a407492389b3139a1acc24a8c75119a23443aa88ed118e20644cf85190896140c826817b12ed1296442901d13c6152c4e989b31362278c49785cf0f5e07e44db83d707b6276c25288cd092a1ae44e682b5132d152e49781f913720644469854b09ed234e4db891d0e8a298c35589b907ae0f741ed850111c623a44ed88d3038212544f049e3910a26e42dd901d1365265644285470bf524be2e389be910b171c4df8885136e201c4dc8191135e274c2a585bd118922164f789b683f326dc4dc85c7032207e42de892f132a201c4428a1a932b07e42d9929a925f26dc0fc85b3204626e42de85bb144624bc50741f983f226544f889b7100e26e42e381f90322278c4fe8a1b0aba27ac4f249e3937215344624995832226bc94d85c7137e17ec2a38995118b26c446249958b82278c4d885c30bf6151c4db8995141e28343d887ad0eca26042e889e0932b17044f189b10b8617ec2a384cd1372279c511899513d9279e4db87b1248e1d9450f87ad13ce17444c049e3936e171c50e8a0b099a491c50c49958ba226524edc3dd07b61ebc2e7889693331fe48e8498187ba0f644c04885940627a41dc8884930f175c2fb492f900e4072478c6870f4523163d783dd07b20f6c2e7876d11e1171e4db85d503f223142e3892f11c620648ba8953136626e45538807101227c44e989cd0b7a1d343df8711208e26422e3c9b7118a171c2a38191137226bc26689b1139a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42a41a183c31b560c5c371862908f2081c82a802d03fe219495c8089099a44c223ccc5b180a309c2c9824b099a2224044802d1f31011e157804688e315b423c43e38eca4bfa023c047175d0e2e414838386861dea023c2a3008d02f60a381ba808f2ecc0238b18815b0d0c91b404783b6011c5b58b4717c6340c2ef838f07560cfc91b889f11422294428887d10ee209c802934b01722e2404d8a8f01ba4a2c9a686e3174e10442b691f922d61194235932f0c861882023c3ab17c6340c5a380bd01723fbc43b88a10ef60ce41a18b5b07420b2c02381c5015a1bba05ec24b07560e0c5ad8343017a3e5c3bd4383906e0e84165834f174e2e7c2e885bb0a9a13ac1c18877018247bc97443838756214c496934b1712026454780dd01da03bc0e58e5902a304e409d8024818321dc13792e91e36141205ec0bd0182177c12589c107860eac1a1877b113e228445288a310a221f40f58877104e48c4974934b03ea2e2404d8a8f06aa037494582850dc61b9c10687510fea091c5d387650cfa17443d281cb032205440308820856b1c041fc86250c420d9a126c47b070507ae23886e50d5a093434e41e983d207ac41841db8bfa0f8c6648ac303b60ad44048ac521ca4104566856909ee0fa43a68a25099e44dc65e90cd0dc22a0c3e842b59586076c51a82b5144a0e2c4698acd0d66226424d829d1571234e2ea8cf887170ad451a8807159a289444c82a115710ad651a8acf0342200456686b3055a126a154c6e91261076e561838b05520e2c49d8c9111a60ad456881da9923491c5674ad18772324249dc38b21ca2b321c5cac3146a403c4668ad10715126e36e80d70fa23c221c5d00f1a224a6c2d988cd159e2b14566849b077e1ec43a686b30dc61d943df8953103248c48cf8ff706720f541c58399127622d2688c8cd146a3444568cac50b762b34359874d0f7e25348ba93cd23360a845684d1190022b3a51ad203146933e62e188070bf1338e208925b1511076e0ed8ab699930ae41f149f789d627da65ecefd1e464332628c4eb18a1076e0ed8fde87c70f8c0e44229875a08a2657c547242d308e27e91bf1fe90f8e15e83e297a31ae48008ce312a90f8e5e883e2980f15a423148e79fbe239c68a4bd1855e0722582d3cd0eda154c4b0923111e12c0e54485690b2e16645e885fa912b07042e8854d09d6225257fcaff20092b9e06c811687c707241f18ac28b471ba411343e38b460f8c5194adf838e40921f1cadf159616fc3de8cc90dd22b9c56c83e315a92b9e37487bd199216fc1c8822715692b7e5658abf0b7e32bc4aa882710f2253443e885112b20e443de8cc90f5a2ad4414923706720ea40e08acf156e092c802934b067e226c05c84f7157a02741e1811701ba4a2c1b286e3028e1d440e585d1158d168e0e485fd0b4628ce1518ab88b472b0c0e48a33159a2ad456f8ae707422adc565824b0b86485c2a385d320961ba44ef895f12c2258c0f684cd10ee46f441380dd038e13dc38b809d0ad219f408b80b90b463fbc2338af515ee100c8124b01a0960e341a18c2295bf2b7c55a4aff99f230ba56fcadf15cf2b2c35b8ab695bf2adc55f8acb180e2aea519ca33159d07ce1d081f2946728cc8068acc94671fe456645fd8cf64fd415f85fc91a332f476345fd946617f244cc5bf0d66234407e8898946728cc15993f494672b7c2fec5fd14652b7e56f82a727e92b7e5808aff15be1adc9fa8ae71a3628cc49584d5017e248458187fb1a222c1268dc2b927e9308e61189669a3325cc26348258f5e13ac4124d178eca2a2a68ac54d260534464ef857d113132fe2b48f5c8da30e8c36886410fad10f68619117087a3a4a45fd39709e222fa3e8ca25017e2ada37bc74d18ed18b63fb8377197e182c316430b8ef20c5418587d08c5b1bdc3164d0da3562ac2674c507029a33a2685c89f10fa4a2a364c39f0d9133f697a828699ef253478e895299d70d349074a9f8696252a44acf171129187e54f8ca4878319bc30f425184a20f021b7c37d06de0c1a674c7751f51322e371868097f71adc6454bc397861ae45fd4217842e091a1e0c3c12479339658d86b3163933861c88b1c99ab134447c489d913a0bca24cc6b7093121ee9a584f68933134424c887b2009227615c81dc893316dc475889d0931188e268862290731adc41c4cab8d7232aa668c24b25a9333e3a68b2c886702fc58340ff8c6210cc07f4cc98d661adc5704bc58d661adc5e24cc5a4ee1022649ca3b017e2c8249cc93914a132461db8ad097072e5c26b8b82932740e464942f1873e0bc22a7c3bb1325008e2a7802288a7114c7a749ff88a632424a4c3c1129102ee2d480ba84b71eb412d49258c5e27fa40ac421102919466f789250cde1942660c74d16ed32fe1d0825d0fa532be35993328fa30e843ac87d0994f1adc38c4c9b8d0e0fa42264c97867e3e848b88c2e93b327649064c2f871e48da1afc39106bd308e41492369357172c4d54c2198421acc611447f8dd230ba12ac47f04a9324e93b862a95274db45499296991f19ac29d4afb891244f2579c3bb1b15249620889250822176c6f788af15e62bea63ace9d1fa605ec7c14c71a6be25ea633c68f02351c2e34f86670e3e1c2a630c665081d317e1748c8e98bb1e5c3ce913497eb1d4c5fa4c4d8f6e348a614c1871f95) (ReplayFast.packedGroup 6 0x1c2c27b84d7163e2c542e589d88e17279c2b6886f07b2104492c86850e16027c23547479636279c1df8837167e41c42768b1d0d0613dc398c4d70d0e2c1c58a86b50e611a0e2ee856d07b2104434192f30a751cde2418f5c8d071edc2cb85ab17ed19fe02782f385720bca328c24b134e2ac22b1c56316e516e60558024809f013c2d1c2bd03c913b62dc8b1c87ef15b41fb44498b6a2c52207c4110ca2026c23280ef01da3b5c0a88308880f1ba453742c78d6a0e5c2d1404f97fe079422481d7162e11240eb8b1b0892013c0eb85e110222c741c885b903ba0ea41638d0709a21acc7d18ebf163e0cfc0fc8b0c858f2c7427684f709ae1a1c8958b150e9a44dc0f5d35f0501013e22481d70bc207744c68b150b6a156c0278d0709a2103c2f685890b16172c58f8837161a07ac1578b0683d70cfc1d4824b071e30bc44f88a503d620c44648827058e101a207c4d10ab62634480840f22ea2c344da8c18809f1784134804f145a037458f8b070b961d02224cb7d16f2112454585e1161e17345bf86831a0e134447c867e8d07077427684f7126619fe1578b2689db15b4613430b81de0c2a224ca8b03ba28ac2f08b0f0b9a26945bb84491a0e13442f6890122ea26d45c08837081e2d8a224c269009e28b406e8b810e822c9a207c901120e23ac0f588c9104e13b4203c6830cfe264445c840f09ee101c208856d21dd103e34383e91936112402c840e89db1d1c276876b058e1cda613c12d07ef104404d886f08ca03bc07683f685a716d45d042698bb61ed42e2826905a5306641b8b1e945b013c5164bf78bba11d443784110b6249645fb45598ab224ca1fbc3f7004924ce2dc8ab109ae24ca602c56d1a512ffe5ff8b0903aa0ae451d4bff9612075c59e4b89825e252a59fc3bf0ff640b23a0c6e907b50b563a082d495ff1d345ab4ad186ae0c1a4dfc76d137d2226365927b0e8a2222561c3b716fa2c9c47a8b7495231dcc5484a8b8ab62dda51ac341244d28c65268a4f147234344da45ad949a293c5588a3888ef16b423b43a7867e0e9a47ac5cb0dd21adc47a4a2d8b8a1b541fa43a78ee60e9a3a1c7450e8528963ba850706d21522447c393076a096a258c2c5075e4ca42584583908a223c95742d985720b621afc3950f5a356216ccb7b05b22d6a05bc0b706be045a16cc04717620af415782a306860b6212dc24b0d6a1eb412d42d997960e3469d83cd1946228461e8c190d6a092c2c1425b944a0b6412d901e944b1eb481082dd13834b241314931887624c24bbc013001e05d221dc977087610f24bbc4350882110c73b493b9d264dcc2178e8292634f147484929809a0ff2316c07702d911ee15782bd0db90ace337811a808f011c159862d08f5234e0ae862088f7234c02382b308f5033606686d525b9234e2e28047019a1b5434248898b9e15342758fdf104a257c237826f0e86482200dc49b01ba1bec00d488389d61534289482187423c922d0c36d0b41011e15e80468fa3176c3aeca170c2512fe6e784ad097e1fc2380c74518b11aa623a92088d3b1a740cb81831c9d1a7673581811f61011e15c80468c4302648c74047808e2dea24ac88312c5011e5d7804708e30f245f140478d3a011a1fac3a10d510f8e974849504c10b4e23a82d286e3154c4bb42b5878621f44768287041a4dfc7ab91e8808f011c58c40798eca27ba023c2a300f20f2402385c50f6a0ad45d98b470ba61ba412581ed01ba11d42ed82d3942e176c518875f1326106416942b580f22ecc5d38b470ba61ba41258b6503da25840e391bd20a62e7a03cc3c9008e404c03c8331168e0ad40278b5a856b0dc412583ab056a2dac16283c927ea0eac0e089af113e228c428887d106248c414482850b121b8c0e58147063a11c45cf84f70aba2a2a15ac7510dc6342c056404f874217742e287b508ea09a450b80ed01de184c0128685095621a402686c1009e0ad4310875d0fea1f249c2437181ba09a62ee85c50f6a11d4991875f142e189c20c8613095e21a4312862109de20bc626407987560f240238ba70ba201e45b581551b3a1dcc3bd889f11da3fd45cf407986620f249fa826916b60e841658bd701320d3c1e1807926c203b4012815126f109a65a383c3174e0eac80983c9015a227c451887d246209a494586e30bbe0f8c3fa4269a7ea037403cc09906aa045c0b0826900f10cc62ef80f10e0109a623a85df0986189c1aa85df08ea0dc41b683c30b8a0cb419882f90f160fd413447a589e618aa3c5c6c10d9e0c52169c6130d0901e62ef8475078617143da932309860f740f18333066201e4169861310d210323bec6cf14591c0638493228d5b13343c5469d87924fca316c17727e917f61c78afe8937145c902934c88f70adc0234479836614b40de430b81da054200dc7f70bbe3e6c4948681098a19d400d417386ee1fdc31681730efa0c2a023c0471a0d0d7e0778024808f2dec02381db05460abc58c8baf0ba602648098b4717c6340c374824b25f607b405c8b3e849312f408b4047808e2dea103c35b22dd011e157804681130924978817e808f2ecc5d780471066011c60e86dd03b6204470a8e110112352423c8c4b06be081c5ff8a9d187d11e61ad8d9d21510d7e62d8c0518960d7c6134207871a48dc450917919b6307c99e8c728113026475880f906aa)) (q (ReplayFast.packedGroup 6 0x2de00d804f0bc22f8c24d8bff0cfe0f6c1fa8b0d16362c5414c8b1d0b9203249b880b700f50a663b9874d05560cfc58740b78b8a0e8427587730f6e14242ef8475059e02dc0a381a31fea0c1c47783f90d2e09bc1f78742816f177c2cf85c5013606cc09c813b016e2b6c20a861323a902de23a84c10ebe044414c80b68193134458785ed071e26c4486407b81920d3c00d804f093619fc2e483f5163e2ffc03d83b7233625844b291bd11d617b43b684f70b9214242f08b150ae213ac2a48513028e10840db812f11cd0326027849b00362c3458f8bff0bc22f8c64b8b0e80f7006c58f8313069e01ec58a849b17fe19fc8cd8961237a257c137876d07b6026c02783f50b9213ac2a48513028e100c0d9812f0a060f9c8ae407b869e0f6c04d849b17fe0edc00d804f0cfe17242f08be304962c6c5b286e911ea07b44b1937101ba220454782870192058410681b300f605421fac50926f90c4e719801b009e126c33f93b912c622044b091bd12be45e458f8b0d0eea2ffc1db85e117c6092c1ed8b1b0dd2008455888f5050e037458e9371151e171405c8b1507ea152435583130bfa2c3a269c6ab0e01126e15183da81b325dc9db91d301b10f6e02781e485ff1dbc3d4404f913a0ae4027427f872e25aa027c01b160e013c13f926f16362ac44ab88eb054219fc2e485510bda137451b427f8036013c1508bff0cfe2c1c1cb8b1f2336257c8bc88431629013e15c804e82e71aac3a1404f809e0d641cc801b163a32c40b9880527a209fc2698b1282e7006c58a801b16360d6465881d10ab60bfc4d184eb05422ffc1258173061e0f6c533876d076e2d943748a9b12c2258c8de888119fa4d5a1edc76b163d05ce2ad8173146d0bfe28482a107b507462e58b1e82e7137458689ab163d013e583801b83a2075c0b9801b157d0076428887d268a20c200dc173003a006c2f0804f17c50aae91a93c0809f168c0eb8b7f16fa2ac44ab88eb129a07942e6835b13b617ac26882ff26e22ffc33f8b77009e13ac24d8b6282e7227415c8172809f17342ac8ab10ca213dc4a680b910a2013c5474221906640420b9c17303aa291a0b9c01d077e49bc1ac83990036075452785ad0e9a25344a988ed103205cc51f82cb106e23348cf812f12964a4c112832e82e7145c4da40798e9a1afa00ec01d03ae2e042f08be300362dfc1cb80790cfe330435f40798bc22f8c0eb801b16fe07949fa807912be45e455882ab16f901e676393cd14c22d8c03c8b78809f03749a6401d80360754150867f003a0afc5288a4f14720e5c35f874d148d00761508bff03aa0ae4276401b844219dc0eb8b77044219dc02781d7003a05cc00d8b62803b22245ff82210bc219dc5f1804f09d6075c2a893f507422df43859371003a2d8c1a7849b11c61d0c3c586248e8717143eb87430d5118962ef83c3069e0b2c1d087f5065e0fe4944449b8786092c1da85cd11da0ad437185df08ea1fd4260876508064d5a00ec5c50b3e178433b81e527ea0e8424d80dd0132177c23a875f022e131c313884f07f219c41ee8625003a1f4c41787e91a891c2e12583b509d615440eb85cd0d6e13448088901120e177c43e88ed104e145c653934b16c61b8c1e187f50eca15249ab81c70e152226110867713b1013e027867799620d6444e458182aa2892110c67703ae2e041dc81e50bc24fd41d085cd03822a2c5bb8221009e20949e6895f12c2259413791bd11d6145c82985ed16c6051c1a78f95111204bc2c093708443075c33b8b77170217845f181e527ea0e843da85cd16fa013c9e6896112c646f4440851720a62d8c0a381c7069e3e54010822117fd013e0f282a3009d276615181e48cef227415c89b506b20e842e681d514a24f344b091bd148e294428490530a2e051c51f897119ba0b2c33b8817251126d6150867e934f0ae451c48bf96fe2ac45be4833a7aa1c722d7c155147d11de2d78476878b03c41e244339842305a1e2c7090d010946219936b17790886165822104a2054217fc5e1078a20ca128c1c504a108be17f822e8efb015c689820e8b3f182c306877c89e34e5c45f84f10b3e34824c6c42d21f925e67e5851121dd23e67e9909302fa3e0a346c68d0d22046a3b5c5c909ba25e484d473787322bca264c7b70bbe1322385d2f5050919fe1ed867f009d1a0e38b8feb0f4519fe15c89a287b7013c5ff83db057619fa269c5b7146e2c7c9da8b0d09a626aa33fc2b90cfe07541da89e70d06293451c88f514a11a0e4f385cd113a0d646588a4d1472293c4f58cd48cff0ae444e835913ce103c658867e88d71a4c235467f946e2c1c4908b1c881f2c1c58f8b1b076e23d21edc04f17fe0f6c44e82bb03aa173433f8683172e2e6c522904b12ca23ac1ac8b912022103c5c14683857207542e689e7149a2944276904b0b8a259452388eb20221c2c26b84f68cff075433f82b9148919fe1df839906b20f54658883703aa173415c89e7149a28e45278683148e156427b44ed946229421edc04f17fe19fc15c83da881f30142b6809b0e6e103a1edcb1313ce13b49e88b1d24de0f6c27b8747963e28dc5838b150b9613641cb8c4324190f6e2ed89e713c221bc37180dd163e2c1c2e583da89db279c1cc85e116361d1c3b584ed10162c7413f873109ee15b41ec870b23324bba3b5cb1b0b8a) (q (ReplayFast.packedGroup 6 0x22fc2e282bf03c202dc5b1835516ee11d43a984eb1b02140409783e70366058425540b78382055405b42bf88ea285c1fb41d782e62c3c06585cd164e006c0eb8903151617b20ebc0dd161e17340788b3d16fa092c8c28b8108ea2d441c99179117e17140eb8b6306aa0f0c2ef87b704960ed42e680dd16ee4044480885110fa072c142928b028e0834371936f065a13043a8837f05a24a9a0ebcb0f01e22cf41da847503822d4406e82c5067a211c42a8cad03c20444626886909de2ddc3b087531ba905ce0f281d7057a05cc5898b1b09a22c1c35b838f13da006c58580cb01ba03c458483a9049602b444f88a1114a21f443b8827050a4ba438e820d03ea19f404c824706aa2c341629359015a229c47593b50bd905ce0f281d702e607441698b1e82e70afc2f08be3071e075c00d817301960d0c0788b09246e22848bc9037163a1b2c3fb83770e0628a41b59177022212fa169c2bf0bc22f8c1c781d7003605cc06580dd01de11d40788b09049607b43718343105648dc0f088a10bb62ab48bc89890b8a1d7495f42bf8bc22f8c1c781d7003605cc58d82bf0afa16142c4858b03a2178c1988b09162a0ea41258a9d015a1d4c58e889f11421714418887704de0f8c16f8504857f17845f181d716360e3c00d8173019603740788b09276a02b445388eb13c6075c1d4838f068602b444f88a310fa48c4945871313d21eaa065c0cb03c9082e59e8ac3170105760ae8024826f17b448388272695032e15e80cb0b9617845f1801b02e60e4c1698137161e2df40e082a3167a2b0c4b782c516c641140b086208197006c0b985e117c60b4c51582e1038217345bb8b7d05462cf41da80cb26e22a2c268824b072612642f680b912062a3c15f84f681970b8416982a3167a0ed42f08be304962e043db8b7d16ee17340e0801b02e60e4c09b8a8b0ea6177c23a90450172032c3288b7f0b8a09a414c820b03c20c4c26b84f7013606f419c83550b062d8a189d0111b8e3df44e9800485c32c3c169c1d7276a0af4169937103ae17845f1838f16360a8c584849901724112169c1d7276a0af40eb8b150bc22f8c1c7801b02e62c6c1518b090626411405c8651163a09a40f085c90ea60d0c80880ad0bfa228c38a8320857f1adc13788cf05a504de15f81372722006c2f08be302e64dc415e83930a8e2c3c0e085cd16ee2df435b84d10bda240c467826f05462cf412583b5093202e454784f705a71ab41f4858d0b220b8428042bf857a075c58a801b02e617845f18393026e4dc49c885471636134435b82bf05a62c2418985ed0b0e17240f0856d09ee02b446b86ac86270ea40b9838b12190b4e9b881d716361adc2688b1502e64e442a383130bda161c2e481e10ada13dc16989450d590c4e0eb8b1502e6151c482923105a7345c48f42bf826e4dc40eb8b1b09a2151c15f413785a61af418985cd0bc22f8c09b8a2b05a6151c5be83150bda135c19885df26461d7c27b8b3d208a113c20a80b90c2619440e18b7f0b8a1aa426486cf0f490c56189813716ee17342f08be305a6151c480890310fa23b48bc88bf062a2cf412583b50bbe4c8c3af82690dc6100c0f08adf05110c5619882d2862704dc587430787860cda09bc2d303ae2c5409b86bd163504de0eb801b02e617845f1813709ae13dc19885df0ebe113c5478b09017219441a185fd163a1aac35441378bc22f8c00d81730726075c3a9834301320a8c08b8b09017248dc45088a704de23ac80885850b12162c4ae813685a70af4169801b02e60c1c2f4854717022df45bb8b0f09ae0ee427b809b0ada2a3c0f085810ea61db49e68b631f3e25840b0812f2462112c0d943078bca151c0eb8b1f16362c5426b84f70ada12a40f042d3857a151c15f8a2b22ca17b4480917505462c3c5c08b7d20962cf215fc1d70892074458f8b1b0bda24048ba8b6505570a8c584417382e62d4214cc143038615d20f0cb1703ae2de20b9c1d7161503265288a4d147229143118a3a81833f4488f850d21f102de1d782c50b920cf42a8877309620c7c2c7888c80f71db43b98b70809f1374383401b8036013c9c481d50891013e00d804f00f64dd433b8a2a80f7006c2da807a809f013c00d85b500f619fc5ff801b0bce16d42bf857d089228ac5968ba5057e092c8cd82d30eda258437491bd111607b203dc1d71629013e00d82a70b6a2c540eb8a2a8037006c02781dc803701ec05b83c30ffe02dc00d804f093619fc1fa85c917fe17845f18b1b01824dc406484f709ae24cc2f68b1d1206241c1d0826f104e2c5434384eb02e61c72064c04f003617845f1849b17fe19fc1ed83f5016e2c6c060937100f6026c0648b1d0ca202e4547881107860c5c6d5860f0c16183434884bd0b49032624d867f0036013c05b85e117c62ffc1fa8b1b01824dc403d85090b3e17141d085df0c4a0c541ee87790f1645ac8b6824d089e13d4092820681830d3c16585c90496134435b8cd5161e2c742f683a112062c5443b84eb25d203040fa8b88816f02dc15e83da816f006c0278b0d093619fc1fa85c917fe17845f18b1b016e13dc26b89330bda2c7448389050742209c91880c926e21a1c3b987a309a61c7205bc3db0136006c027849b17fe2c6c586807b0cfe0fd42e485090bc22f8c064937106b602dc0dd81bd027205d403b806f03c1) (ReplayFast.packedGroup 6 0x16cc5aa86e116ae31445e8874d090e44da0c9c19316be43945ae4193871e2d84585876d0325033613483e1019a0cf65d58b1707560a7e1a18d3b173909a600a80cd067a2ec419e826907c2033459a8b1d0dc22e8c10b8377128e20a4056829f16950dde3a9854d0686103c98087ab171a1d9433e856f06aa122219ec2d906ee0f8413480cd0679132659683a716490cf62648989160e256441480ad067913262ec84cb099213da265c3ab0ade17d42d986f289931d3c1a185530d0e1eac49e894722f220a448780ad05462d0a1c5c9530aa60e2a1bbc37707c22c7c1d582b7868634ec5d2426984d22ea415b8b2e84d309a40668bb5056e2cd2134c3e106ee033413482d9802a0b62134c6e10e9e132459b8b33160e2cb43fe901b038217442de84eb0a9a44dc1348b2a8993132415b8b1a89930d0c1d582b7096334ec5d043e1819a2d7c5ac801516b603345918b0b07221eb43708b570e9a16f4421844b12a6255c237881909d6153428083e707c22d5444a83e9223a15bc5a943e18b820f821bbc0cd06ee12c44158bab10561f64386880d099225348ba8b17002a2e9c5808b45208e4a6c0788c8a8993243c5ce44b1819a12c225fc01516b50dde066837709632d643ec876d16be2c2c1c8819286ef12c415b8ba90643173c1908ba0819b132425f8377019a13445b040cd86ee2d6400a80470b862d740668ae905460eb47ef8963104e2ce45aa8b530dd213348d94377899613445d68377053e2d321bbc015008e170c3de80ad11422ba490b826f0a8e2e941bb8b8f0b760782268c015221e011a265c015008e170c26884cb15d22e1a265c4d117520a8c34384d309961ba45a244d38d0e0d0c5f88bc913a2383c05644cb8686411c4b092310995134600a8343075a011c2e1876d0b9e3f7c190896124622e841b88ae909ed132e4e88b9c897f2c8c2588015008e443c59b44b18962174c25f8b2c89632f042e784b0899300548728046897f0c8459744b197820c845df44a989522f3c3a68bd289531d3c5fa44998932122224dc0030f2a450a244cafb0912427c3cc915689331d1447f8489227e1e7c850443d8d6e2f620e8c4f71262074424c843d0872433a24cc445273111e68bd934a889717440e087ad0b7a3142224c76d0772409a21fc76d204d10ee2a6881d05a5103e2a9900687f31db454843f78d6a1acc606422389d6153411143dd8a9a0b4a179c0e10e8109a63d6890f0eaa33da0f2c47524d107761ee82688283071407b4015802a077400a81e4824b04940a04015855a005417943f58cda0cca05ec09f017901ee03d899a87df4ea48f843e38dc631021eec5c50f6a4afc23a80c90fa10f6e0d192d687af1db43b98c64877f25dc50a433787d213da0eec33703b90e4e21f8c39075e31921c5d231200d0dde5cd80cd17710cf614f8b08866f0abc00a43218a9a12a218fc02d0ef90c4e3ec89be85ab0ea414342d38b7a27da13fc5cf19d107562e7905283a3151c21d40ad871a02b2065c3ab019503260778866811304ac16a40618bbe284a027c9110005006e27884f6802b006c00a82d303aa28e200dcb07002b005458a81d505a6291c00ac313002a0754064801b0dc20054169801b0b9a0c7c1c981c100c20c8419b87ad0eaa243c4a689530ab621f491887e706ba013c3db83bf054228ec12583b504b620c462990af0f56361c16182c50eca0f443898389011228fa027c4ed06ed005606480150b6a0b4c030801b146e0c7c190833709ba09fc9da86e3009e0cf41ae809f0b92074409788cd08f236ea064c06105760b4c19080c903aa03240308015073a16d42ad82a116120e2c1df87fb15a50e2e1258b1f081e172c3b5918516260f5c4cf40c985a60c84169838b002a1734030835d054232c451d80c914a2092c825918512c203740e391bd10de414c524438b85a628da19ec8230fcd00562ad84f7067a0054169838b03aa018458e92470e8d0e2e2da81d5163a1cc458d433d802a0b4c1898a43146e293452785cd1265005627b801506270aec030401585a601842f0833d09b20c4c3fd80150ae2196c2e280d71dfa07549b5431380c207542da8b1f16360c4c1508b08867b01842da82d300360cf41c583bf0ff6196c2ee85c50fe2132c3b28a370b9a17b44829231147a1d4c3d1868714990e2e2da832114a20c4c1bbc2a114750cf62f0857114920cf400ac7fb002a282219eca370642294450f8b04866f2c740ea8a4e86432c6c0ea8a4c863f2c2c0ea8a3c862f25dc0d9419396ae2d840c98842862b1d4c64c43138b962a6c27b421797562e8c10b8b6e85c31eb43a6889485a70ae403042bf824205d2110c74f0dc2458a10bc753067a160a105c6e11402458a0f0c7532655075e35c8bfa832305948c741738d6a328209bc355042d032e1dc83b5187101860f282bd00c102de89190c309263bd2030c17300c22dd45be8b0f019603c459e8b27016e1adc04c813716ee134435b85cd0e1608840f0867d262d04de26885b7161e173427b8563026d02de078820a80c30af40b98a2b02e6032c06e8b0f0b9a03c459e8b2716fa092c8c28b81076a269400d8b5103ae17ac26b84f7016e214c43f893d03960a149458f0f028e083403086e30dce1c4c1ec81e1269a2d8c14983550e660ccc0c892a8816f026c2ef87b701e22cf4587826f22f2)))) (q (q (ReplayFast.packedGroup 6 0x45e42f38ab709b2145c42181d5164a2cd40a3880703762c9c1a780cc89930ee426c85c10bce2adc5178b2f1fbe25848de876d0ba6154c0788b2d0a6a049a129c089077213642e085e7156e28bc5978fdf12c248c48de895f22f21db43ec870d04a6175c93b903906523e3c4d9840908ea151c594800d165a23c434383710a2e210c3a987451bf20ce45928b35164616c457e898284a70ee426c85c10bce2adc5178b2f1fbe25848de876d0ba6094c06e84c91652154c3bb8b2d0a6b100c29a44c987723f7c4b28857269a2c942e981cb028e179c55b84d90ade1882129ccb709b102262f38ab709b217b41298b3301122c9c26c8b2f0bd62cdc2ec8aa7165a2cac2dd8625166a13f426486b312a625544ab89cf1032209c37182e10e31189680684d88bd713645978089164e094c59983ab1fbe17ac4af8b2b22f225a48068b348c47074c51c45ed8ad617ec26c425384a60af451c4253811208860e98b268113179c55b84d905762ccc2f58b2b0112068482686dd166a2c8c35982208113179c55b85eb05762cdc04486dd16662cac59a86b304a641c41de8b211132269a129cb3504422c8a044cb37166613643da839d123a298c2e190330c8e1b6c65d8b250c3a1a7c35087850ede38848b386e916420ef412985d720e202242d845eba03a13622f4c14b279a0da61b481d48bcf073c59381cd134d17962eb84d8899b2ccc59484d90bee3e3c59a86dd16561acc2669118828305044d4412b8542085c09582a1201e2d2a2eec4750bae049c4c984c682570ab4150812b1641089e2e0863d196504ae09585dd05720ab415d82a1203a089a1e7d3a91876049a113c6b50f7a1b7406b8f0919262d020a0d2d10fb504ae40083970bba1ad415c82a1025629e453d85bd0e9a17942e08a53044e1afc1e786e3149200343bb8cb724c611d4039814115e117969438955104e1d342de8a7b072e1ad453b934b14ea294c1e7c2270d7e1b8c6718a488257177435a87bd055a0aec150812b0dba0f3c93f8b40879f04ac15682b901ad0a4630592c2825720043de85dd05720ab415085e50256038c3c68777196e01cc0a0412b8f7a0ae42e0847524c6175c1e8880107a60f3c15682bb054204ac3dc87bb0d1a0a443bb844f09f2475a148c00b193a49dc1488ffd0942091a095c5c1151211d42eb85b10bce327481c868509ea22b409583888bcf498c3bb8cb700e6113c93591d68bcb2d0c35a928712aa209c46584f68bc713ac94391bf0a2517862e08ffc8bbb0aec1508b488b9b3f34845817d1efd10ce49c8b9a82e710cc2e686b702e517366558c9e8b972cac35a8b988b932f145de86b517dd17165e18bec8b032ccc41c8b968aeb242c531857509e21adc2c041d188da07421a4c3490f7d16de02b81128b6b173c4ef4425884a13da2d6c3911d7d16962ec92010be9005600a8bca8b4700546374047802a011a0edc01503b5167e00a864e8b230054495458f802a4cda2c6c0151839162600a8bf88b0f005441e4583802a30fa270c01509c1160600a8aae8aff00545d84575802a2a82273c01509cd15c600a8c2a8ac700545b5455b802a32522acc01517e5154600a8ba68a93005458c4505802a2f72281c015159113c600a8a6c89db005460544df802a307a26ec0151829136600a8b3089af00545bd44d3802a2e52265c015173d12c600a8a4a8913005426f4487802a30d223cc015175d103e00a8c8887c311e44b4438b96fa0e0e0e78b1a86ef04fc45a8f90815702ac087930e867b3b3c026896c864315a475c42e38c7e22da15bc34f03750a963dc87bb02350a7e036841c84d300545d94217802a2d1a0f0c4b515e1064e0e0888e819b00540c98ba703260334887833d16b103360c980cd16b207841a187490c0615bc5ce8b8721ca2ea44e6838283c3064c5ac8749053e2eaa0c9c0cd0326005402384bf03c200545d88b1907562a741528bae83c300540238015179600541a18bb11a762e7a0c9c0cd032609a415b83430bb207844d9910f0dc2085c588898909520e2a10bc3ab153a0e0c10b8ba3114648c41bb41e1819a064c13482b70e1a09641908b13162a16ec35b854d05c615bc58881e12696209c474432184d2443c066819304d20adc1d58383114648c454e86e106420ddc10b4321953a2e8a171caed0dba1b842549142856f17645ab854d056e26cc8878b5316be1a1c35a874d250e0e9c4a98955169e48c441383c30d050ade5ab870d04b22d5435b82b70ade2d4c9a5892d22f24a1c8878b5e856f2d5c5768b5f0dba1b841714269819a064c134882b06862c7c1d58383113e228c4439231108a2dc45d2854d0ea61eac207867d171e02641aa856f037a11b4469860684d3064c0668b6116160eb47ef896112c646f44408b5703aa071c01082a31671064e066826903260adc190910f17690c862ec87fd1d5e4c2494a8aa30a8e16cc5428b1d17462e340f088e3110e21144628b6e856f064c1a182b716360eac25842b786861bf43fe8eaf2612151c2d988ab0dea25643b28773105224dc6178b3a84d303340c98269056e20ac8728bb884d303341348192856f0c845db426984d22c7c1148b1484d30e3c1d582b70ba20eac3a783430eda1afc81385b3195d064e0c985d904d22d7c94a8b5c84d31ef43d6838f16ba2c2c37e87fd2612406c0e085d11672) (q (ReplayFast.packedGroup 6 0x413a43f987f22922177c6c705de0a9499643d797d60bba1dbc427228a397c216907286b3282c50641ed894a3b742458ede83bf119c1eb84f6825b19ec09684b10f7a4fdc26c8359025632c4125826903be158c222870d0dd216444d485070b461e1c2e7896303da209c06e91bb09ee027c08241df89624fdc1ac8cb104d21364095824b025a0eec39b8683135211e48cd876d0b9e1ba44b081ed076e46f4070820d0ab233740a381d4825b12c41d087b5025a146c0ef821727ee32c413485890b0a0b2c0b2873712e23374115821b17ae08940c88025060a149428f81c508fa1f2c2d8458589b21ef42b184450dd2402c4b18881104e4a2c8dd86bd01ba13dc43784d283bf0d640ef451b84f204ac9fb45198a36161428c44498ba211221d9c3b30d951b565f4874f24651b4623a85d70e12247c3bb84c701ea23f21e7d099139d089e1138685079e32da1e5c6d507460f2c34246cfa03a076a365c3410ede28d4813893d0afa491235fc6cb22b21afc8b446cb8d961e3c3cd914a8d97456c3c891408d7f1e548a446bd8d6e135438c46ad947a17ac5aa46a18bd62e4234dcf2127851a363bf8a7e87973ff406783ca8d17073c51b4443888620fa26cc4d90d0f0abc4f24683873a495a24ac399153d0ede1db84950fc5196e4018d2a8a272024551450d8cb62d72222c44508f20aec0ef40bf81f202fa222c57f08f20aec0238a94816b02d41c440bf8bd602fc26e4263a2f221dc1cb87c71e36098a221c50d088a110c2898e848cff1d4c5d14677830238ea061c60f0185196e3a78753194919462e180468873170423a8cf4817f12c405f84d2806b00d4246843902122102327c18d03023d3231ece3d02f2394a312c6e91df109c61388a230e221c4c8a846238d16319a30cc78f1d3117b692d929a884f41d483f84271cc50566363815905dd17ae05f80888bcf1b3c4ba45e59d9e0fec02181b88abb0d347ac45359fba3aac0bd8f8c83133ebc73181892111145635284ae8a2711142158e9e888b1434221844108523a1a221c44508862632286c93b26e6111c21890f08843108458944f195124d0226fc50b0a1a3f6a253c5c30da110de9b784a687af0f5c4f884370c31133620c84150aed1326294844f2475129683d908d091a3b82239caf126cd10860e78b7487db321c2038bda87d3175c58182b487bb2c0c4fa43d793e20f5c21c84211d0d0f5e73b842d216d09c68af91550e2a44ca127c271049d0f2e78383fb259a31621e2c59910b50e560668a00870716648a3436993fa28ba185c56b16fa2ea404dc09b07062b2a04dcb1b02ee026a15ac56f04a509be1b48fde81531534275898a813711e404d85c3242e151c04d84790ba20eac88780a916ba2b2c5d08bb70ade13ac3b68fdf1716257c4b0826f237a145c0ea851316da051c201834f0bae0ad45cb875f06163e5215ac4eb0b760fa44738501025e1292054c50907920b5c0668aca81372ed423c8acb072a0ce419f8b6d17420f2428480cd05462d2404c89c9072217441d584eb0a9a16f43a684fd0452112c4a68953176e214440c82d30a0204bc7ac81bd0366026c2b7814704962e2c61181cb056a0fa41f687690ee202a434d8472872b0eac4ce8ba0871b200447243718baa15ac2fb4363844a26ea189c04911790ade80a8f3a854f0c4c1eb8c8684a717ec4ee85f48443137c02384f081132c1c26c8089013628e41298b3710020882129c2a7164e022426c8807166a094c5998b2d013628e409585d301c22d948c2895f06c64a72153c09b0c45094e04d8a390576088204dcb2d09b2022404d8b3310062cd43fe8b3705762c9c2f38ab711a213f41148b25129a2cbc0b291750ad628bc530876513f9026e2f38ab709b202241298361078a2cdc2e9809b164e201c59a839516460a9c1ac8b2116ca25848de82b7165e2cb45c281d5025e3fe215bc08909b2026c5938807166a094c1e28b370ba6179c55b82a716422d944af91790baa15ac7c78b2b0d6616fc66787be8137022412983c5166e0d841c68b23056e2584918809a856f174c2f38ab716ca29847ef8b210eca1dbc59789ef1649026e04d8b2904a6136404483c5166e179c55b82b70ad62cbc3b683cb06e10ade12984d90c064db204dc253071a2c8c26c83c901120f1459b83610e1a179c55b856f013627d45978fdf12c22cb48de81d50a2e051c15b8b24878b136440087f926da2c9a129c5e7156e13640448253166e176440087f9164e2cd42648b290ade26cc04d85f516562cb44b4895312b2206441483dd078a2c821eec08909b21fe459a8801164e179c55b89af246e02b45928339164620dc0de8b2f025e0f72264c08909b21fe459a8801164e17642f38ab70d0e2cb42ae84fd0e9a16f44a6895312aa23b440c9231104e1e8c3d5876506720d0c19f8b23164a20dc1e18b2f0fea3b542e884eb0dc6051c280871b08421452129c253165613241dc8b290bca1c342f38ab7165a16ec1f484cd165e3f7c58288e712c21d143a9874d025e46f45918b350a2e0e8441d8b24899b2ca426c85e7156e2cb42ae87d9011215ac51784cd13b913261298b2b0ba61f6438685e7156e1364044856f01362cb429a89f5100e2cd49a182a71641094e2f38ab709b21704517825309922ca42b7809b165a14d604483b9165e3f7c4b091bd12be) (ReplayFast.packedGroup 6 0x17440b2855084b71ad443a894d17ce3c6c3e0401d876a007205ec6870112092c2a480e1076a0aec23c86b506a6163c1dd825b06be257c429887f127a412c94582690dc6177c3a887f50aa21d943a785d10f4e072c2a380bd0aa50ece2b083b28fb704fc7c347d79d3a024c87d467b8a8e15a499d87a889bb0ae433d81db09ba40722acc0730ab113764008acf05722ad41dc8807159a26a456282ad09b9146619f8773246e23cc28c47d38e724c92285c5d70b821d7c2ee844f1ff90ffe09491fe818303044bc850f0a163f0a079c0f308721ddc27983fe8fa32ddc19b8b748f972a5c3bc47c79de6389c2238ef48f873b9477a92391de51eee9af84988f4b2df40e98b1a8f3739fc8ed8e8c8f2b432c87c80931d351e4674591db1d311e3669c91b08f1703e43bec57116e91de607c8710826b175c09a8c3b103504d62eb875f026a33ea2c9c3250b2513de27b840a8eeb0d6c3704771a4c6076a27bc8d909cd12e6017862f0972076c416848109ed1dae27388e1106a0212133c267096e183c0f746ef8302076a2c9c2f9066513de8e084f68b1b236427045838a521fd22b8cb1303a629122add33b0e2d141635b840689db29ac05b44dd9fbe257c8bc87611085135e7539127085a4422249c671097a1074243d3b7022d11c674b9125043e43d221dcc9d0d09103e24684931d290b8674984911c5101e62de807885b3496446342c7839a2c4a110c411180d07e6377834d1ad907d635b887a833b20345534015802a011c2bf401583ea011c1578015057a163200ac19d002a0a8c26585bd04420f240fa80472666255c68382170a920af423c8811058e09a40fc83c31b56154437182e10b2508860ce82af08e1067615c84d6802b152415c81f5008e0abc1108015076a0af426b82d90ef622848bc819d0afd0b6615c82d909ad0f3e33893aa85b30cfc2b14015857a088415c84cb008e11e41518583090e00542b885bd072e0cfc2ad4221855e0ae427682d909960abc07c82210b7a2c9c1d581f509ba1acc19f85ac83eb011c2bf81f505b30af423c42898876210a0fac2af079e07d435a828883eb0f3c15781f505130ae459341f5879e1dac0fa83b5057214120fac76b099616f415787610f8a255443c900501722f9c0fa894d10fa45d41e782b904960b6428293f52096103c2ef847506b6026408b80dd01de03b4144828502a21b8c1068ffb036613048178246879f0abc1e484710d6a4fd43b583c901320abc3b084cb0b7a1f144a6895512b22f8c8ba887d10f220a480280b904960ea41e4870d008e20442a4904b04d2177c4d781170ac603741e7476b8546085a3b0c397011112ee0d981bd03be03641f282ed0976045a3aecf0d08151d56321840885671ce41594749a67629ac845468196fa135c240856914d64cec5bb83370b8e353c19d91228b8f430c90590c48a671ae435b8b7f0a662df21b0cb77066e2dfc66085bd0a8e142427585770a02238c40c917512a60d845c085c716ee16f466084eb0a02238c8ba881912a60d845c084d70ffa1d243598b7c86c33f7c1b087c28b8f135c3a385470ad62ddc5bc83370b7613ac3aa8b7f0e921aac3598b7d25361bec92d85c70d011d5688784d68e932ddc66092070a011d1e2fd84d68a6f14dc27e47438ad61ac21e0c3c10fe51d0639382188df31be490b47318ffa2a8a38ec8af242d1c6619b90d88e232ddc58a81d3148d1c2e3858a9716291c2e54b8a4703a62dda384c70903a633045bf4709948e1d345274707940212a40e98a808e071c0c38390c908464472383c42923b64352381d101217610d487b468988564854864463d987618f2327cc8d190a2d745ef8ac118c518f60768218883f107c34444e1883e1382273c41f09cd162620f895a89ef107c916440b883e102a226c44d09ed133e26784f68acf159c27b44db89b613da1f5c3eb09ed15562aa84f68aa7154c27b4431886213da217c42f09ed10b621684f6885710ac27b4429885213da211c42309ed101620284f6888f111c27b4441888213da170c8d505c1137e26f858885a715341694001885600022bac64f0c790da62b58368875b1aac2ba40a9875a02a2380c7231989009e2158026842b199410a46f588b6353a0acc5db02b109be1d6826e8d630f240664145821e0512171c71f05c50e4e61683928a674a5402341f38a661ac2096c1f302591b2e21393a084b70e5c12d42e18b7e0b82363c5cf10491af61cb89c0842b01948e482148d5305e40c78fae8d17177435446838c8624a221ac43509ed156e35a8ebe833b11e44b4858d132e156a0c4c19d0311157e2af84f687c30f8479881011d250f860868e308337066c8e142b594b21ef438693f7056a13dc406901d148a1acc1f042b594b24fdc2eb868b144e1c3415a465183a6339458946018b2212c22e4c601208d171622181df0ad242b22d1c06f1f39167e15e869489bf137c7ea8511227d16267e290fd0a1e442a03fc07f09ed0b4e5c282d30e9a16f41b0881917a916162e485c489e3480427841b98372076a2acc66b0a4b078420e451b83b21a2c520444583764b8a0ccc1bd0332076a0cec445033a30a21dbc3b709ed141e25d81e126cd026e153809b137112262488de288cf403402344459d22062c723412d808e04b2213c6510b8604b213ac64909410006244859f11b6))) (q (ReplayFast.packedGroup 6 0x2dd20b1c35b0d61026e0ed809b02c600541c18a6905720fa439391f882c7005430180150136175402e833903b60ae41578a2f0b660a6415e86dd04a60264120835b02c607443708ecf1e4606d408b8893097a1fd41d282bf140216b416ac67f16bd0afe896914d0882450a14cc2bd097d058e14c8163085e087c75041639d12111c87f409b80ba076c04d816285333a9489d8431220d058e04c824103a21d8c22140d9a42e005204dc05d03b6272c06c83bf013503660ed805d06b61ac400a824113960af415c864d0c9234e490b85c3072a0ecc0eb849a81374a0400a405d802a076c157809902c601742b7916f037604844bb8175002e01bc573405d82c6076c04c805d0136036209cc1c71f5d03be37082af0dba0ae40eb8a01071d03660dd819900ee0afa04dc099057a005415c82af01de1b7406c85d7010e124c100841d0cea27541ec82710135036600a809905aa003417c82af0bde17c406c40ef802a026416a800d05f20abc2e184670bde03660438201083a091c30b84bb00960a6418b4087801e03bc18b405d82c6076c234808708ce00542e1809905aa0ae415e800d05460abc2f787f903be0f1c3c38239241601740208003054e1ac41d086cb0eae0a0430a80d9036604e417a822f09ea02d412b40d9855e036202ec0150ff20b5415c82af00ba0e4a06cc0d92086045c077817487271e1c1c9843d054e07043ca8b7514d612142478c85191a1b1c63f405d80ba0ae415780150616122635b808880bb1e1c03d8b67067e0172043c1db002a058c04c846905aa0af415781df0f1a0c542f785f107aa02640ef82bd03d60ae44068239055e1b7404387f5273e0e542444087855e0af436e80410132077c0f58239001a102430780871e760c2409c84f50b6211f425b8ae6810f0abc36e82b9072a021c896448983ee44b218ac2af0dba0f5475891110126439a043c1df241607dc2868a6b0112122404386b5062912260018793091111a60b181db013200540dd8199024205d4037887282c7076c00a856b0c06076c00a856b0bf6076c15c82bd101a0abc36e82a30132132c00a856b0376058c0cc84690a063b3c29f85498a923a8473c92391d4915262a490d1088e436a2a4c0c5050644ea29fc2bd03d6013a281c2bd03b6005415c83e889b33b5c228824688d30664932853909a611a42328691009a1692269cecf0969132e00a84cb0b8612fa265ca2f002910f65dd843d17bd12fe15783d4816b02d42d844b5896a3a2475084231cf112d625a90d1086242e225ac283012643fa252c3df236e4342244ce6907be41ea213c1991d9e07421ecc6dd07aa000a1d9c6b105720abc36e83950dc2075c8a6419b8c2e182c65d819a871f438c75683df22590c5e08b849327790a6603980ed096a054414c42d587f63b3c18b4261800a4f2c01d8e7283ef07dc85d842d1cf907de1ef879083db06ec0cc81d10242181a073c74d0765029619f876f214d01768488e6d085a4212010c4a5091207b2003c38f04961ba43d783a90ef6227c450917510fa1cf443b87dd16ca008416a86630b1601740f38293108e21ac43687352566039c00380a5103e17f413081f70d5e26421eac58101121adc2e541d785720abc5bf83f703ae304a1e0c3c1031a05e472643c18cee3d220ebc6b503ae2e5a1d7c3c10fe10d961c7808886bf04cc5854353a23243cc9e48fce85c30b84752431ba2821d9c89043199a9e3dc2142c28521b244841ef8ea2850b0a1486691b71d010a1621a82831d39098e131801d0b82096c0ec83bb07320d2c96c828502d20c641ea85f105e6074218cd353062308dc24a41d983b22902179c34b07320b2c9c982bb23620b1611689ba850b0d2c1cc826304b6007421382cb12e21e0494992e326a61cdc2f8880903a24e4c34a4263803a170412d82c5050a0ae41a681db084209a419b855f04c641dc0b38197031e39d493e8f70858b00742f882b90b82096c0ed842104d20cdc14290cd14d60b0e15e838a850b0d3496c4269962a073c5bb42638842159c1318337162a073c3e842639f72060c83b425b803a15ac1a7816514ae109c00e856b02ca165c2ca853f0b8205941a7856b0376096c2f28837045608dc678939f238e191c13182b1101a1d1c38587110e3215c2131c0d70e1634b43be425b869e337411581ba842f337444989ba8397024c737401d802a4fdc00e85630542085c1d782bb057211e4258859107a20f4c1798269196215fc2c7854909b2038412583970d6a072c16182c5097e096c43e82850622098a0e5c7ad0632226c42989592032072a131c2b909620aec2c883d304d232c42bf82a1042e136449084d305e611e42a486b5072e092c07083d1003a158c1d782c3058a0c6c25f825b10a221f40e5934d251615f42a886e304c60f6449e84cb26762a5c3d443198f5a45e4654884685e70bcc134c269057212c415d84790542085c2a488bb09b10bce15d82b9096216441e9801d0ac60a8410b83af196215fc2c7854909b21eb4070824b072e132c943894d10fa0c6441840bda11641d490a907e803b152400e82bb008e12c42c887fb04d2174c23c84d905420bcc10b401d803a23ec00a84b0803b140c00a857f09620aec2c886870ec202241a984790f5a15242c783bb02560f441da80e1049602f425f82cb04b621f4418801d06ca) (q (ReplayFast.packedGroup 6 0x4bc07781b3202a010434b411d855e005400d8061014a443c15c8b7f0ec20264041870d01da02245bb8cc10d6a092c2de80ef04ca40544de40cb80c20264151801501da006c15c82af0e862dfc59e85470b8228bc2b78a0101961b845498b7701df15bc99d870d0a8e13ac42185bd08960a244a9846f025e206491885010f560f9c19c895100ba06cc14893c88197304463e8c490d6a4cec2de819306910296041801500c2006c2e08a2f057203bc0528b7905720a8c0658061002a03b42b78547055e4cec5c081c10f5e3f7c3b682a712be258491887a9023a303c6238c3105ba4ca208ec75316a1029600a870d01da17bc05240ef81da00540308743010617bc06ec70d014b01841ad82a30572006c00a819d074203b42b785c1145e11d4167869b23ae04443454083802a407400d40618546005400d82b900c22b540528acf20362b2c1578ad9221e2dfc35a85c10bb217e43db8ae301da151c23a808315ee15a40648a1726762bd4309874d0b7a32cc8eb8349202a3c8419e833903260c2457540838572018456a80a5159e005400d85c10bb217e40ae910f16fe406c56582af15b22b8c12583b5038203b424080f90a12020c3b4877315de0f0c3fa86e30aee1ad41cb87ad15ea4a1c3a685bd0512253435e84e510620b7c270811d11be0b22041c2b900c22b542e88509014a2b3c00a801b0b8217642fc815d20362b2c1578ad9221e2dfc35a839715c60ed407685470902000c80a8af50aee4a1c3a685bd0512178c04e894d19a23acc89a858710fa020c94540a585720abc0308ad915c6092c56a80ed002a006c3ec85d301de4074565880d230a037428581dd0aed018615182af011202940308acc82bb03b400d80150fca1ddc65b8073022213248eb40619572029415c801b01de005480e880d1596057407682af158a151c2e084fd0e9a16f44a98cd1246202e43d18cb323ae4cec4db844f00c1029600a81b5055e006c00a836502ba2ad41d580ed0b821f642e987df12be259c052887710520f3419c834301122ae455e8abb049603bc80e82cb074220846598ffd0222142c34d41518b8210ec659815112d906d68878ace82bb06d455a80ed002a006c2e085d708ea03bc5658acd0f6a05743b68ac70ad2032450b933b0c2632cc8eb88690d561284203811701e22ae20aec015159e1fe40ae41b5803606d40778aca836b0abc04483910f5a2ad41d581c1002a1ad454e8a33049607b40fb8c2f113e228445281e9106221dc8bc88270e6a2f9c91780330e961e3c0ff81b50e2d07de1c88765067e1e4c3cb87c1080e255456788270bb21c5c37187f507862af20f6c6b5072217f48028793259106d637386e50c11057600a801b0b824af456741518522003c20e877681df11d400a85d7203a1cb43938cb30222131a076c01524c6006a04dcb5d0d6e3112043c08723b610b474040879d1e0f7c85f405d83ee43dc74c80932191006e02e801503b60ae415782bd01320d54105809b0596006c2b792d9010e077c1168239241603b4077880d07421b2c18180eb03460cca077c015238a0c52076c56f0bb24dfc1e183db1185021e00a856f0132082c1aa82f9010e45fc17c8015055e03bc20e85d7062e19d4076815d066503be0398486810f0abc00a82010bae021a00dc05d013600540ed809906aa0af415c91871ff618840a8813b003603642ca85c304a611ec25f8a0f01de11b4076822d0d22189c21b40ef83b60d5424184d90656013a00dc0150132082c8c38ffb02a218f415e82af01de3b3c00d920b09a503be07782bd002a06d457684be836b0ae415e8253002903be2eb8014813700540da85fb00ba00540ed809904161ac400a81db0ade017404d81b5126e0d5404c82bd221e03bc14086f51dae06cc1958246836b005402e809b03b6026410582bd05721fe423d81b503ae07b42b786e1140203bc8968ead0dea1d9c8a641ed802a026c3fc81db00ba026410581b506aa234c0f6428181320af476780ee83db02640cc847b057a075c15c86e114023e4c0f68143225a3ab4782822d0472013483790510b6e438a105c56b032106d635881da82c7448c1ef8ea4819b33cc0628e948137076c02e801501361d0c04d809905720644066409b8136005415e82b904a6165490b409b86aa0af415c82af002a15bc2b5809b045a482c0b181d7101a082a0b1c1b50cd245dc0b141b58d2a0a04061816392260db4572409b85720a8c15782bd002a15bc2b5809b0a8e058c06581c1036a0bd41c785d107261d4c17282dd181e320c63f896f18610e4e5ae8c25180231142828c4e871f31243a98c7c85eb0bd45c082a7182231e461986b707d90bd66468c85054f1db47ef86f10f4506d699d879d172e323463f8c851fbe13ac2dd8337127d058e15782b90136032c0b18c790e9232120b1c5d10a8e06d43a48c8d18fe058c5ae41b598ee311463d81638ea610fa04dcbdb17b22f845ef843d178e29ac2da405d802a076c02e8339013615bc2b581b1036a058c15e82a304820d6c26882b90f0e0a9c17a90ad1e460cec3b192770006193c1c78ea91e06442c8a9865d22510e3e38a870f08e10bd63c382b9054e0bd415c933b0c9d0bd686f8ea9057f0f7c8944163802a15ac0b141b583b601740da809a853316fc19b84eb0a6d06d600a856b0ade0ae40b18b7906c2) (ReplayFast.packedGroup 6 0x1a440b0886b23b2090c0aa4161848201e43218691048604440b0813c8223044472d4161822a064c74190f500ae493432f82930f2a2f9418781611f85064e08a80651212347c375830f0f2a34e42968e4701263eda0b0c52d1a7105763eb90cc82ab0014130805d0a6204f683a907f025b024c731411d99de020208bc06518c1045608a90c11ce610c48594115822a0a0c04990ee822b3a0c2118e9081bb03748624111a0b6024c82f40f18a4615e2077ce9905064472045c2af0115037633090f281b33f3c0c08e9481071fe416d40798d1e1a440418079172e133c0038a4c81730c9400140798c861a3c041807908f1020e0038691010629ac26d8a4481071a4426d84b10c8601e631f85e08037006c8ed842d1cf1006e85c83df1d1100567e981811d39001e003807900360ae45bc81cf162d001e15e8015055e036407786dd000e02e415c83dd097e006c04180dc81df00540038eb881db122421040dd8ace4cec84b82412275036600a85c3000e485a05cc01b05720e2a052ce2509223a22003c00700360ae41614007802a15a400d82b90106001c1218241014a353c06c8e6320ea06040498faf0a5641fa052c0150ad21c3404180070482090c2ea801b02ee02e406e80ed0a5636bc052813e81db00543af811123ad037600a875519da1dda05cc0150baa2a9a003c0150ad2175415c82a3267602e406e808300360abc07c8365039e09a45848089000e48dc58f88a10ff245e427e8b1c81bb006c15c8015154e44ac06cca6b0841032e7e683df1f7502e615c80b9161d032619b90c2817302e400a870d0106006c15c82af07ba032c5bf85c30191032e3b083f7019616fc5ba40cb8f8a45ec2b3933b10f61bdc1a440c9802a17542fa80150baa1c3415c82af01122dd42998680817300542ea82b90b8211d406480b9151217d40068a170c2621a48eb84a1022e03c459e40b985721c340648475002a17042ea801b02ee0abc54485f5001a4cec50b861310d21a148eb86ab067a128420381171702443c8da87510eee49d468e81e0814b00542ea82af0b8211d406480a50ad240740068a170c26475c342896d202a0812041c01b05720d1c1a2808316a1027619b85c68107006c1a38083013902969318014813b01e415c8b788107020c00d8341068e0ae45b14083802a006c1a382bd06720ae415782cb01060dac0528115013a08dc1218263273e4f0c7f99015095a0e2c210933b09d9029615e80a5002a15a4041836b05960ce434d801b068e098c1e1837b06f20a8c05c92771442077c333859e817300542b4808306d60b2c19c869b00360d1c13183c306f60de415182b9055e02e4065811103c2475c0ef920b01b20e2c0cb8a6b2719036663d847f172d032e00a82af022e331c65b93c6817300542b4801b067202e4295869c8173006c15c82af002a13140ef87770222482c0cb8e2d1cf6103c21040a5857a020c1e180150baa0ae4129408386720ae404180a519d647a429680b9101a17ec00a40b98a5a00542ea85c30be9029604182cb0546006c1a3833902ee0ae41578015043a08ac112822d014a2dfc3da83a1060a0c0c3ac825d0172032c80a81e30d4a04f490992090b8a011412440cb80360d1c15c8015014a2dfc19c82cb07420c143ab87590606170c3da82af017240540658197002a1754669838122d609340f08a5a8197006c1a382b9002a03642b4933b16f902e63da91c50d821a8c241822f13e637f46738da50ad20312052c01b068e0ae43de880d014a1ef400d834705720abc00a901d0dba09c45be40a5855e005464e9277203a075c2e28eb122a244c4208876681070b2c1518339055e1dfc3a8812d065e0834115822d0112006c1a382b916fe1b8c00a839701062f7c61b83b504960a1c43f9179108631fa041c3970d6a020c49691790f821e4c3ce81971d51020e3718717267615a4988407980360ae415780a50172032c5bf80830ec201e413440cb868e0d9445440b9857202e458780b900360d1c0528b1d162a16f46b283a9055502e600d81cf055e029415c8b7f0ec21eb400d814b0ba2070400a8b8101122ddc2ec8023250e2d444a6887d11da0a8c28b8ff5167a2d8c3b283b504960f0c1a687f507c620c2052c01b055e005488780a5068e0d940e788a9163d029615c8b0f002a443c15c8b810036052c15c83b91fbe25848de81d504d101860498fc28037006c00a80ed00c20ae415e830a81070ae4587401b802a03b403082b90106029400a801b0bae037200dc0150106006c2e082af0bb2443c2fc80cb06622c7404480b91611032e00a806101da020c15c80a58e862c3a041c01500c2029488780830e1a0a8c065835b01de055400a801b00c2443c076856f0b8228bc1578b43168a2d2c0ae811d074e2cec1e181611da9055615780ef06ca018400a801b014a443c06580ed010617bc386856f0b8228bc2a3819308ea057408e82cf0222131c3af870508064f2417c830716de2eac0aa851883270abc0448015014a443c06580830173092c35a82af002a03b42f7870d00c215bc00d8475023a02e40888915098e21dc371892d0ab504764b682b7196503be00a801b00c2170451782b916f20abc00a801b00c2029488782b916fe1d84065835b01320a8c07680830bde15bc386800d0b8228bc08e8c3117fa11d4144874d0d6a))))) (q (q (q (ReplayFast.packedGroup 6 0xe14005830500f21b744858d0108661db400180c30eb501e613b8647049d015e15680d680ab1d34532401b80360372023c04700aa441c8ed912280ab33cc90a90f2808f436c85c842b218900e626d84cf172d005e03c80390c7e1a3c8988017000e180200bc63f0c8617842eb80390c820b6c3228079000a09043488629002e35e48479075025a00ec0038243045a05847319057205e015c7d7804710ba46240f890910c0a14a403980c31a723c9c18783c318360cb4107837d075e2a0407084a8808f001c0fe922919ae3b7a00bc63f0c861784320864500f200143148007048608b4130801703fa14c49148cd71df5005e32280790c86098431f85e100721a4442e886523124ae474e828502ba41ac817924d1fa644e402a8605002e003c03980d301f500e6003864500f21a4412086430c8200e420180470486055442e9189032608b408840478072100c348864300f2090409640398c161a44320863f0c8601e4120800d003a026c2f88645000a02042f080471002020c34780391af2423c83f902f0ab23ebc79381c70b0a022c2b581530209022e7d781db03021aa47318f6100da4d4a01cc60b0d22190431f864300f20904006801d013617c4322800501021784023880101061a3c04580ed216643dc01d853110c6212c08081770e1200e4383858524a603ba01cd0f700723dda083c3090e0d04060ed8197031e3a0c7bb803f248503b62ef855912e612f41bc85828117182c34886410c7e190c03c8241001a007404d85f10c8a001404085e1008e2004041868f01163cd4796902f1e22060c0ed856b04021c1c38488711ada26842c2408b803a026c023860b0d22190431f864300f2090400685f10c8a001404085e11002020c34782430116041c08080ec820f40bc31f86411d32391c0c181c703b616142b5810583660804383887101df0bc4104408b84c2055408e8e82810317842a38041211a4314896803b0a62219495c808b21e60d4c2ac81831e66076c040856b02a63a52045d0c5007614c442e922b2312100c06e823320ca022c4848d1f0a123f3c1878170817f02fc076ca4d148a1acc52740bf8ca21e2c3d280b98d662dfa04dc047003a190431f8083048201e432286430d1e1a4431480050bc202e405f809b02c20984077853110ca4ae40768007121503b686291190c723a5204dc5e10106026c04c81db07aa44b484690c52232108c0c590f30f263f3c44980028137242c04d40bf8486001c34886410c8601e407786450c5202fc08a841904821a3c31f8047003a02e440080830bbe003433e8a4d15020c246b6939f073e082414d827706fe0114271847d09f21b8c38d892d22f21c244fd40bf8d2218fc3218079048200742f0860b017e03b408a93ab031206e2076c01d01da054c43940ed80f2190c34880ec817f190c03c8691017e03b64b98243022902fe12086910c1621cc0a982012756111205cc5e11002020c05c80bf218244748448dc501da2e5c2868337073e07e463f833f18d503b6002825913f2219445988611246422488e82e9007644646e280ed07e61e4c3a6911f0d761f9434c911a81db1acc19b8c8118ae0cfc1cf81f918d902fe40087ca8173178407c800501ae02241218161017202fc77940b984be13ec350409ba11a44b43cf91188117045c3c980b921e5011e31f8079008e182c348808b079209048468643218a19140028641225a0ba401d853110c62244121822d1d2a4194049828305d60d4a045c047048201e432286430c7e1904347880f101a1b2c2538005211a44b42f082e903823bdc00386ac808f090403c86450c8618fc320868f0c5204140238005003a1784083880d0d96129c04581b5000e090c11682c104f203b417486ad0136389c76d833f063d03b609c8ede81171b2c06b80ed039e0ba4173808b1f01073e06b86cb211e022c62f40ed81361d0c07681da8137026c60041b582723bea083c3d10c7e1a3c00e864112262034156868f0c7e19043488079003a244c32185e1020a05cc08381b50383001c06b41078c7e1904348868f00f2007448986430bc205cc4068105000e090c09582a1075a1ba438081071d2d06d640682a102561c04312413d9ada153a023c68f0c7e190c03c8047027a20342f081050cfa0676156812b02e60aa42c2413d8c06011a05fc79f1df5011e03c86430c7e190434786911016203c023839d0962316434380d7017e090c7798e2705063b9209cc25f0111041612080790c8618fc320868f0d22041409c8b5d0d96203423c85e120ea0ab40e78b9682731a3c23c8691001a090403c86430c7e06742f885e11af241d45cb8337048604f42ac902f1e4e04e458a419d8d1e090403c864105ae11e490b908f0b8614320b0d07521120a0c73141058d1e01e432286430c821a440038243149a058408240ef81de43220b0c479036a00342f8800505d2374c02e8e990ab2040479a41058d1e001c526822d048611e4348800d048201e432286430c7e19043148b5d0d962034156839905420bcc182870117260dfc0e085f1000a09840b081ff0ab240bc42e8105033a46240f8924d1c8d070623c926301ae2e5c52685eb0382073e19b861e83833bac3cc8ee6836b11e49318b97000a0ba48648337174104b683a907f048604b20ced05720ce1e4c83441618c8a01e412086430c82) (ReplayFast.packedGroup 6 0x3ba0aac6430715048e10b81c5234d03be14481cf0202323a03ac281049a0b7410e821700ea102c0aa83e307e901d616e815507c60a0412681d10356067c1b4936300ea0a041c3828902aa067c29e83690cea0b7410b821d05760dfc0c78b93052a1e1203ac28105ba03bc03a821702461e2a077c28103a2026416e8217043a2914388805503221c2c0774191850201d20aac1910c8e101c1fb815505ba085c10e81b71ffe1b7a0dbc191080e0b7410b821d04061b7a0c8c3f702aa0a040db82dd042e064410e824d081610242318703041a1e7c1ee440787ee0a0412682dd043a085c20584070576103e15686dc88171ca4458809f039d101e16e821d0dc20fdc0aa8281036e085c0c88099080e118c204c5390931101e10e86e10e0e1264449870282ab0b7410b819105120a0404c824d043a0e1c538835b013e09141ae8aa50e0e1c2c0aa90d519e644f21fbc28105ba085c1fb833b26220a0412081bc87ef0a0412682dd042e08740e883f58e5218fc4588f5d0d290f8e0268d5080ab1c2402a8710841b0f8c1fa842904190fd683a842320fd0fce2a98a9717390fb619a87bb08390fa689d90db086a448a1f1d0812112476c83b43dd87ba430485a842b219d0f761ee90ef242a445a1eed1db19e643f200eca070039034e069801c87b7178400e40838106007203cc07900390f368e2801c85b70b6c00e42218442007204dc09b00390f16398801c877f1be400e43b58a2600721d9c67b003904d609a801c85b30b6400e40f381e600721d4c98700390e9e367801c874b1b4400e432186420072113c22700390e864a8801c873f249c00e43958cb600721c9ccfb00390e4621c801c871f17b400e436986d200721c6c38d00390dc61b8801c871713c400e4389878a00721c3ca5b00390e0e1c1801c84a7094c00e43858bba00721c0c8c500390dfe4e1801c86fb2a8c00e437b997e00721bccb0300390db667c801c86d7186c00e436595d200721a9c9b300390d364cc801c8693225c00e434792da00721a1d04100390cf62fb801c866327d400e431f9226007218bc7770039049e093801c862b1bb400e430d9f1e0072185ca8900390c1e872801c86072a3400e42fd8dfa007217ac7b100390bc680e801c85df247400e42eb996e0072173ccb900390b963f0801c85bf32d400e42dd945e0072167d10f00390b26826801c8587298c00e42bfa036007215ec84d00390ae6576801c856f302400e421984320072157c87300390aae97e801c8547480400e41a183420072145d1d700390a262ea801c850f17bc00e42818ad6007213cc569003909c62eb801c84d315bc00e426590060072131c7fd003909762ec801c84b71fe400e42579012007212ac8070039093e400801c849b17ec00e424b8bf20072124c5f5003908e62f9801c846717c400e421d8b86007210bc5c10039083621a907284170ce40a3812f02fa06dc0ed4209855e32ea08dc01d0ce617041868515023508168db913a83fb498c00e410f803a17048ea810f024d07e63b8801c83ef07dc0fc8e9b19e63aa20fcc0c5057d07de86f8e7f0ece432a0f6c42b043e3a6a0a8c01d08ea17042eb8151044e4ea464e829126b507a6659801c80af0fe402b4125824a16c20f1d217003901d603a801c83c34a6c00e41dd9f76437c28890b683af3edc7e192151f99062e01c818b1489073e00b8694839711d42ed82ee8387080400788bc83833ac4898842d222106e68ed8e44836b394c0c18e6e8327163420541918c9249020c7c0f70ada027c0c8418b94d600e45264189838a05960e1802482ab449c86492392239048e267926c81ef00742b580f702ca0eec105809506aa0bf490b825b0286048c115832c81ef007410580950ad60d5417e808d031205542ed85fb242e094c12d8143003e1a9c07b874083131a3400e4171a67605863d28a4c82bb0cdc3be4155803a15ac0b28620827b0d5408ec017023904b68a49113084643aa08ec10107ea1a5208bd1b7085210d4738410581021ca412a86228203005c8d840fb810e0572077c33721a9034e74790fb0ece021c069910d1e4247b40248ef120561d9c88680ef0562022412f872b222103be47b86670eed034e747876701a6021a076c197031e060c7478f7b1b7a3f22075c0171185037628d81da81a7353c88640bba10e072c83e40b580ca1d7204dc5691099022e12b8cff2129020600b840880f320048cb4057875a1b74001403f807e3b5c165834b073225f424a403f80ae12c401f8079048632fa03cc4b1007e088402b40758e3a253c6714057807e12c439b880705760bcc15686dd121601e410b822b0a9214ac2948970807f00fc684834b0732252c2588737100e0b2c1dd8d8f044a364201fc4b10e6e201c15d82cb06960e6401f82f300ae01d415680798dba242c0234075864e4f0a02bc2f9042d00fe258873700ae200440382bb05960eec1a5839900f201d42ce85f107122f3401f8081047204f201fc3bb0696074401f809f04564b6a03ac2ad07320d2c1dd82cb057612c439b88071002015c03c86dd1216010403a813d047208dc112920f25820484574862c80eb0b2c1cc83bb07121cdc400834b00ea18340618971051602ec12b85d70169020611680eb137501d616583bb0e6e201c1a591c712e20cbc03a8ae924f101e646683870f72)) (q (ReplayFast.packedGroup 6 0x8ac11b823f1eb63dfc7af8f6508520b743328f85259e010c6348f8b24863d1c31d82e917ca21ac8ec853103f600cc12c8ebd024e4b7a1adc42f242a10ac7b78f7d259e08fc7c0879d1ec10b7616e842b19e63db216ecf7923b63dca0f6c1ed1d1a1d9c87c4093a1da44540498eb6856b1e543cd83df085a42f214ad10d0ece3a3a117cac7045e2da2149c293052a3a3c2148e9c852b46dc21890fa85274484751842d2209098633581ce836f06dc81d4195843a0652120c667039d08f62d585a90d2d08be0a68149162d08467e091db1fa507265359194813b01f463a87670a69008639681c90e5a0274010820f0502069c19d8007031626a411781df0c7e46c40e78795042222c2117c33b034e4f248178893116207dc108c2cf0259083e0038172813b1cb404e420980f643a48ab8cf32269044608881c5838a33cc8ed9108838b42ec21590dc828307147bf410788563eea07ece471c8633cc725409d8676001c04e8021050e15cc0c580fd24161b7436d81df04aa1f243258111000a041c95b806726aa08fc1848c5f02e21ab477a410781fa1b7412a8021059e027435584c504121b8c140817102c2050409d40fd813a041c26280810316083c1088f292676293407e82731dc9084690a8fc31e5a071c58a83370421083e7e68f312186071c58a83370c6e09cc77a4111a24e1a2487b410784da0964088802100ce0274143822f020e062c156841b02e2449a083c09d00420a1c12c811100ce4d54117829b0e8a02cc2ff91df050206c4156820f020d08be14d808101650446010818b013a0a1c2b981df0c7e46c404081cf0cda1b5c3ca84c10ca609ec08887c90b4e01742a2822f135221748c48773052508be13093310009085687c9129242a432a104c6dd04aa05ca04ec09d0412105c458866b0cea083e4d4818b04aa0b3c107812d2251083e12a8170813b083c36e8255000e0272108d33b172d02760c586ab06761df40b8809d0e21083e0e782ad000e062c19d820d8efa05c4064871083cf01cc29240218042095c0e4c255081d008619d80070042072431f91b1039e22c41c382b901de079c4d441c98676008400380de8043001c19d872904c6072405c8173004226a419a81e683931ca40e442039b4248920f3c12d0efa0fcc388833721ad072619d81d0838b3ddc90a8f6e836f33cc80b41ab9dce33cc77f419d866e157c860419184ae46c20c7c729049902e605c83dc82bf00f410b81271ffa019c935863f023203ca08bc50f1351045608a8117022a057c73a91db1d0905ce28d81c882cb47b43f7804d037904b63b6813a817705cc0c781650cda199c003831701760644096825b0efa04ec0b0876d0ede1c44385833720ba42d486986e9042904b61218667062e0594458819102e6001c05f84b4817709043058667062e09c411c821d048642b40c7935f01761e4c0964173833a05943338243055a05cc1b88291096a0c5c1ea4173855a090c0ce866905ea063c0b28667000e09c418b833d1162233425a876d02e50676333860b0482090c0de83171251066680483bb22e5064649a8683048206620c7c1650cce001c0c783170315063e334911f21f210c41218e9a82cb1cbc126415f822a10b41ef90b4827704ec528415d8a824eba0a7c021013e025414081fd07f504ee58f81d3170103a615a8a6481bf1c440b0877d0e164cec19b90ce816f1df43888337016d02be0ae87108043008404f80af01d20a041448249043a026409d80b78dc21c2c38390d4815f0a0404f838300ea0e8404c80af06ba0aec0c5907521821e8486140af8502027c1c180750742025404c870b2182062c3be8d2d056202ba010c281013e0e0c03a83a1013202dc010818b0576090c1f4848b0ef9008605b8281013e0a24124838300ea0e8404c802101be1df4074c281070e0aec07740df87060e8410e83e90efa0aec1bf819d172d02de140809f070601d41d080f7013219f4679923902be00843be835d016d02be06880d7015e0e8205cc0b90882057a05cc0b9085210d485b40b981d2430a05bd11724da479499d867520522e5c131912081630a24091816503c90086010809f0132028e19b8a468043090c04f84cf0902217c03a82810146008469687c3247202e42f54021813e0084140848110be133c05180750162026406b80b7017301d404f84cf218a0ab4158848105ba08743d28651017102de04c848101ae096404f84cf066e48e458a8f2f01be038411590610cb2084443591d913f21842051c28100ea027c240885f099e00840588099016e430c798930f01ae0fac19b80a3162a053c1159062829f038406f8281222e027c861842321e209640f38237000a27e442e91891026083c108814f0cc63f3429c91288163120425e80ab02be02da010c09f0902217c07b807505020a2401080b081d3108c87840b1813e133c04c808d09020a0498787c30bd603a410c4021899e120423e84c7016202ac69687c3016e48e42f590c7218a08dc3878277073608fc1588b7d00420cfc5b6415f87ba10bc91c90b282770414208818e820b063c335828101ee073c00b83f106b6090c16e824d037a06ec2ce82630e4604ec29c815f04320414058857b06ce0f1c117418f85120a041c3853b05ba08743f6818f06b608f20c7c281051204ec1c3824d0a7a067c0aa84650e5e) (q (ReplayFast.packedGroup 6 0x29405b80ab017207f479140ab81fa00f48f680ab042e063c6018248815703f401e8075000e21c4055813481fb01d405b8105088603f41264105822a0c4c22140b780ea07f40038871083a080430593a503a202ac01e813480eb0a24140830d00ea28142a582811a9e02dc131800707f60bf400886bf06921fac17340b7856201d4502854b1a9e0a0407b90ad17261afc12b826510be0cec00d8f23000e02dc3be84cf0bd61f1a05bca4501121ae45274075850201d40a781d080eb0a041a1807507b60e545028007020a02da06cc44308ca01340aa40d381860e0469c40bd95562a64559854d09d6275a052c28104d2029406c8389021602f418382bb01a5042e1388f9b0df619d46d840d384d2100c140800701a6233206cc0a504d202f42018281000e0c1c466825704c6034e3be87110276173c0548360817b0a04003826905e2085c158872d044d02961408007060e233405e8269014a085c15f82f107d20c5c12b81df0e421a1409680490372030c9a040a5814a1cbc1f540a5817a001c13481df215a0cec2a58ecf1e46006c06980d908561d9c08580a51489036600d80d905c20ba471440d9821a10b452284911ddd034e13480bd03be3c841838007000a034c74991271dea488c12f8a810d920222069c0bd04d20a04069821f1d321e3c06c816281a702f4134828121ee1e3c06980d981b206e207ec081071502f61408269001a0b7411980fd017a0a7c0368453038a475401e91dc817b03f416e8233000e02f413a81270d0a0c5c03386ff24d502f600382dd01fa02f40d6826305020aec0d3826907d2260409681dc835b08cc1318269001a0a0419280c30942049c23a8ffd062e019c08c81ee817b03f416e8263060e06c415d81ad0502001c1348215064a030c25091c707d202f210ac0fd05ba098c140800703620aec4c0812d2122085496787ef071d0856134828105762604131812d001a08cc6ec81c507d208520e2c06d1876114c1e091d505d61b340a240fd85ba098c1838281000e06c415d898104d2071407e8209053e054c9af812d21220e3e62e912884130d9c140898104d204b4121821481fb07141b382dd04c60c1c140800703620aec0d68269064a030c8e38243017b03f405e81110e221e7427f90c2838b0d9c16e8263060e0aec140800704d2082419280c3238e090c0e2420984d20a0416e800704c60c1c0d882bb1302069c104812d06ce090c0eec38f0856476c0ee438fa17a33cc885420986ce0a7c2c9815326be0fc410442dd860e06c4134828105ba0c9414f815318e10b761c7800705760b74134828105e20d9c4c0812d0e221df419b90ec85bb0e3c16e8307000e0bc414080c3238e128415d826907d607160e283f180aa133c3be42dd85ba0e3e1c783251f350e3e37d838e85bb0c1c140800703620aec4c081ad04d20bc41b382dd06124d7c40b829f07e204b410a43f1a6be0a7c1f5c725071d0c2611b830885bb0bc41b383070502001c0d882bb1302069c13486e107d60b740a9897a87d70c1c37082f106ce06c4134832504860faa16ed33914320b721f5c0bd02221e7489543e985e2020418b43e3a22a44e42168eb6879f08741854383820e05e407e4141842e0e0c2518f070282004c007847283db0f3c0f643c7801a0f1c1d787630706339c3b38dfc878f0f7c6798eaa875f3a043b390e081db03b4843438b88ea09c468c831685bb43ac88991db226d043e08791f10515075e7e98cf31fb9041e0eb82dd020e3ed21b4d243024d060609383fa80c306047db80611c8d06060c0842d07be3ed2108c2111f910b7667991db1f890a5611585a12011041e08381d6819b033414a907f0ece420a14ac21f085a422a0abcf231e8209c4093806f0092127c9a081570c1e29f2141c271098107b656b8ff10ec60bb417583e5042e24ba0dcc1ed22523aa4216910a8283127419d40fd85ba0502065c0fd019603143b38fb6830306e4721410b8856042c712417b84ba0eba0b1c17b052a058c2168eaa82f744ac87d821f1d39058e2158294819b398c730842b1ccd02f605e80cd23b633cc84140d984c6030a066d079085641ca00dc0d9019a0da400d40d9819a03647448e9508563a9206cc0d90ece10b488340d9a246087c87940cd82f60364066816282f703640bd81811d2a10d475082331d6108160e38b15066e001c522418181b205ec14183df223208cc898417b83c219ac39781ce81b3010406c838b030205ec0f483db00920f048f6820487830f6c23a821715e20e0a0c0cdf11b3e190c1f8417b82f60e2c86284a501b2436c81781810716431406c90db12e63cac08184a5205e3ef400381c7146d0606140818103b505ee0bd8762837f462c0df417b8716036420b83c127923b3c1b88d4f1f1205ec7ec43c19a9e081610291228717036473c8ea506d3190c8568643109207a206cc0d91cf20da475084411d290da61b4852b07163b3c1e0837087170da428e8cd900820e421b4ccd900820e0c3b140d98ece0da41f180d90ec601041c540d9878e1d9c29580d887c71d9c2239118878f111c3b391190ece01041b88dd1078e0f7628e8390878f01041b8838b9ba20e0e0f4839100924d04307860b138a13d21b8c1db05021d8a1b4c767218906067de81811cf10d9e22e885e85d3042c52241fb80863b62019c4030486) (ReplayFast.packedGroup 6 0x29c8318323011a09a40ef90ad050202648948d39000e0cec00d8f21000a3c8c77a825f1d2643c40208981080a18a418780a720c60cac76781b2813309a40ef808d0a96449c00390f100820a044c085111f9a06a43c9908a811b0a046e68dcb07220c5c046809580b60bc2046c00700ca09a41408041011a2602032c1a700c902360938dcb1b9a0e4487881df037204b428883a51f9a00440ab8346810323f400c89ac8097010403c8055009602041a7937e8103260404080ca80971b8486e8ea707be012a040c5af146d01e604f824300ca07f404c8041003a217c06f40658132017c1198269050201e403283670086114c13a8127068e089c033829b24d501e614382690502010400e808102a604041c5808d031602cc48f820880cb02640208269003a003402f823305020194083817100f2062c09391d507b6019c08c803d24d6051436980f280f326046e590c321e202bc288812707b60c5c133912880cb09a4140809900be007414f806d187602548ee8065031601e2032c269001a08cc14382eb23aa0e44942926b074a019203cc099008209a400e820c80cb0d4c10b8041003a0f2c406405f81320bc4126826906ce007402081610e2207243be404782020904682404181520d74003804104d20074023825d049e0b2403c86e100ca0e6c125821703161b741ea912c808f0ab405d80a9008209a402f801d008e073c120813d0522069c00d838b07a9011e02380ab01520d7400382a1008209a402f801d02a2062c36e83d5211a1e5c89140478152001c150804104d2017c00e82ad02a20ab4020805f018609a400e8101017602a41ae80a507aa42b400d81a70b26011a055c0a9000e0a84020826900be007405540bb8152001c150804104d2017c00e807b0f0e02ae156815107b102a610e825503c1022e1388140809701948934041809600740fe80990082027c0c5404183fa09341e883a906fe017c025835d01160864157815300824792045c1fd0752017c025835d013e019c42f824307da02e2020c01d01161b74337805f01520ef414687870f0626541ea80408153017c00e83288117017c00e829d0651013e1ea8f008097017c02581fd009e078c1be859b0b3a074422183d3082a06f40dd8121009a050c0ba8bcd0a9d013e027805f03fa012c3b181d0809f110c025c0070096013c00b82a103c60abc23280110545013e00e80bb039d012e02f801d0cd609341bf804b0f0e1e0c1dd861d055a09c40f1859d07a20a844ca83290115012e1d4801d03fa103c02f835d037601dc0de812102ea09341e8835d037607f40de812107520b143708f930286012c116817f04ee00741ea804e80bf017c00e80a905020e1c07740a986ba027c14081bd010b104406c405f829e0d7402f406585aa1d3c57f405f850207f414084270502280a02bc25504ae0bd402b4053949e17ac5cc403789de15da016c52102d900ae1388252805300ac7e386570c6200a4728845d1f7e00ec0168925083e03942408919122e3b0c8ec922b13f2017c12c92b71e2500b601580291ca211747df8fc70076205400186570c621c4c7f48fe304563eac08f802d1e26017c45c80c7238247647f385650b1100b61158fab00ca064c240848d1d8609cc95b40299f8e195c33e807d005200b401b81df0e1a1c543898f1300063fa47f182970d3e216432480071d86042407f82590582095436c402b84d234f469f845508ae113c7ed8fd11ca23efc3188029005a1c4c7f48fe304660a1c25e8f1300a6021425c8113105a02a476191d9008a07fc25982d7024900a63b3802901823e9407e80d31e26040c3b540298ece09a433e8029005a00ac7618fa51e9604fc17b80aa81fb043448d88dd09ce1d9a069c6310f9a107c7e38655097a3f8a060c67d046a3f6c3b3827904d23ecc0cb84dd01563b0c084800706b2089419940ab9f663f6c3d0879d1fae3f9c7f482331fa2001c11b826b044a39441808333032e04343b381b306b20c2c26e40a99ca206347a540a5a39e46743c140758b7e16ec554401d803a0f1400e83b5014a2c3c06980a5003a0ed403a80ab04d22e043b6824d04ca29845bf8961237a48c43bc82d303aa082c7fb40a580ea02ac0e9801d076a01d405580f9014a100c58f85cf01521c4203ac01d00ea0ed405ec007130102ae003801d078a02ac060801d0d2609a404f81d107ce0ed405e40c181820294201801d076a03f42e7876d279a25848de88830e2103f652c822914bd03060528403003a02ac1da8b7f01822acc2e780a9155103061e2801c81570074132837c814b0074134809f08d5007600e80a5068601d412682630156030439784428183001c4c08355034a09143c380c08157029400e807501fa08fc05540fd849a25cc0408218815701d405281d103fa1d8a00ec2bb00ea007405582f901a60c9c0e182470086315414f40d3814a07f2055c0a5015603f406940c189be03042158441025a440a07ec2170d0a0c5c39082de81a7007405280fd0886010c03a80d281fb03f400ec075014a02ac00e80b90486045200ec007130209c418a828b003a04140e88335053e0ac48e78237021610cc2a991e50eda06dc09c800282171f0c0d58441086a3ba2082c1530e5e0a12069c3fd0c9a034c24c40fd814a059205bc4d7016e087c2158e98816f3a2c3b390f68157)))) (q (q (ReplayFast.packedGroup 6 0xde673867d006e058a00ac04b0cfa00340628767219a377400a804b00b100de025800d002b0f742bb4005807a02340028eab006e3a7401e80451d1e353c740804b002a00042948eb7036a15d4118823b027e397472b82d703e200ec97340458806353c0434037800a3aac01e8ce71d3a003402280870c8600da022c03d042e012c0344015800a00f402581db042e00540348e8e802b0014755803d0002012c0ed8015039e339c74e800d0806019c043828907ae190c0398f211d92070402d82b11cae38bc12f91c715c22b743a68eb4802b19b433586691cba3a3c1f1831d0a220142002c03d001a00040228ddd225600543198f8318ea1bd403290fb000a44e4039866d254641aa039c06511ee019c14483d7014e1512002c00d1bba1bd403290fb0c86012c334810100ce0a241eb851f251a3c84898805b1dfa0ac4002825f238e2b8456e874d226d019610b804b0cd6019407881e72645005601e80fb04c2012c0788ddd013a00540ed4045807a00040228073009603ec078826107be3694377809d8cd6085c1ed84750e3e072c68c4073885a00f400686431a9e01cc6df803780960c5c1c88241006e0dca039c04b1a9e085c034c0f10495019613082170e3e3b24342404587be00f402583af008a01660ed8ecf0139011601e804b0aee37f40b1800d07b900f61498285007a011402c912b236e3aaa02cc44708823a72022c293050a00f418d8ea2807b00f41448239042e353a01ec2df038500d602084dc800300047e9402f809601740e84027808a4efc068400185e2093400080271ca61d9c1ef8fdd1a9e3f02013c001004e07ec7e0824303ad009e7e48211085624d47ee400184f203647e0802f08c2115c7ee8fc9004e0004245848d1fc23b1401e800704e601a406a847d0725009e7e4865704e21c3438a87131fc23f942b98237000e08ac7d38fad004e02d4524830f0ee63fa433787890f0e019469c89850fd601ca017c0d91f82012c0ed8e53005e11547ee80350e2a1c4c7f08fe5000e12f478a8103148a1234762827301ad00d63178e53006a3b140698574805f394c06c8fc903be00bc02c822d1f5a199408684f6805f1c34003818b01be3f8412680d908aa11847e08fc91ca6122c31a802f148a047c1168fac81bf001c0c5827101be08e42cc821d05c61b74141827304da08b422884591d8a3e9c7d68fc10b6e394a06fc63f000e062c13880d908aa11841168fc10ae6394c13d86db04e609b476281131f4d0366025845d074e116c7ee844f1f923f4c729810d0aea01341788ed708023e9c3248ecb0e2a3f82069c24d00960bc400387ce819b0a2413c82e4819729440e68b1e80cb1a7c03240c78e720aaa060c12703b502de2f58a3e816702dc05940b9811a02e2059ceed1dde33cc7714067803a02cc20180670aee090c05c40b79dea485477240678166217c059800708060074138875f00ce490c021810e8167100c05983e9080602dc04680808177260417788cc816f353c059c403011a110a057c1bf1a3d02ae0998ab4814f3b2450840a5839a291a04cc76d163d0236025857681170f4c12540838516113c1a3408188ca045203bd2e326a501ce041836b0db5019632382b280c3012c0fe405d833e01e2025c00700820a044c0805d00c2096c02581470e2204ec13781d5237a25849e68b0e80c3017410e81e080bb012c134828100c2001c02e806512ee47b2032c04b050209a403281a900c2001c02e81ed1e42091c0398977030101ce147827c80bb0074025826900ca06a4039810104c207ac15a83b70f260172039c041003a012c134806500c2003414081df05f20bb403b8ff127920f94305861502ea05840b883910dae4c6c276877c80c300740208061101a0a1c025806504d20f0c075807303be3fc49e488930c161032039c041009606a41348281003a01844068287078603ac032800703463c840f68137048e033419582c1037215743c986e1016d01861c4806100ca09a400e8271098209040b14061809606a403282690502007481793c911260bc49af88b1078e286a02dc2db079a1f4a025c00704d2012c00e824104c20c5c6a7810100ca0a04020898103160ad403080af138d012e025826900820074003817080970074134808d000e062c0068281009601cc1788127062e016c3f28329072203d433c4073809601040468007003a09a40c5800d00ca0a0433a808104e20bc420e83910246003c0398d35068e034417583e11a1e05840ad87e5038e084c074404b80820a04046800713020074134818b001a0194025812d03ee37e404581b8809701040468007003a09a40c58065059e058426d891f00aa012c0ef8127016e0044966404b80820154134825d001a019414082f900963c840a082470eea37d2046c269001a019414081771b963a4c0468fcd05f2418c04c9129014a029c1388141026200bc86140a7814a085c0bb828104d20194020800d011a02648948dcb01f20f844c0812d00e6141c48f9334814b05dc1348065008202341b890c3014a03e405740a584d20194046828102ee0dc48618e93005e003404c912905f2418c0988fcc81333f346e58675010210741c8807306e20f8479882052185023604690f104d2010414080071302101474981df1e423c8c19d90ad000a3bd400d862904be02648948d39061e) (q (ReplayFast.packedGroup 6 0x14c0e78d4f0cda017451f83410ede42c4122809280a7001c00a800f0016456c035876f007e28fa00dc271000e0074007800b0082076c526801b0472159c2cb80ef2676450200dc007148e001c00e800b0042062c007804103b62914526801b075a4cec0ce8025801e002c6a78a8300d5006e003800b148a0cdc007804103b6157c00d885f21a1005600380150016003c02080cb03b5005600782ad003a001c005800f0082076c17a80150efe29242ab87650342093c526808912161b7406b80250daa3c2401f86ac804b001c00e800b01ae1b7448580531e110056003801d001e0bd43b281a1049e002c02081db004a022448586dd149e001c00580d7148a40047848953002a48c41a08d4b148d0096156800f800e29040128271003a0f2402f80070016291402582b9149e16fc51b83ab001e1bcc51e400f803a001c1e48a37075629340058a4500960ae4527896912a620642df800f0e2201540348a3f106e292402d919f025e0112034c01d000e29340058a4512d22564414833f135e1dec51d829b0111017e02582528087001c51b4025800e002c1e480dc801f001c50e400b80d2001c0078a41073e09c40038025006a29242ab805f06da002c19c834b1502112452a8b1500462992005c271000e0db401280351492017c156800704e20eec02082170112010c3a28a811a120e6416582a108ee0c1400591f5044a16c419681f31375010e0038043155217a45324043803a001c52686b5072e1f044a69175213604aa012c01d000e29340fe8279001a4cec0218255004a01be00e827906a204741a8827900d60e64165897119ba1a6c294822b03bd01ae0038041116a01aa012c27104f2059c0b4852b0a5a14840918025000e095402082ad00de22d41f4806a80df00741a883bb07320b2c4a492e10d3611dc80a83a080d7001c0208a810dc204fc7c54043800e007413c80410e6e0014296813f116a3e340e7866d00b9003e0078043073e017e0038a508087001c520401184e211d402082170f6a095450b801105be49d402184c280230334002400f84e2001c035800f00220d4c0ec4011803a001c035800f14e6293452c904b12c248c454381fd0a8e012c1ac933b05fd003e3ec804100ce0c840068007003a09c4190847503fa017c0089243068e13e49359199097a003c2d1405f84e200740038475042e130c1c290490a3a133434280e3019e017a035c2a1000e07f402581d880d3001c1e4806102e5019e00383f9000501960ef81d100ca37346e58af080cb01945788ccb018a364a032cccd018a3652031c21d0335017e10b80b080bb0d440cc405b952e0a6202cc0410d89015e00e8330808b012c103404380964c5200bc017032100f613c83be8077017493e403784f21f52014c279253d0076003801d057605ca000c029000100b619a80b8803f0d4414a4019800e1df200ac007016d004e1cc8ad0801f001c23a8271098603d400784ef062e012c13c801326820bc40b98257049e49da009c279062e077c3338036801307f46668ccb072200240f98e9b08ea085c1388527047a3a64009902f0f1e3a4a009c04b025211d413884c300de00b2004c00704e2391c00a80191d360024741851113020db446640099c8e005400c8e9b0076012c2bb844f051611d41d084551d26104c6668ccb0722085c138800909ea1cec30c4009800e332c00f8013001200f201dc00705be045c748401983fa001c6668ccb0722005401d8675135a0064009801f0e7e11d42648083074200f636180d08077025418b4015999a332c1c88475042e09c42848a17007614bc28f91f309863a0c221808105be190c0ae81ef061e07a402880150436396a01dcccd199611d410b803b15e207f201dc3031d363334665839109de09c423a8217142e391c8f984c31d06018c460873303e2396c0388673006e0054434811a806f11d41d081df02b2073a018c00705d6049c3388475042e12bc25588690d5618ac4ff82a5006213bc0f24003800600d4020822f005305340a58b0c8007001c3c3804102de34fc69e8035000600a41c884e903fa151c17889a9039a032c13f8b0c80531e1c020816f000600d401d82c680071e1c020816f006a000c0218e51007a085c1388d3f00523f6c0a9845f000e057c14540299fa208dc12480291f49000e0038787008205bc7e882bb149a00dc7ed87150e2600040018fe304aa015c14e8a5c808709c43c38035042e022c0cb8fb2807b159c2bb8fd68077001c15680d70bd63b0a01bc787008205bc7e8803b048600da01dc007008205bc3c38001055a015a01bc10d1ca100ce0558b0a802b01242dc40098f7213cc1c84005800a01e41d38007000a01e41268009000205e40c18033048a00dc0369355002900de03c8077070500ce7b5907d21264d4c8ed806d01d900567ba8f8319e63e32004c007000a017c002823f000a010c050806b13fe000401b80090a121fbc9668015007600cc8368543214500ee002800108560d6c849854320d5005684391130f3a4432004c037000a010c050806b248627fc00a80010012093496780bb007623e40a6803d1ef610ac019403d82fa421c85780af20b100ee92180c0806f3b3c0028043006d005600283270086005401bc9ff06d1005602f8005807a012c002867d02c6005474e8cf31d0200dc0ed8ecf0ae9) (ReplayFast.packedGroup 6 0xd145854001801e001c03a8005002600440bb8b1500a2000403f933b05e63a4a000c00f0022000412a824f025e02d458e80e71619001e00980070022000412780050006016406182cb06960e6412a817725c6471c93c8305044a3372003c279010900160bb813e800305dc09f8005002e0bec0038011069605dc97191e10001005e00c8011000a05dc97192790042009c17880170342018c001881700b10086156801080330044002817705de0ab4971802724f20bc400bc00f002601c4039801b1d8238ac0c38ee0800b00440108017128200640098177000a036c29582f30849008600b8019002205dc010802300d6028433689bb01b60012011c97b0a5a0012010c3570021006603a856700263a8a00bc01302ee005c989837a802f004c00b804d06f5005e0bb8016802700a40094017a73a00da009c017002609e4008801900420d5c1844013801e2c5400b808f012e0624008801905de001c01480131616008c58e40138732004c4c7835706de0dd4001824f02f500a6008801902ee00a409f803b07320b3411b8304805300440bb8357027d00860078011162a158400c82ef02ee12a40198f8680330064014801700421fb439c9369044100a600880170042087412a809a8043004400c80c7003e00841158cdc8043004400c801f018e06bc188401fa2ee008200cc01102ee0bd400c80030776007c04882d106a208ac197401f80220bd400c800312e202a437040198032005c13c8cc3002e05dc1ff80288033004400c86e112e2059c008834b073208dc01d894a80330f3c00bc01102ee0ab411f822b048600641dd801723d20ccc98e80b10062007c37091770586179c029401f801e00441778499095214ac0884017801e00640bb82370022007c3c08077092a0084177801716150086370897f073a09540ca401f803e00440bb82a100ba090c0618020803f004400c8177049e0e34058801e803305dc121823f005a01b402192ad00ee006403f933b0b9900b600881770542090c02e802d055a020403e8039006300440bb82ad01020a8402e807d0062217a01cc031001e0044156803900e202ca016c00305ea34e4010c02d066a049c9bd400380f6000a00cc17700a1005e007817700ee2c5416b834501561d4c3708f67048a3e2c99d8050802305dc107400f801e012401e8017009e00d405e809d009607f400c803f2676154c02b821d069a0af45c0802107724f3415389630e8a209c18f81f50021015e00c802516fe1acc04e804b0fa2221201fc017013a012c0fe8019004a0d9410e8b7f0d6600fa027c04f00ae0c8402081da809f00f4027804103b607f414e800c809f4cec00b809d009603dc0fe8b6300320ec402f85d30ede1f7c4b089632462209c0fa887b0d560254008831f0e8a029c3d1403d802e013c01e806500c2015c02f40618082076c1cf8ace80bf01fc99d8017013a028c02582b900c22dfc00c86b30b7e017a032c017009e00f401a80bd013a028c02582b903fa2dfc00c86b3004a16fc01f933b00bf021c57c403f802e027402581fd06fa024c043854d223a01a488c403d807e005c3ec86e90b92051c02f803d006a0274025802a80bf4cec03f82a8809f2ae40208b3c8093003c045804100f100461d18088801b0044006821700ce0bac024804f00be0192033c2a1010500460068475042e095416f8005011a0044293852b02d2019a046c08d05bd015e1bc805680cb11d410b827900960a2c04081df00ca2bc403f923f00ea022a027c0af014a1312024c04b08ea0f6c3428127209201242668188805f120c0174007800e02ea00ec01d009d002e163800a804f001c0134047803a011a05ac007019501de00380768163001c10140af803a0982053c0070e15029600e82408147001c09d40a1803a073a04ec00703b10256003801d017d00e600e80390015018e00e806281271de4005408b803a2b2a043c0070e11020e00382d88103001c1f7407f89b6002a03cc00b003a1e9203ac07f001501ce00e858480570074015407184a2002a037c00702d501ae00e810080d3007420d4067800e19e202fc01d24e5017600391de80b72484005405599be002a029c01d056d014600e92030015010e00380a0807f0384005402589aa002a00dc01d0db9005e0e9800a802b007458d400f839a002e003800b001e01040ed80150ac202940214015803a001c007801b04aa005c005804103b600545228a4d00ea00943598a470e9a1efc4a99231146a28fc01f86e1116a0144169827914910146003800f003609540208a810fb50096003800f00360954527401b84e2001c005800f0082076c00d833d004a00fc51f834100a215841ab909c80a3001c523401b84e2003c1b680070016003c00d803f004b001c0078a810dc201041bb401b802e09e400780150fb2019a00bc271001e0db40038a47003a001c526801714924cec046800b001e01040ed8555002a29149508337147e00fc03588b5027e0c6200bc01d000e1424005818b001e2914526933b00a6008400d8025002e073c6a7866d0146005486590b320b61dbc0284025803a001c005818b001e291452691230d660eb455480250191006e00e80070036293499d800b0316003c02081db0a5609840378fcd146e052451f405380360014295852d003a001c526933b002a003c005804103b6))) (q (ReplayFast.packedGroup 3 0x9e402081db055a0032001c001008207e2000c00f000e151c002801302ee01445868341000209e458a807500fe4cec00180b50ede0ecc4a188c9089a0cdc004800a80074cec03a80110026093c0238eaa800300140008013002205dc001816f049e15d2003c00f000a0044000801302ee06141d481fd00de2c542b0802100e2006c00e4005800a00440038351001e2c542b08001002e3d8c0098e3700ea09e40088b0b162e1d4c1118f67163a007c0d080991ed1005e007835e800f0044000839906961254165800700320042002c0110672001400b801984aa1cda00bc2cb00220e64000894b000f4a4c1b14005801e) (q (ReplayFast.packedGroup 2 0x1458e800700122c24670805526762ad404f867d004a120402581d107ce125c14d8070801300040078015000a2c74670800700aa336c4ac8829267619f42408ab500b602b491b89af01122c2c19c8b0d008a0b2c01787b2800f00040078ab5009607f45894005859e000c015804b041d000e00080350006) (ReplayFast.packedGroup 0 0xf00062c3c000800f002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37416 : (runProg 6 (evenMask 217) (s37416,get4 s37416 0) p37416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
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
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37416 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3300,Z7513,(R u1 Z3 1)⟩,⟨Z908,Z4575,Z908,Z908⟩,⟨(R Z1763 u106 106),Z5432,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2491 49),(R Z6672 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3540,Z7698,(R Z162 u20 20)⟩,⟨Z1166,(R Z4831 u106 106),Z1166,Z1166⟩,⟨Z1924,(R Z5736 u106 106),Z1924,Z1924⟩,⟨(R u60 Z2636 60),(R Z6847 u64 64),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u16 Z358 16),Z3758,Z7779,(R u16 Z358 16)⟩,⟨Z1353,Z5047,Z1353,Z1353⟩,⟨Z2157,Z6084,Z2157,Z2157⟩,⟨(R u103 Z2827 103),Z7017,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z570 16),Z4081,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1495 93),(R (R Z5147 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2299 45),Z6514,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3045,(R Z7269 u104 104),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3327,Z7533,(R u65 Z29 65)⟩,⟨Z979,Z4719,Z979,Z979⟩,⟨Z1819,Z5505,Z1819,Z1819⟩,⟨(R u113 Z2517 113),(R Z6710 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z189,Z3615,Z7721,Z189⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4871,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1960,Z5816,Z1960,Z1960⟩,⟨(R u113 Z2713 113),Z6864,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3801,(R (R Z7802 u64 64) u104 104),(R u65 Z434 65)⟩,⟨Z1394,(R (R Z5088 u14 14) u78 78),Z1394,Z1394⟩,⟨Z2219,Z6184,Z2219,Z2219⟩,⟨Z2868,Z7088,Z2868,Z2868⟩⟩,⟨⟨Z594,(R (R Z4142 u14 14) u78 78),Z594,Z594⟩,⟨(R u93 Z1533 93),(R (R (R Z5174 u14 14) u78 78) u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2319 109),Z6560,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3072 60),Z7315,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,Z7549,(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4757 u14 14) u78 78),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1835,Z5593,Z1835,Z1835⟩,⟨(R u113 Z2550 113),Z6768,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z266,Z3651,(R Z7741 u104 104),Z266⟩,⟨(R u88 Z1251 88),(R (R Z4911 u14 14) u78 78),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5988,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2768,Z6927,Z2768,Z2768⟩⟩,⟨⟨(R Z509 u106 106),Z3861,(R Z7822 u64 64),(R Z509 u106 106)⟩,⟨(R u60 Z1423 60),(R (R Z5106 u14 14) u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2239,(R Z6291 u64 64),Z2239,Z2239⟩,⟨(R u113 Z2939 113),Z7174,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4169 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1590 93),(R Z5216 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2357 109),(R Z6599 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3180 u64 64),(R Z7361 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3491,(R Z7605 u104 104),(R u1 Z102 1)⟩,⟨(R Z1116 u24 24),(R Z4778 u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1864,Z5658,Z1864,Z1864⟩,⟨(R u49 Z2589 49),Z6830,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z308,Z3696,(R Z7758 u64 64),Z308⟩,⟨Z1316,Z4964,Z1316,Z1316⟩,⟨(R Z2052 u39 39),Z6020,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2786,Z6987,Z2786,Z2786⟩⟩,⟨⟨Z546,Z3883,Z7846,Z546⟩,⟨(R u29 Z1468 29),(R (R Z5126 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2258 60),(R Z6400 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7240 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R Z4219 u79 79),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5267 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,Z6632,Z2435,Z2435⟩,⟨(R Z3235 u64 64),(R Z7391 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3310,Z7517,(R u1 Z15 1)⟩,⟨Z927,(R Z4595 u106 106),Z927,Z927⟩,⟨(R Z1787 u39 39),Z5441,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2505 49),Z6681,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3574,(R Z7705 u104 104),(R Z166 u20 20)⟩,⟨(R Z1172 u24 24),Z4839,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1935,Z5746,Z1935,Z1935⟩,⟨(R Z2651 u20 20),Z6851,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z366,Z3762,Z7784,Z366⟩,⟨Z1357,(R (R (R Z5059 u14 14) u78 78) u79 79),Z1357,Z1357⟩,⟨Z2189,Z6128,Z2189,Z2189⟩,⟨(R u103 Z2833 103),(R Z7030 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z574,Z4118,Z574,Z574⟩,⟨(R u93 Z1499 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2304 45),Z6524,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3049 u124 124),Z7278,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3339,Z7537,(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4738,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1823,Z5521,Z1823,Z1823⟩,⟨Z2522,Z6725,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z207 1),Z3619,(R Z7726 u64 64),(R u1 Z207 1)⟩,⟨(R u88 Z1236 88),(R Z4887 u106 106),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R Z1971 u104 104),Z5864,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2731,Z6872,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z447 65),Z3825,(R Z7806 u104 104),(R u65 Z447 65)⟩,⟨Z1404,(R (R Z5092 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2223,Z6214,Z2223,Z2223⟩,⟨Z2877,(R Z7129 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z601,(R (R Z4147 u14 14) u78 78),Z601,Z601⟩,⟨(R u29 Z1555 29),(R (R Z5179 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2323 109),(R Z6568 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7323,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3413,Z7553,(R u65 Z68 65)⟩,⟨Z1042,(R (R Z4762 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1839,Z5602,Z1839,Z1839⟩,⟨(R u113 Z2554 113),Z6772,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z277,Z3656,(R Z7745 u104 104),Z277⟩,⟨Z1278,(R (R Z4916 u14 14) u78 78),Z1278,Z1278⟩,⟨(R (R u103 Z2028 103) u104 104),Z5996,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2773,Z6948,Z2773,Z2773⟩⟩,⟨⟨Z518,Z3866,(R Z7831 u64 64),Z518⟩,⟨(R Z1434 u20 20),(R (R Z5111 u14 14) u78 78),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2243,Z6362,Z2243,Z2243⟩,⟨(R u60 Z2950 60),Z7183,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4173 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1606,(R Z5229 u79 79),Z1606,Z1606⟩,⟨(R u45 Z2383 45),(R Z6604 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3195,(R Z7369 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R Z7610 u104 104),(R u65 Z116 65)⟩,⟨(R u88 Z1125 88),Z4801,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1868,Z5667,Z1868,Z1868⟩,⟨(R u113 Z2603 113),Z6834,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3712,Z7766,(R Z323 u39 39)⟩,⟨Z1322,Z4979,Z1322,Z1322⟩,⟨Z2083,(R Z6028 u64 64),Z2083,Z2083⟩,⟨Z2796,Z6995,Z2796,Z2796⟩⟩,⟨⟨Z558,Z3976,(R Z7852 u64 64),Z558⟩,⟨(R u29 Z1483 29),(R (R Z5132 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2273,Z6424,Z2273,Z2273⟩,⟨(R u60 Z3002 60),Z7246,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4247 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1723,(R Z5273 u79 79),Z1723,Z1723⟩,⟨(R u16 Z2450 16),Z6648,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3246,(R Z7397 u64 64),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3316 u124 124),(R Z7521 u64 64),(R u65 Z20 65)⟩,⟨(R Z959 u20 20),(R Z4651 u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1796 103),Z5458,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2509 113),(R Z6685 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z178,Z3585,(R Z7710 u104 104),Z178⟩,⟨(R u88 Z1181 88),Z4848,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1940,Z5774,Z1940,Z1940⟩,⟨(R u84 Z2670 84),(R Z6856 u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u88 Z382 88),Z3767,(R Z7790 u64 64),(R u88 Z382 88)⟩,⟨Z1362,(R (R (R Z5063 u14 14) u78 78) u79 79),Z1362,Z1362⟩,⟨Z2209,Z6148,Z2209,Z2209⟩,⟨Z2843,(R Z7060 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u16 Z578 16),(R (R (R Z4123 u14 14) u78 78) u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1504 29),(R (R (R Z5158 u14 14) u78 78) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2309 45),Z6536,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u60 Z3055 60),(R Z7291 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3355,(R Z7541 u104 104),(R u1 Z40 1)⟩,⟨(R u84 Z1024 84),(R Z4744 u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1827,(R Z5535 u106 106),Z1827,Z1827⟩,⟨(R u49 Z2526 49),Z6742,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3635,(R Z7732 u64 64),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4899,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R Z1976 u104 104),Z5954,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2746,(R Z6877 u64 64),Z2746,Z2746⟩⟩,⟨⟨Z469,Z3829,(R (R Z7811 u64 64) u104 104),Z469⟩,⟨Z1409,(R (R Z5097 u14 14) u78 78),Z1409,Z1409⟩,⟨Z2230,Z6260,Z2230,Z2230⟩,⟨(R Z2887 u104 104),(R Z7146 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z611,(R (R Z4152 u14 14) u78 78),Z611,Z611⟩,⟨(R u29 Z1565 29),(R (R Z5185 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2328 109),Z6578,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7349,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3460,Z7558,Z88⟩,⟨(R u93 Z1082 93),(R (R Z4767 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,Z5612,Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z6777,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3674,Z7749,(R Z294 u78 78)⟩,⟨(R u93 Z1292 93),(R Z4923 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2044,Z6004,Z2044,Z2044⟩,⟨Z2778,Z6952,Z2778,Z2778⟩⟩,⟨⟨Z525,Z3875,(R Z7836 u64 64),Z525⟩,⟨(R u84 Z1444 84),(R (R Z5116 u14 14) u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 Z2248 60),(R Z6372 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z2961 60),Z7204,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4182 u14 14) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u88 Z1647 88),(R Z5242 u79 79),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u45 Z2395 45),(R Z6612 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3206,(R Z7375 u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3505,Z7625,(R u65 Z126 65)⟩,⟨(R u88 Z1136 88),Z4811,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u45 Z1879 45),Z5694,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2613 113),Z6839,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3719,(R Z7770 u104 104),(R u103 Z336 103)⟩,⟨Z1341,Z4992,Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z6052,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2813 u39 39),(R Z7008 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z562,(R Z3984 u79 79),Z562,Z562⟩,⟨(R u93 Z1487 93),(R (R Z5137 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6444,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u60 Z3007 60),Z7250,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4366,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1736,(R (R Z5292 u79 79) u106 106),Z1736,Z1736⟩,⟨Z2473,Z6656,Z2473,Z2473⟩,⟨Z3260,(R Z7493 u104 104),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,Z7525,(R u65 Z25 65)⟩,⟨(R u84 Z968 84),Z4679,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1809 103),(R Z5489 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2513 113),Z6696,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3594,Z7715,(R u84 Z184 84)⟩,⟨Z1190,Z4858,Z1190,Z1190⟩,⟨Z1948,(R Z5800 u106 106),Z1948,Z1948⟩,⟨(R u49 Z2682 49),(R Z6860 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,Z3794,(R Z7798 u104 104),Z406⟩,⟨Z1374,(R (R (R Z5068 u14 14) u78 78) u79 79),Z1374,Z1374⟩,⟨Z2213,(R Z6166 u64 64),Z2213,Z2213⟩,⟨(R (R Z2864 u24 24) u64 64),Z7084,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4134 u14 14) u78 78),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1527 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2315 109),Z6546,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3062 60),Z7311,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3373,(R (R Z7545 u64 64) u104 104),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4753 u14 14) u78 78),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1831,Z5541,Z1831,Z1831⟩,⟨(R u49 Z2530 49),Z6757,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3644,Z7736,Z247⟩,⟨(R u88 (R u84 Z1244 84) 88),(R (R Z4907 u14 14) u78 78),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨(R u103 Z2020 103),Z5974,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2754,Z6887,Z2754,Z2754⟩⟩,⟨⟨Z488,Z3854,(R (R Z7817 u64 64) u104 104),Z488⟩,⟨Z1413,(R (R Z5102 u14 14) u78 78),Z1413,Z1413⟩,⟨Z2235,Z6274,Z2235,Z2235⟩,⟨(R u113 Z2921 113),(R (R Z7151 u64 64) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z615,(R (R (R Z4163 u14 14) u78 78) u106 106),Z615,Z615⟩,⟨(R u29 Z1569 29),(R (R Z5192 u14 14) u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2332 45),Z6588,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7355,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3471,(R Z7587 u64 64),(R u1 Z92 1)⟩,⟨Z1095,(R Z4773 u79 79),Z1095,Z1095⟩,⟨Z1854,Z5643,Z1854,Z1854⟩,⟨(R u49 Z2579 49),Z6809,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3689,(R Z7753 u64 64),(R Z298 u78 78)⟩,⟨Z1309,Z4955,Z1309,Z1309⟩,⟨Z2048,Z6012,Z2048,Z2048⟩,⟨Z2782,(R Z6958 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z534,Z3879,(R Z7841 u64 64),Z534⟩,⟨Z1451,(R (R Z5121 u14 14) u78 78),Z1451,Z1451⟩,⟨Z2253,Z6382,Z2253,Z2253⟩,⟨Z2990,Z7208,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4187 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5259 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2411 109),(R Z6622 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3211,Z7383,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3531,Z7691,(R u65 Z130 65)⟩,⟨Z1148,(R Z4819 u106 106),Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z5719,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),Z6843,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,Z3737,(R Z7774 u104 104),Z353⟩,⟨Z1348,Z5016,Z1348,Z1348⟩,⟨Z2145,(R Z6070 u104 104),Z2145,Z2145⟩,⟨(R u103 Z2819 103),(R Z7012 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4052 u14 14) u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1491 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2293 u124 124),(R Z6502 u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3038,Z7259,Z3038,Z3038⟩⟩,⟨⟨(R Z904 u20 20),Z4554,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1759 u106 106),(R Z5306 u79 79),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6666,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3293,Z7498,Z3293,Z3293⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3304,(R Z7514 u104 104),(R u1 Z4 1)⟩,⟨(R u84 Z920 84),Z4583,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1765,Z5434,Z1765,Z1765⟩,⟨(R u49 Z2493 49),Z6674,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z163,Z3555,Z7699,Z163⟩,⟨Z1167,Z4833,Z1167,Z1167⟩,⟨Z1925,(R Z5737 u106 106),Z1925,Z1925⟩,⟨(R u60 Z2639 60),(R Z6848 u104 104),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z360,Z3759,Z7780,Z360⟩,⟨Z1354,Z5049,Z1354,Z1354⟩,⟨Z2158,Z6092,Z2158,Z2158⟩,⟨(R u103 Z2829 103),Z7025,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u16 Z571 16),Z4082,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1496 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2301 45),Z6516,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3046 u124 124),(R (R Z7271 u64 64) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3328,Z7534,(R u65 Z30 65)⟩,⟨Z988,Z4731,Z988,Z988⟩,⟨Z1820,Z5508,Z1820,Z1820⟩,⟨(R u113 Z2518 113),(R Z6712 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z3616,(R Z7722 u64 64),Z194⟩,⟨(R u88 (R u84 Z1233 84) 88),Z4872,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z1967,(R Z5843 u106 106),Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z6868 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3813,(R Z7803 u104 104),(R u65 Z440 65)⟩,⟨Z1395,(R (R Z5089 u14 14) u78 78),Z1395,Z1395⟩,⟨Z2220,Z6192,Z2220,Z2220⟩,⟨Z2871,Z7089,Z2871,Z2871⟩⟩,⟨⟨Z595,(R (R Z4143 u14 14) u78 78),Z595,Z595⟩,⟨(R u93 Z1535 93),(R (R (R Z5176 u14 14) u78 78) u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2320 109),Z6564,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7316,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,Z7550,(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4758 u14 14) u78 78),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1836,Z5594,Z1836,Z1836⟩,⟨(R u113 Z2551 113),Z6769,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3652,(R Z7742 u104 104),(R Z268 u14 14)⟩,⟨Z1254,(R (R Z4912 u14 14) u78 78),Z1254,Z1254⟩,⟨(R (R u103 Z2025 103) u104 104),Z5990,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2770,Z6930,Z2770,Z2770⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3862,Z7824,(R (R Z510 u78 78) u106 106)⟩,⟨(R u60 Z1426 60),(R (R (R Z5108 u14 14) u78 78) u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2240,(R Z6292 u64 64),Z2240,Z2240⟩,⟨Z2942,Z7177,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4170 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1592 93),(R Z5218 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2358 109),(R Z6600 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3181 u64 64),(R Z7362 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3493,(R Z7606 u104 104),(R u1 Z103 1)⟩,⟨(R Z1117 u24 24),(R Z4780 u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1865 u104 104),Z5659,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2590 49),(R Z6831 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z314,Z3707,Z7760,Z314⟩,⟨Z1318,Z4968,Z1318,Z1318⟩,⟨(R Z2053 u39 39),Z6022,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2787,Z6992,Z2787,Z2787⟩⟩,⟨⟨Z547,Z3884,(R Z7847 u64 64),Z547⟩,⟨(R u29 Z1470 29),(R (R Z5127 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2259 60),Z6408,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7241,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(R (R Z4227 u79 79) u106 106),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5268 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u16 Z2442 16),Z6634,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3237,Z7393,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3311 u124 124),Z7518,(R u1 Z16 1)⟩,⟨Z934,Z4599,Z934,Z934⟩,⟨(R Z1788 u39 39),Z5449,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2506 113),Z6682,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3575,(R Z7706 u104 104),(R Z167 u20 20)⟩,⟨(R u88 Z1175 88),Z4844,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1936,Z5748,Z1936,Z1936⟩,⟨(R u84 Z2661 84),Z6853,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u16 Z368 16),Z3763,Z7785,(R u16 Z368 16)⟩,⟨Z1358,(R (R (R Z5060 u14 14) u78 78) u79 79),Z1358,Z1358⟩,⟨Z2197,Z6136,Z2197,Z2197⟩,⟨Z2835,Z7032,Z2835,Z2835⟩⟩,⟨⟨Z575,Z4119,Z575,Z575⟩,⟨Z1500,(R (R Z5153 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u45 Z2305 45),Z6528,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3050 u124 124),Z7280,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R Z7538 u64 64),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4739,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1824,Z5527,Z1824,Z1824⟩,⟨(R u49 Z2523 49),Z6726,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,(R Z7729 u64 64),(R u65 Z221 65)⟩,⟨(R u88 Z1237 88),(R Z4888 u106 106),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R Z1972 u104 104),Z5871,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2734,(R Z6873 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z452 65),Z3826,(R (R Z7807 u64 64) u104 104),(R u65 Z452 65)⟩,⟨Z1406,(R (R Z5093 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2224,Z6228,Z2224,Z2224⟩,⟨(R u88 Z2879 88),Z7132,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z605,(R (R Z4148 u14 14) u78 78),Z605,Z605⟩,⟨(R u29 Z1556 29),(R (R Z5181 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2324 109),(R Z6570 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7330,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,Z7554,(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),(R (R Z4763 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1840,Z5603,Z1840,Z1840⟩,⟨(R u113 Z2555 113),Z6773,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z286,Z3668,(R Z7746 u104 104),Z286⟩,⟨(R u93 Z1281 93),(R (R Z4917 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,(R Z5998 u104 104),Z2041,Z2041⟩,⟨Z2774,Z6949,Z2774,Z2774⟩⟩,⟨⟨Z519,Z3868,(R Z7832 u64 64),Z519⟩,⟨Z1440,(R (R Z5113 u14 14) u78 78),Z1440,Z1440⟩,⟨Z2244,Z6365,Z2244,Z2244⟩,⟨(R u60 Z2957 60),Z7186,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z750,(R (R Z4174 u14 14) u78 78),Z750,Z750⟩,⟨(R u16 Z1618 16),(R Z5230 u79 79),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u45 Z2385 45),(R Z6606 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3196,(R Z7370 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R (R Z7611 u64 64) u104 104),(R u65 Z117 65)⟩,⟨(R u88 Z1133 88),Z4804,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1869 u104 104),(R Z5689 u106 106),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2604 113),Z6835,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3713,(R Z7767 u64 64),(R Z325 u39 39)⟩,⟨Z1323,Z4980,Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z6030,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2808 u39 39),Z6999,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z3978 u14 14) u78 78),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1484 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2275,Z6428,Z2275,Z2275⟩,⟨(R u60 Z3003 60),(R Z7247 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4250 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1725,(R (R Z5278 u79 79) u106 106),Z1725,Z1725⟩,⟨(R u16 Z2453 16),(R Z6651 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3255,Z7490,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,Z7522,(R u65 Z21 65)⟩,⟨(R Z960 u20 20),(R Z4659 u106 106),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1797 103),Z5460,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2510 113),(R Z6686 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3589,(R (R Z7711 u64 64) u104 104),(R u84 Z179 84)⟩,⟨(R u88 Z1182 88),Z4849,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1943,Z5784,Z1943,Z1943⟩,⟨(R u84 Z2673 84),(R Z6857 u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u88 Z385 88),Z3773,(R Z7795 u64 64),(R u88 Z385 88)⟩,⟨Z1368,(R (R (R Z5064 u14 14) u78 78) u79 79),Z1368,Z1368⟩,⟨Z2210,Z6150,Z2210,Z2210⟩,⟨Z2846,Z7066,Z2846,Z2846⟩⟩,⟨⟨Z579,(R (R (R Z4124 u14 14) u78 78) u79 79),Z579,Z579⟩,⟨(R u29 Z1505 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2312 45),(R Z6538 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3056 60),Z7307,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R Z7542 u104 104),(R u1 Z41 1)⟩,⟨(R u84 Z1025 84),Z4746,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1828,Z5536,Z1828,Z1828⟩,⟨(R u49 Z2527 49),Z6746,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,(R Z7733 u104 104),(R u65 Z233 65)⟩,⟨(R u88 Z1241 88),Z4903,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u103 Z2015 103),Z5958,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2748,Z6881,Z2748,Z2748⟩⟩,⟨⟨Z475,Z3830,(R (R Z7814 u64 64) u104 104),Z475⟩,⟨Z1410,(R (R Z5098 u14 14) u78 78),Z1410,Z1410⟩,⟨Z2231,Z6268,Z2231,Z2231⟩,⟨Z2893,(R Z7147 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4155 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z5186 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2329,Z6580,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7351,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3462,Z7559,(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),(R Z4770 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z5621,Z1848,Z1848⟩,⟨Z2575,(R Z6778 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R Z295 u78 78),Z3675,Z7750,(R Z295 u78 78)⟩,⟨(R u93 Z1293 93),(R Z4925 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2045,Z6006,Z2045,Z2045⟩,⟨Z2779,Z6953,Z2779,Z2779⟩⟩,⟨⟨Z528,Z3876,Z7838,Z528⟩,⟨Z1445,(R (R Z5117 u14 14) u78 78),Z1445,Z1445⟩,⟨(R u60 Z2250 60),Z6376,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z2962 60),Z7205,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4183 u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u88 Z1650 88),(R Z5245 u79 79),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u45 Z2398 45),(R Z6618 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3207,(R (R Z7376 u64 64) u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3506,Z7688,(R u65 Z127 65)⟩,⟨(R u88 Z1137 88),Z4815,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1894 u39 39),Z5700,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2614 113),(R Z6840 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3722,(R Z7771 u104 104),(R u103 Z342 103)⟩,⟨Z1342,Z5002,Z1342,Z1342⟩,⟨(R u109 Z2128 109),Z6058,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2815,(R Z7009 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R Z563 u79 79),Z4030,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1488 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2290 u106 106),(R Z6448 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u60 Z3009 60),Z7251,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4474,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1737,(R (R Z5293 u79 79) u106 106),Z1737,Z1737⟩,⟨(R Z2482 u104 104),Z6660,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3261,Z7494,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,Z7529,(R u65 Z26 65)⟩,⟨(R u84 Z970 84),Z4687,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z1810 103),(R Z5490 u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2514 113),(R Z6700 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z185,Z3596,Z7716,Z185⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4859,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1950,Z5807,Z1950,Z1950⟩,⟨(R u49 Z2693 49),(R Z6861 u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3795,(R Z7799 u104 104),(R u1 Z408 1)⟩,⟨Z1375,(R (R (R Z5069 u14 14) u78 78) u79 79),Z1375,Z1375⟩,⟨Z2214,(R Z6168 u64 64),Z2214,Z2214⟩,⟨(R (R Z2865 u24 24) u64 64),Z7085,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4135 u14 14) u78 78),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1528 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2316 109),Z6548,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3066 60),(R Z7312 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,Z7546,(R u1 Z45 1)⟩,⟨(R u84 Z1030 84),(R (R Z4754 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1832,Z5547,Z1832,Z1832⟩,⟨(R u49 Z2531 49),Z6759,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z251,Z3645,Z7738,Z251⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R Z4908 u14 14) u78 78),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R u103 Z2021 103),Z5978,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2759,Z6903,Z2759,Z2759⟩⟩,⟨⟨Z499,Z3858,Z7818,Z499⟩,⟨Z1414,(R (R Z5103 u14 14) u78 78),Z1414,Z1414⟩,⟨Z2236,Z6284,Z2236,Z2236⟩,⟨(R u113 Z2927 113),Z7165,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4164 u14 14) u78 78) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5211 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2334 45),Z6592,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7356,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3472,(R Z7589 u104 104),(R u1 Z99 1)⟩,⟨Z1101,(R Z4774 u79 79),Z1101,Z1101⟩,⟨Z1858,Z5645,Z1858,Z1858⟩,⟨(R u49 Z2586 49),(R Z6810 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3690,Z7754,(R Z299 u78 78)⟩,⟨Z1310,Z4956,Z1310,Z1310⟩,⟨Z2049,Z6014,Z2049,Z2049⟩,⟨Z2783,(R Z6963 u104 104),Z2783,Z2783⟩⟩,⟨⟨Z536,Z3880,(R Z7842 u64 64),Z536⟩,⟨(R u84 Z1453 84),(R (R Z5122 u14 14) u78 78),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u60 Z2254 60),Z6392,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z2993 u106 106) u124 124),Z7209,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4194 u79 79),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5262 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6624 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3232 u64 64),Z7386,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3533,Z7692,Z139⟩,⟨Z1160,Z4825,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5724,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2626,Z6844,Z2626,Z2626⟩⟩,⟨⟨Z354,Z3738,(R (R Z7775 u64 64) u104 104),Z354⟩,⟨Z1349,Z5017,Z1349,Z1349⟩,⟨Z2150,Z6078,Z2150,Z2150⟩,⟨(R u103 Z2821 103),(R Z7013 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z567,(R Z4056 u79 79),Z567,Z567⟩,⟨(R u93 Z1492 93),(R (R Z5143 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6504 u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3042,(R Z7264 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R Z905 u20 20),(R Z4563 u106 106),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1760 u106 106),(R Z5308 u79 79),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6668,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3294,Z7499,Z3294,Z3294⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3305,Z7515,(R u1 Z5 1)⟩,⟨(R u84 Z923 84),Z4586,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1773,Z5438,Z1773,Z1773⟩,⟨(R u49 Z2494 49),Z6676,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3560,Z7703,(R Z164 u20 20)⟩,⟨(R Z1169 u24 24),Z4836,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1927,Z5739,Z1927,Z1927⟩,⟨(R u60 Z2642 60),Z6849,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u16 Z362 16),Z3760,(R Z7781 u64 64),(R u16 Z362 16)⟩,⟨Z1355,Z5050,Z1355,Z1355⟩,⟨Z2159,Z6094,Z2159,Z2159⟩,⟨(R u103 Z2830 103),Z7028,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z572 16),Z4083,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1497 93),(R (R (R Z5150 u14 14) u78 78) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2302 45),Z6520,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3047 u124 124),Z7272,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3333,Z7535,(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R (R Z4733 u14 14) u78 78),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1821,Z5510,Z1821,Z1821⟩,⟨(R u113 Z2519 113),Z6722,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3617,Z7724,(R u1 Z195 1)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4874,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1968,(R Z5848 u106 106),Z1968,Z1968⟩,⟨(R u113 Z2719 113),Z6869,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3821,(R Z7804 u104 104),(R u65 Z441 65)⟩,⟨Z1396,(R (R Z5090 u14 14) u78 78),Z1396,Z1396⟩,⟨Z2221,Z6208,Z2221,Z2221⟩,⟨(R u88 Z2873 88),Z7093,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z599,(R (R Z4145 u14 14) u78 78),Z599,Z599⟩,⟨Z1553,(R (R (R Z5177 u14 14) u78 78) u106 106),Z1553,Z1553⟩,⟨(R u109 Z2321 109),(R Z6566 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7318,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3386,(R Z7551 u64 64),(R u65 Z66 65)⟩,⟨(R u84 Z1035 84),(R (R Z4759 u14 14) u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1837,Z5599,Z1837,Z1837⟩,⟨(R u113 Z2552 113),Z6770,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3653,(R Z7743 u104 104),(R Z269 u14 14)⟩,⟨(R u29 Z1255 29),(R (R (R Z4914 u14 14) u78 78) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5992,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2771,(R Z6931 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z3863,Z7825,(R (R Z511 u78 78) u106 106)⟩,⟨(R u60 Z1429 60),(R (R Z5109 u14 14) u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2241,Z6358,Z2241,Z2241⟩,⟨Z2946,Z7181,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4171 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),(R Z5220 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2363 109),(R Z6602 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3182 u64 64),Z7364,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,(R Z7607 u104 104),(R u1 Z104 1)⟩,⟨(R Z1119 u24 24),(R Z4782 u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1866 u104 104),Z5662,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2591 49),Z6832,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z321,Z3708,Z7761,Z321⟩,⟨Z1320,Z4969,Z1320,Z1320⟩,⟨(R Z2054 u39 39),Z6024,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2791,(R Z6993 u104 104),Z2791,Z2791⟩⟩,⟨⟨Z548,Z3885,(R Z7848 u64 64),Z548⟩,⟨(R u29 Z1473 29),(R (R Z5128 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2261 60),Z6412,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z2999,Z7242,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4231 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5271 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u16 Z2444 16),Z6636,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3242,(R Z7394 u64 64),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3312 u124 124),Z7519,(R u1 Z18 1)⟩,⟨Z936,Z4615,Z936,Z936⟩,⟨Z1789,Z5455,Z1789,Z1789⟩,⟨(R u113 Z2507 113),Z6683,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3578,(R Z7707 u104 104),(R u84 Z175 84)⟩,⟨(R u88 Z1178 88),Z4845,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1937,Z5749,Z1937,Z1937⟩,⟨(R u84 Z2664 84),Z6854,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u16 Z371 16),Z3764,(R Z7786 u64 64),(R u16 Z371 16)⟩,⟨Z1359,(R (R (R Z5061 u14 14) u78 78) u79 79),Z1359,Z1359⟩,⟨Z2198,(R Z6138 u104 104),Z2198,Z2198⟩,⟨Z2840,Z7039,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4121 u14 14) u78 78) u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1501 29),(R (R Z5155 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2306 45),(R Z6532 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3051,(R Z7282 u64 64),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R Z7539 u104 104),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4740,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1825,Z5531,Z1825,Z1825⟩,⟨(R u49 Z2524 49),Z6727,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3632,Z7730,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4889,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R Z1973 u104 104),(R Z5923 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2737,Z6875,Z2737,Z2737⟩⟩,⟨⟨Z455,Z3827,(R Z7809 u104 104),Z455⟩,⟨Z1407,(R (R (R Z5095 u14 14) u78 78) u106 106),Z1407,Z1407⟩,⟨Z2225,Z6244,Z2225,Z2225⟩,⟨(R u88 Z2881 88),(R Z7137 u104 104),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z606,(R (R Z4150 u14 14) u78 78),Z606,Z606⟩,⟨(R u29 Z1557 29),(R (R Z5182 u14 14) u78 78),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2325 109),(R Z6572 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7331 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3422,Z7555,(R u65 Z70 65)⟩,⟨(R u29 Z1057 29),(R (R Z4764 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1844,Z5606,Z1844,Z1844⟩,⟨(R u113 Z2556 113),Z6774,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z289,Z3671,(R (R Z7747 u64 64) u104 104),Z289⟩,⟨(R u93 Z1286 93),(R (R Z4919 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2042,(R Z6000 u104 104),Z2042,Z2042⟩,⟨Z2776,Z6950,Z2776,Z2776⟩⟩,⟨⟨Z522,Z3873,Z7834,Z522⟩,⟨(R u84 Z1441 84),(R (R Z5114 u14 14) u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 Z2245 60),Z6367,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z2958 60),(R Z7187 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4175 u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5235 u79 79),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2386 45),(R Z6608 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3202,(R Z7371 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,(R Z7622 u64 64),(R u65 Z118 65)⟩,⟨(R u88 Z1134 88),Z4808,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1870 u104 104),(R Z5691 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2605 113),Z6837,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3716,(R Z7768 u64 64),(R u103 Z330 103)⟩,⟨Z1324,Z4981,Z1324,Z1324⟩,⟨(R u45 Z2089 45),Z6034,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2810 u39 39),(R Z7001 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z3979 u14 14) u78 78),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1485 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2277,Z6430,Z2277,Z2277⟩,⟨(R u60 Z3005 60),Z7248,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4251 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1726,(R Z5281 u79 79),Z1726,Z1726⟩,⟨(R Z2456 u64 64),(R Z6652 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3258,Z7491,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R Z7523 u104 104),(R u65 Z22 65)⟩,⟨Z962,(R Z4667 u106 106),Z962,Z962⟩,⟨(R u103 Z1798 103),Z5476,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2511 113),(R Z6687 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3591,Z7712,(R u84 Z181 84)⟩,⟨(R u88 Z1183 88),Z4854,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1945,(R Z5797 u106 106),Z1945,Z1945⟩,⟨(R Z2675 u124 124),(R Z6858 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u88 Z391 88),Z3774,(R Z7796 u64 64),(R u88 Z391 88)⟩,⟨Z1369,(R (R (R (R Z5066 u14 14) u78 78) u79 79) u106 106),Z1369,Z1369⟩,⟨Z2211,Z6154,Z2211,Z2211⟩,⟨Z2852,(R Z7067 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z580,(R (R Z4130 u14 14) u78 78),Z580,Z580⟩,⟨(R u29 Z1507 29),(R (R Z5160 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2313 109),(R Z6540 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3060 60),Z7309,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R Z7543 u104 104),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4747,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1829,Z5537,Z1829,Z1829⟩,⟨(R u49 Z2528 49),Z6748,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,Z7734,(R u65 Z239 65)⟩,⟨(R u88 Z1242 88),(R (R (R Z4904 u14 14) u78 78) u79 79),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u103 Z2016 103),Z5962,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2749,(R Z6882 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R Z480 u14 14),Z3833,(R Z7815 u104 104),(R Z480 u14 14)⟩,⟨Z1411,(R (R Z5100 u14 14) u78 78),Z1411,Z1411⟩,⟨Z2232,Z6270,Z2232,Z2232⟩,⟨(R u49 Z2908 49),(R Z7149 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4156 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5188 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2330 45),Z6582,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7353,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3463,(R Z7560 u64 64),(R u1 Z90 1)⟩,⟨(R u93 Z1088 93),(R Z4771 u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1852,Z5623,Z1852,Z1852⟩,⟨(R u49 Z2576 49),(R Z6798 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z296,Z3677,Z7751,Z296⟩,⟨Z1304,(R Z4926 u79 79),Z1304,Z1304⟩,⟨Z2046,Z6008,Z2046,Z2046⟩,⟨Z2780,Z6955,Z2780,Z2780⟩⟩,⟨⟨Z531,Z3877,(R Z7839 u64 64),Z531⟩,⟨(R u84 Z1447 84),(R (R Z5118 u14 14) u78 78),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2251,Z6378,Z2251,Z2251⟩,⟨Z2965,Z7206,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4184 u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1655 u80 80),(R Z5248 u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2409 109),(R Z6619 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3208,Z7377,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3527,(R Z7689 u104 104),(R u65 Z128 65)⟩,⟨Z1140,Z4816,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5713,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2615 113),Z6841,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3733,(R Z7772 u104 104),(R u103 Z345 103)⟩,⟨Z1343,(R Z5005 u106 106),Z1343,Z1343⟩,⟨(R Z2133 u106 106),Z6060,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u103 Z2816 103),(R Z7010 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4050 u14 14) u78 78),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1489 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6496,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3018,(R Z7256 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z883,(R Z4527 u106 106),Z883,Z883⟩,⟨Z1750,(R (R Z5296 u79 79) u106 106),Z1750,Z1750⟩,⟨(R (R Z2483 u80 80) u104 104),Z6662,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3263,Z7495,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3322,(R Z7531 u104 104),(R u65 Z27 65)⟩,⟨(R u84 Z971 84),Z4691,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1815,Z5499,Z1815,Z1815⟩,⟨(R u113 Z2515 113),Z6704,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3613,(R Z7717 u64 64),(R u84 Z186 84)⟩,⟨(R u88 Z1229 88),Z4863,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1956,Z5809,Z1956,Z1956⟩,⟨Z2705,(R (R Z6862 u64 64) u104 104),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z414 1),Z3799,(R Z7800 u104 104),(R u1 Z414 1)⟩,⟨Z1380,(R (R (R Z5071 u14 14) u78 78) u79 79),Z1380,Z1380⟩,⟨Z2217,Z6170,Z2217,Z2217⟩,⟨(R (R Z2866 u24 24) u64 64),Z7086,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z585,(R (R Z4138 u14 14) u78 78),Z585,Z585⟩,⟨(R u93 Z1530 93),(R (R (R Z5172 u14 14) u78 78) u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2317 109),Z6550,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3067 60),Z7313,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3376,Z7547,(R u65 Z62 65)⟩,⟨(R u84 Z1031 84),(R (R Z4755 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1833,(R Z5567 u106 106),Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z6763 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z257,Z3647,Z7739,Z257⟩,⟨(R u88 (R u84 Z1246 84) 88),(R (R Z4909 u14 14) u78 78),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨(R u103 Z2022 103),Z5980,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2762,Z6911,Z2762,Z2762⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z3859,Z7820,(R (R Z507 u78 78) u106 106)⟩,⟨(R u60 Z1417 60),(R (R Z5104 u14 14) u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2237,Z6286,Z2237,Z2237⟩,⟨(R u113 Z2928 113),(R Z7166 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4166 u14 14) u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5213 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2335 45),Z6596,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,Z7357,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3488,Z7590,(R u1 Z100 1)⟩,⟨Z1112,(R Z4775 u79 79),Z1112,Z1112⟩,⟨Z1859,Z5648,Z1859,Z1859⟩,⟨(R u49 Z2587 49),(R Z6817 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z3691,Z7756,Z300⟩,⟨Z1311,(R Z4959 u106 106),Z1311,Z1311⟩,⟨Z2050,Z6016,Z2050,Z2050⟩,⟨Z2784,Z6982,Z2784,Z2784⟩⟩,⟨⟨Z541,Z3881,Z7844,Z541⟩,⟨(R u84 Z1456 84),(R (R Z5123 u14 14) u78 78),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u60 Z2256 60),Z6394,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z2994 u124 124),Z7213,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4198 u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5263 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2420 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3233 u64 64),(R Z7387 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3536,(R Z7696 u64 64),Z141⟩,⟨Z1161,Z4826,Z1161,Z1161⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5732 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2628,Z6845,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z355 16),Z3739,Z7776,(R u16 Z355 16)⟩,⟨Z1351,Z5019,Z1351,Z1351⟩,⟨Z2151,Z6080,Z2151,Z2151⟩,⟨Z2822,(R (R Z7015 u64 64) u104 104),Z2822,Z2822⟩⟩,⟨⟨Z568,Z4067,Z568,Z568⟩,⟨(R u93 Z1493 93),(R (R Z5144 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z6508,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3043,(R Z7265 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R Z906 u20 20),Z4567,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1761,Z5420,Z1761,Z1761⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6670 u64 64),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3298,(R Z7500 u64 64),Z3298,Z3298⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3306,Z7516,(R u1 Z12 1)⟩,⟨(R u84 Z924 84),Z4587,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1786 u39 39),Z5439,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2497 49),Z6680,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3572,(R Z7704 u64 64),(R Z165 u20 20)⟩,⟨(R Z1170 u24 24),Z4838,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1928,Z5742,Z1928,Z1928⟩,⟨(R u60 Z2645 60),Z6850,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u16 Z364 16),Z3761,Z7782,(R u16 Z364 16)⟩,⟨Z1356,(R (R (R Z5058 u14 14) u78 78) u79 79),Z1356,Z1356⟩,⟨Z2161,Z6096,Z2161,Z2161⟩,⟨(R u103 Z2832 103),Z7029,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z573,(R Z4095 u106 106),Z573,Z573⟩,⟨(R u93 Z1498 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2303 45),Z6522,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3048 u124 124),Z7275,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3335,Z7536,Z35⟩,⟨(R u84 Z1019 84),(R Z4734 u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1822,Z5516,Z1822,Z1822⟩,⟨(R u113 Z2521 113),(R Z6723 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3618,Z7725,(R u1 Z206 1)⟩,⟨(R u88 Z1235 88),(R Z4884 u106 106),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1969,Z5859,Z1969,Z1969⟩,⟨(R u113 Z2720 113),Z6871,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R Z7805 u104 104),(R u65 Z446 65)⟩,⟨Z1401,(R (R Z5091 u14 14) u78 78),Z1401,Z1401⟩,⟨Z2222,Z6212,Z2222,Z2222⟩,⟨(R u88 Z2875 88),(R Z7120 u104 104),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z600,(R (R Z4146 u14 14) u78 78),Z600,Z600⟩,⟨(R u29 Z1554 29),(R (R Z5178 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2322 109),(R Z6567 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7319 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3405,Z7552,(R u65 Z67 65)⟩,⟨(R u84 Z1039 84),(R (R (R Z4761 u14 14) u78 78) u106 106),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1838,(R Z5601 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2553 113),(R Z6771 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3654,(R Z7744 u104 104),(R Z273 u14 14)⟩,⟨(R u29 Z1267 29),(R (R Z4915 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5994,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2772,Z6946,Z2772,Z2772⟩⟩,⟨⟨Z512,Z3864,Z7830,Z512⟩,⟨(R u60 Z1432 60),(R (R Z5110 u14 14) u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2242,Z6360,Z2242,Z2242⟩,⟨(R u60 Z2949 60),Z7182,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4172 u14 14) u78 78),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1604 u79 79),(R Z5224 u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2382,(R Z6603 u104 104),Z2382,Z2382⟩,⟨Z3183,Z7368,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3496,(R Z7609 u104 104),(R u65 Z115 65)⟩,⟨(R u88 Z1124 88),(R Z4783 u79 79),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1867 u104 104),Z5666,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2602 113),Z6833,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3710,(R Z7762 u64 64),(R Z322 u39 39)⟩,⟨Z1321,Z4974,Z1321,Z1321⟩,⟨(R Z2055 u39 39),(R Z6026 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2794,Z6994,Z2794,Z2794⟩⟩,⟨⟨Z554,Z3886,(R Z7851 u64 64),Z554⟩,⟨(R u29 Z1477 29),(R (R Z5129 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2262 60),Z6416,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3000 60),Z7245,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4239 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1712,(R Z5272 u79 79),Z1712,Z1712⟩,⟨(R u16 Z2448 16),Z6644,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3245,Z7395,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3315 u124 124),Z7520,(R u65 Z19 65)⟩,⟨(R Z957 u20 20),Z4619,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1791 u39 39),(R Z5457 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2508 113),Z6684,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3579,(R Z7709 u104 104),(R u84 Z177 84)⟩,⟨(R u88 Z1180 88),Z4847,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1938,Z5757,Z1938,Z1938⟩,⟨(R u84 Z2667 84),(R Z6855 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z380,Z3765,Z7789,Z380⟩,⟨Z1360,(R (R (R Z5062 u14 14) u78 78) u79 79),Z1360,Z1360⟩,⟨Z2199,Z6146,Z2199,Z2199⟩,⟨Z2841,Z7054,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4122 u14 14) u78 78) u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1502 29),(R (R Z5156 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2307 45),Z6534,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u60 Z3054 60),Z7285,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,(R Z7540 u104 104),(R u1 Z39 1)⟩,⟨(R u84 Z1023 84),Z4741,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1826,Z5533,Z1826,Z1826⟩,⟨(R u49 Z2525 49),(R Z6730 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3633,(R Z7731 u64 64),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1239 84) 88),Z4894,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨(R Z1974 u104 104),Z5935,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2738,Z6876,Z2738,Z2738⟩⟩,⟨⟨Z459,Z3828,(R Z7810 u104 104),Z459⟩,⟨Z1408,(R (R Z5096 u14 14) u78 78),Z1408,Z1408⟩,⟨Z2229,Z6252,Z2229,Z2229⟩,⟨(R u88 Z2884 88),(R Z7145 u104 104),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z607,(R (R Z4151 u14 14) u78 78),Z607,Z607⟩,⟨(R u29 Z1564 29),(R (R Z5183 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2326 109),Z6576,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7345 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3427,(R Z7556 u64 64),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),(R (R Z4766 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1846,Z5607,Z1846,Z1846⟩,⟨(R u113 Z2557 113),Z6775,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z3672,Z7748,Z292⟩,⟨(R u93 Z1287 93),(R (R Z4920 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2043,Z6002,Z2043,Z2043⟩,⟨Z2777,(R Z6951 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z524,Z3874,Z7835,Z524⟩,⟨Z1442,(R (R Z5115 u14 14) u78 78),Z1442,Z1442⟩,⟨Z2246,(R Z6370 u104 104),Z2246,Z2246⟩,⟨(R u60 Z2959 60),Z7202,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4176 u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u88 Z1641 88),(R (R Z5240 u79 79) u106 106),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u45 Z2394 45),(R Z6610 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3205,(R Z7372 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3503,Z7624,(R u65 Z125 65)⟩,⟨(R u88 Z1135 88),Z4809,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨(R u113 Z2612 113),(R Z6838 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3718,(R Z7769 u104 104),(R u103 Z333 103)⟩,⟨Z1327,Z4991,Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z6046,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2812 u39 39),Z7003,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z3980 u14 14) u78 78),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1486 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2286,Z6440,Z2286,Z2286⟩,⟨(R u60 Z3006 60),(R Z7249 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4314,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1735,(R Z5283 u79 79),Z1735,Z1735⟩,⟨Z2467,Z6654,Z2467,Z2467⟩,⟨Z3259,Z7492,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,Z7524,(R u65 Z24 65)⟩,⟨(R u84 Z967 84),(R Z4671 u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1808 103),Z5480,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2512 113),Z6692,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3593,Z7713,(R u84 Z183 84)⟩,⟨(R u88 Z1184 88),Z4855,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1947,(R Z5798 u106 106),Z1947,Z1947⟩,⟨Z2681,(R Z6859 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3793,(R Z7797 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1370,(R (R (R Z5067 u14 14) u78 78) u79 79),Z1370,Z1370⟩,⟨Z2212,Z6156,Z2212,Z2212⟩,⟨(R (R Z2862 u24 24) u64 64),Z7082,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4131 u14 14) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1509 29),(R (R Z5161 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2314 109),Z6544,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3061 60),Z7310,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,(R Z7544 u104 104),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R (R Z4751 u14 14) u78 78) u79 79),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1830,Z5538,Z1830,Z1830⟩,⟨(R u49 Z2529 49),Z6753,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z3642,Z7735,Z244⟩,⟨(R u88 Z1243 88),(R (R Z4906 u14 14) u78 78),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u103 Z2019 103),Z5966,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2750,(R Z6883 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R Z485 u14 14),Z3840,(R (R Z7816 u64 64) u104 104),(R Z485 u14 14)⟩,⟨Z1412,(R (R Z5101 u14 14) u78 78),Z1412,Z1412⟩,⟨Z2233,Z6272,Z2233,Z2233⟩,⟨Z2916,(R Z7150 u104 104),Z2916,Z2916⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z4162 u14 14) u78 78) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5189 u14 14) u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2331 45),Z6584,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7354 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R Z7580 u104 104),(R u1 Z91 1)⟩,⟨Z1091,(R Z4772 u79 79),Z1091,Z1091⟩,⟨Z1853,(R Z5636 u106 106),Z1853,Z1853⟩,⟨(R u49 Z2578 49),(R Z6805 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3679,Z7752,(R Z297 u78 78)⟩,⟨Z1307,(R Z4927 u79 79),Z1307,Z1307⟩,⟨Z2047,Z6010,Z2047,Z2047⟩,⟨Z2781,Z6957,Z2781,Z2781⟩⟩,⟨⟨Z533,Z3878,Z7840,Z533⟩,⟨(R u84 Z1450 84),(R (R (R Z5120 u14 14) u78 78) u106 106),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u60 Z2252 60),Z6380,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z2979,(R Z7207 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4186 u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5249 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6620 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3209,Z7381,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3528,Z7690,(R u65 Z129 65)⟩,⟨Z1146,Z4817,Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R Z5718 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),Z6842,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3735,(R Z7773 u104 104),(R Z347 u79 79)⟩,⟨Z1347,Z5006,Z1347,Z1347⟩,⟨Z2138,Z6068,Z2138,Z2138⟩,⟨Z2818,(R Z7011 u104 104),Z2818,Z2818⟩⟩,⟨⟨Z565,(R (R Z4051 u14 14) u78 78),Z565,Z565⟩,⟨(R u93 Z1490 93),(R (R (R Z5141 u14 14) u78 78) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6500,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3037,(R Z7257 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z901,Z4531,Z901,Z901⟩,⟨Z1751,(R Z5302 u79 79),Z1751,Z1751⟩,⟨(R Z2484 u80 80),Z6664,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3292,Z7497,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3323,Z7532,(R u65 Z28 65)⟩,⟨(R u84 Z972 84),Z4715,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1818,Z5501,Z1818,Z1818⟩,⟨(R u113 Z2516 113),(R Z6708 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3614,Z7720,(R u84 Z187 84)⟩,⟨(R u88 Z1230 88),Z4864,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1957,Z5813,Z1957,Z1957⟩,⟨(R u113 Z2708 113),Z6863,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z429,Z3800,(R Z7801 u104 104),Z429⟩,⟨Z1383,(R (R (R Z5072 u14 14) u78 78) u79 79),Z1383,Z1383⟩,⟨Z2218,Z6178,Z2218,Z2218⟩,⟨Z2867,(R Z7087 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z593,(R (R Z4139 u14 14) u78 78),Z593,Z593⟩,⟨(R u93 Z1531 93),(R (R (R Z5173 u14 14) u78 78) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2318 109),Z6552,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3068 60),Z7314,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,Z7548,(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4756 u14 14) u78 78),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1834,Z5579,Z1834,Z1834⟩,⟨(R u113 Z2549 113),Z6766,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z263,Z3649,(R Z7740 u64 64),Z263⟩,⟨(R u88 Z1247 88),(R (R Z4910 u14 14) u78 78),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u103 Z2023 103),Z5986,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2763,Z6918,Z2763,Z2763⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z3860,Z7821,(R (R Z508 u78 78) u106 106)⟩,⟨(R u60 Z1420 60),(R (R Z5105 u14 14) u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2238,Z6288,Z2238,Z2238⟩,⟨(R u113 Z2933 113),(R Z7169 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z618,(R (R Z4167 u14 14) u78 78),Z618,Z618⟩,⟨(R u93 Z1583 93),(R (R Z5215 u79 79) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2337 45),(R Z6598 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),Z7360,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3489,(R Z7597 u104 104),(R u1 Z101 1)⟩,⟨Z1114,(R (R Z4777 u79 79) u106 106),Z1114,Z1114⟩,⟨Z1860,Z5657,Z1860,Z1860⟩,⟨(R u49 Z2588 49),Z6829,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z305,Z3694,Z7757,Z305⟩,⟨Z1315,Z4961,Z1315,Z1315⟩,⟨(R Z2051 u39 39),Z6018,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2785,(R Z6984 u104 104),Z2785,Z2785⟩⟩,⟨⟨Z542,Z3882,(R Z7845 u64 64),Z542⟩,⟨(R Z1462 u124 124),(R (R Z5125 u14 14) u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2257,Z6396,Z2257,Z2257⟩,⟨(R (R Z2995 u106 106) u124 124),Z7221,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z797 16),(R Z4213 u79 79),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5264 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6628 u64 64) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3234 u64 64),Z7390,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z3538,(R Z7697 u104 104),Z159⟩,⟨Z1165,Z4827,Z1165,Z1165⟩,⟨(R u109 Z1917 109),(R Z5734 u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u60 Z2633 60),Z6846,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z357,Z3756,Z7777,Z357⟩,⟨Z1352,Z5024,Z1352,Z1352⟩,⟨Z2156,Z6082,Z2156,Z2156⟩,⟨(R u103 Z2823 103),Z7016,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z569,Z4071,Z569,Z569⟩,⟨(R u93 Z1494 93),(R (R Z5146 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),Z6512,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3044,(R Z7266 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R Z907 u20 20),Z4570,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1762 u106 106),Z5426,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2490 49),(R Z6671 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3299,Z7512,Z3299,Z3299⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37416 ok37416)
