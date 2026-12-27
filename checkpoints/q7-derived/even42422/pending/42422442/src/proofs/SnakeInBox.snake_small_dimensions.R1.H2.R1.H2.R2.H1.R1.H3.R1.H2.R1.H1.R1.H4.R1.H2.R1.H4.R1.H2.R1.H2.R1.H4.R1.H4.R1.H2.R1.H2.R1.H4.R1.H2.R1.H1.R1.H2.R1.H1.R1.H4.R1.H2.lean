import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s33576 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178869) (lf 1098986069003272260) (lf 57349)) (node (lf 131403519221927) (lf 963869282075574288) (lf 131403519221927) (lf 131403519221927)) (node (lf 64327135158341) (lf 9371909869724328706120) (lf 64327135158341) (lf 64327135158341)) (node (lf 64328208916533) (lf 96766552866830) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 40133315338245) (lf 954870334929666092) (lf 40133315338245) (lf 40133315338245)) (node (lf 135802102669479) (lf 7896017206044386557996) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 1130531059214909452) (lf 843877) (lf 843877)) (node (lf 136905641238713) (lf 936839987327189012) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642887) (lf 1135007172595253302) (lf 14429642887) (lf 14429642887)) (node (lf 4228309039) (lf 963865983540789294) (lf 4228309039) (lf 4228309039)) (node (lf 16577781959) (lf 16845766744) (lf 16577781959) (lf 16577781959)) (node (lf 3514795) (lf 1062946280089419812) (lf 3514795) (lf 3514795))) (node (node (lf 12416589989) (lf 117658683703382) (lf 12416589989) (lf 12416589989)) (node (lf 48933703852101) (lf 100062001102902) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503521126143666995246) (lf 639585919782993928) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3473729) (lf 140749837828152) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597575) (lf 3506557) (lf 9076843028238220197958) (lf 1597575)) (node (lf 16174686383) (lf 6442975248) (lf 16174686383) (lf 16174686383)) (node (lf 65426915254343) (lf 136353669709908) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641205941) (lf 792724803412082702) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11476770955) (lf 95668450885678) (lf 11476770955) (lf 11476770955)) (node (lf 171528109367350) (lf 963864884029161516) (lf 171528109367350) (lf 171528109367350)) (node (lf 1892515) (lf 16845045780) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675347516) (lf 1098987168514752532) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1335331) (lf 6442999872) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 9298113871936450363438) (lf 1597507) (lf 1597507)) (node (lf 15638257865) (lf 140749837393976) (lf 15638257865) (lf 15638257865)) (node (lf 3178773) (lf 8707800041680603316260) (lf 3178773) (lf 3178773))) (node (node (lf 1400875) (lf 131948912312387) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 963870382258569270) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911023) (lf 1044931879700856840) (lf 16040911023) (lf 16040911023)) (node (lf 3342667) (lf 1107999869354557520) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630814725) (lf 10939269136) (lf 1071984262045827160) (lf 4630814725)) (node (lf 29140480991253) (lf 1135023662652096528) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917328870719638) (lf 1144050659156279382) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975031351) (lf 1044931880103510030) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1140973575) (lf 1144009973803499566) (lf 1140973575) (lf 1140973575)) (node (lf 516147) (lf 8855401020266358947884) (lf 516147) (lf 516147)) (node (lf 7852564517) (lf 1130537656955863062) (lf 7852564517) (lf 7852564517)) (node (lf 141304358887615) (lf 7305658333195195957270) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10773348927598900822020) (lf 139651063988288) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14295834821) (lf 9372080992216517935150) (lf 14295834821) (lf 14295834821)) (node (lf 16040943787) (lf 1130534361642156102) (lf 16040943787) (lf 16040943787)) (node (lf 3260709) (lf 7674674288259443916838) (lf 3260709) (lf 3260709))) (node (node (lf 11068532857727317475340) (lf 138555109433468) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040730823) (lf 1080973869248479296) (lf 16040730823) (lf 16040730823)) (node (lf 141303419363505) (lf 891787498916200456) (lf 141303419363505) (lf 141303419363505)) (node (lf 3539291) (lf 891813887195267128) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4764852231) (lf 16643285008) (lf 4764852231) (lf 4764852231)) (node (lf 1098979476296319140) (lf 1144052852273938448) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827027) (lf 1130494775062216712) (lf 1827027) (lf 1827027)) (node (lf 140204310323383) (lf 8707754993589701623822) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12013723795) (lf 100066497396790) (lf 12013723795) (lf 12013723795)) (node (lf 4362575917) (lf 7822230230848925761582) (lf 4362575917) (lf 4362575917)) (node (lf 7986815079) (lf 138000521805862) (lf 7986815079) (lf 7986815079)) (node (lf 141304291852528) (lf 8707754997987748134934) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 12282290311) (lf 1144024264971190339) (lf 12282290311) (lf 12282290311)) (node (lf 127008023060679) (lf 8855337974269622157364) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091621) (lf 1130534363923857512) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506479) (lf 8560226090190170095654) (lf 3506479) (lf 3506479))) (node (node (lf 8707655931444491223180) (lf 1080958476085461008) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750363153) (lf 16643784768) (lf 53331750363153) (lf 53331750363153)) (node (lf 1990771) (lf 1153051256106614792) (lf 1990771) (lf 1990771)) (node (lf 3178857) (lf 1153049060304551992) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 286727) (lf 3342709) (lf 1153055658179723332) (lf 286727)) (node (lf 96218744414351) (lf 1135006070465789968) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 1117024662405906504) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724904574675183108148) (lf 6051207674188580175886) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1188989884648439812) (lf 107213927219244) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 105015642742935) (lf 9297969755648862617644) (lf 105015642742935) (lf 105015642742935)) (node (lf 942183) (lf 138000521609230) (lf 942183) (lf 942183)) (node (lf 1121531563521933496) (lf 11811880980) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1237129) (lf 1144021519950659638) (lf 1237129) (lf 1237129)) (node (lf 8523341871) (lf 1135002771931004974) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 138005085290612) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 7305793448880598712356) (lf 3211529) (lf 3211529))) (node (node (lf 15637880997) (lf 1080981569252753494) (lf 15637880997) (lf 15637880997)) (node (lf 48933166948361) (lf 1144014369366474806) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507192090799) (lf 7305586267904576503816) (lf 132507192090799) (lf 132507192090799)) (node (lf 3195205) (lf 1044942877501489220) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3408255) (lf 1153055658313941062) (lf 1335443)) (node (lf 3691421747) (lf 139646432968720) (lf 3691421747) (lf 3691421747)) (node (lf 65426781003799) (lf 9372026969911710318676) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664330421) (lf 7674593210272011567118) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 24740152582155) (lf 900827139535339566) (lf 24740152582155) (lf 24740152582155)) (node (lf 136901614297269) (lf 1135001672419377196) (lf 136901614297269) (lf 136901614297269)) (node (lf 1990851) (lf 138005084798996) (lf 1990851) (lf 1990851)) (node (lf 139104664527037) (lf 1062963868517138452) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 417827) (lf 131948912074816) (lf 417827) (lf 417827)) (node (lf 680003) (lf 1117010367009701934) (lf 680003) (lf 680003)) (node (lf 15638241481) (lf 1130517868833275972) (lf 15638241481) (lf 15638241481)) (node (lf 3162391) (lf 1153035864822644772) (lf 3162391) (lf 3162391))) (node (node (lf 11745468587) (lf 16643784771) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747592) (lf 1080963973644025910) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129856946281) (lf 7305739390291907379208) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359063) (lf 134152230699096) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 109955995164688) (lf 1108015258624950360) (lf 13221568645)) (node (lf 64325255864341) (lf 136353803845648) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 1144046255204073568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204444672243) (lf 7231952417295469838350) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11745222795) (lf 900818892459933748) (lf 11745222795) (lf 11745222795)) (node (lf 1564861) (lf 1080958476085887020) (lf 1564861) (lf 1564861)) (node (lf 16443580645) (lf 138000521789476) (lf 16443580645) (lf 16443580645)) (node (lf 9445881521099734106302) (lf 936845489583292438) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15369412773) (lf 963880284506996808) (lf 15369412773) (lf 15369412773)) (node (lf 14295801989) (lf 819754094670823476) (lf 14295801989) (lf 14295801989)) (node (lf 68727060930661) (lf 138002668650576) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211559) (lf 7674728331454972461094) (lf 3211559) (lf 3211559))) (node (node (lf 130304007577771) (lf 139654621323390) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040730767) (lf 963886874261880896) (lf 16040730767) (lf 16040730767)) (node (lf 141303419347153) (lf 1153030365385375752) (lf 141303419347153) (lf 141303419347153)) (node (lf 3440993) (lf 1153030368606601272) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9597689991) (lf 138546787147792) (lf 9597689991) (lf 9597689991)) (node (lf 31339772796967) (lf 7379481350381815316524) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321749) (lf 1130512367248523272) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957968232630) (lf 936826793724870670) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1243022085866012676) (lf 954870335600754742) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8389107757) (lf 1116991675311751214) (lf 8389107757) (lf 8389107757)) (node (lf 7449927751) (lf 1130517866820010022) (lf 7449927751) (lf 7449927751)) (node (lf 3195139) (lf 8781587010278994346006) (lf 3195139) (lf 3195139))) (node (node (lf 127005875364007) (lf 116559172075604) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 954862083492184116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091565) (lf 1130534364192292972) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178809) (lf 1044926379995103270) (lf 3178809) (lf 3178809))) (node (node (lf 1433647) (lf 810743593928343568) (lf 1433647) (lf 1433647)) (node (lf 1974481) (lf 1135039055815114816) (lf 1974481) (lf 1974481)) (node (lf 16577896691) (lf 1153011673955860492) (lf 16577896691) (lf 16577896691)) (node (lf 3342697) (lf 1153055657374416952) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 548883) (lf 3342711) (lf 9076734941847163109446) (lf 548883)) (node (lf 7010555477762724118670) (lf 963870381587218448) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762089264516544363790356) (lf 1144050658216755272) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641320629) (lf 7305586271203111387150) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13490004103) (lf 136350985117740) (lf 13490004103) (lf 13490004103)) (node (lf 9076653869361651925158) (lf 7896026213243641315372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 140754333843470) (lf 1892581) (lf 1892581)) (node (lf 1024123) (lf 140749836845076) (lf 1024123) (lf 1024123))) (node (node (lf 12349259912) (lf 116559171977280) (lf 12349259912) (lf 12349259912)) (node (lf 17114325167) (lf 8855337970971087274030) (lf 17114325167) (lf 17114325167)) (node (lf 1621353597059760200) (lf 1130512370469748792) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3195149) (lf 7674737337554715590692) (lf 3195149) (lf 3195149))) (node (node (lf 15637815433) (lf 136353803845699) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874249) (lf 1117002670965063734) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114734831) (lf 7674584199774221926408) (lf 17114734831) (lf 17114734831)) (node (lf 3162439) (lf 1044943977013116998) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 116561319460899) (lf 140751447720016) (lf 872488965)) (node (lf 12282388627) (lf 1080973869248479248) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419557713788950) (lf 1080981565830070358) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9150688575524852891828) (lf 8781397854696597929998) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1206988890263601156) (lf 95663954444323) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1515701) (lf 9298059827641410191404) (lf 1515701) (lf 1515701)) (node (lf 7315726437) (lf 1130494776001740822) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703804) (lf 129749620555796) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1466531) (lf 16643547200) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 136351119573038) (lf 1613893) (lf 1613893)) (node (lf 16712016073) (lf 1130534361507938372) (lf 16712016073) (lf 16712016073)) (node (lf 3408159) (lf 1153055656032239652) (lf 3408159) (lf 3408159))) (node (node (lf 15772016811) (lf 138551552344160) (lf 15772016811) (lf 15772016811)) (node (lf 14027366541) (lf 1117024661197946934) (lf 14027366541) (lf 14027366541)) (node (lf 13577312605488510992464) (lf 7305793433487435923464) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3211609) (lf 1108015262517346412) (lf 3211609) (lf 3211609)))) (node (node (node (lf 882795696314450053) (lf 116561319460880) (lf 9076870070726705397868) (lf 882795696314450053)) (node (lf 93091568025198314593337364) (lf 16643784720) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332425) (lf 1135043461646352496) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204444672215) (lf 1153022669206519822) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 44531361898505) (lf 98962489499700) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564851) (lf 1117024660526858284) (lf 1564851) (lf 1564851)) (node (lf 15906676933) (lf 1130517866685792292) (lf 15906676933) (lf 15906676933)) (node (lf 141304359002361) (lf 7674674279463350894614) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1368103) (lf 1080973872671359048) (lf 1368103) (lf 1368103)) (node (lf 47833655336967) (lf 98962489475124) (lf 47833655336967) (lf 47833655336967)) (node (lf 13429788193594314408036) (lf 140754334384208) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326247) (lf 891803991590617126) (lf 3326247) (lf 3326247))) (node (node (lf 130304007577765) (lf 783720896249823248) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845455) (lf 1135023662652096576) (lf 16040845455) (lf 16040845455)) (node (lf 141303419314353) (lf 1153035862943596552) (lf 141303419314353) (lf 141303419314353)) (node (lf 3539297) (lf 8781587028970692018232) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10134610055) (lf 783720904101576748) (lf 10134610055) (lf 10134610055)) (node (lf 65424767508503) (lf 8855220876281263800364) (lf 65424767508503) (lf 65424767508503)) (node (lf 17114587351) (lf 1130531058946473992) (lf 17114587351) (lf 17114587351)) (node (lf 141303956300021) (lf 1044913185855569934) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 3691175955) (lf 100066497658934) (lf 3691175955) (lf 3691175955)) (node (lf 1548461) (lf 7822239238048180518958) (lf 1548461) (lf 1548461)) (node (lf 6912794663) (lf 1130534359494672422) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 9076861016248450646038) (lf 3285391) (lf 3285391))) (node (node (lf 11208532105) (lf 1080980471888609364) (lf 11208532105) (lf 11208532105)) (node (lf 57729259987013) (lf 9371909858729212428340) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484269) (lf 1130537662861443182) (lf 16980484269) (lf 16980484269)) (node (lf 3359035) (lf 882806693846089784) (lf 3359035) (lf 3359035))) (node (node (lf 11142112669538808283150) (lf 954858784151683088) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5839167571) (lf 1144052852273938496) (lf 5839167571) (lf 5839167571)) (node (lf 16577880243) (lf 1153022669072302092) (lf 16577880243) (lf 16577880243)) (node (lf 3211631) (lf 8781541999571487998020) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1098987168514900038) (lf 1204357)) (node (lf 8781505959783715618958) (lf 1135007169977434128) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295908548) (lf 1117010369559838804) (lf 14295908548) (lf 14295908548)) (node (lf 139104933028069) (lf 792723703900438542) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1138699) (lf 1144021519279570988) (lf 1138699) (lf 1138699)) (node (lf 9076653868811560468630) (lf 9297978762848117375020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876131) (lf 138001057775636) (lf 1876131) (lf 1876131)) (node (lf 2056435) (lf 936857579513495572) (lf 2056435) (lf 2056435))) (node (node (lf 19193315342) (lf 117658683621440) (lf 19193315342) (lf 19193315342)) (node (lf 1441187619047702584) (lf 7896161322331974303790) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 132506789404873) (lf 1130533261190987832) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375377) (lf 9076689887159191650340) (lf 3375377) (lf 3375377))) (node (node (lf 1044931881714614408) (lf 1135024762163740739) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 110514274869385) (lf 8855392018564662329398) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203773485231) (lf 7305658325498614562824) (lf 140203773485231) (lf 140203773485231)) (node (lf 3342663) (lf 114361021169744) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 94562496643088) (lf 9076861048134287851600) (lf 2483134469)) (node (lf 1482805) (lf 963886874261880848) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 1117024663345430614) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260759) (lf 882802293517877262) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1155205) (lf 136351120121902) (lf 1155205) (lf 1155205)) (node (lf 516157) (lf 1117009267363840044) (lf 516157) (lf 516157)) (node (lf 7852630117) (lf 1130512368188047382) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544902529086) (lf 792723704437309462) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528357404677) (lf 138546787147840) (lf 55528357404677) (lf 55528357404677)) (node (lf 11953868501719538221060) (lf 9298239972726016966702) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315742795) (lf 1130517868967493702) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 96768164036646) (lf 3522847) (lf 3522847))) (node (node (lf 59926403964965) (lf 136355548889155) (lf 59926403964965) (lf 59926403964965)) (node (lf 13960249484) (lf 9372080996614564446262) (lf 13960249484) (lf 13960249484)) (node (lf 141303419363565) (lf 9002893888271801679880) (lf 141303419363565) (lf 141303419363565)) (node (lf 3359067) (lf 7305793459875714990136) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617319431) (lf 117660831105040) (lf 2617319431) (lf 2617319431)) (node (lf 134702859460773) (lf 1135039055815114768) (lf 134702859460773) (lf 134702859460773)) (node (lf 1549291054346977352) (lf 1130480481410842632) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 136905775308983) (lf 8781532962685419290638) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1225023080250851336) (lf 136351521988660) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 2056371) (lf 1144050656337707052) (lf 2056371) (lf 2056371)) (node (lf 15369543845) (lf 1130534359360454692) (lf 15369543845) (lf 15369543845)) (node (lf 1157564759124410608) (lf 1153029266813255702) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 10847144912192639614982) (lf 136352865214536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736550504384708614) (lf 1144013269854847028) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132507057873069) (lf 138005084799064) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506477) (lf 9002902911963730853926) (lf 3506477) (lf 3506477))) (node (node (lf 130304812884133) (lf 900814488306286608) (lf 130304812884133) (lf 130304812884133)) (node (lf 130856783577230) (lf 136353803845696) (lf 130856783577230) (lf 130856783577230)) (node (lf 9445818464107210014896) (lf 1107960283043397640) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 3260771) (lf 1098979471933505592) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13355901063) (lf 94568939257900) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407855638) (lf 6715425585324827770924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585320401323098192) (lf 1130538755527983112) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956299961) (lf 936831191234035732) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10256777044238822162438) (lf 1080963973643788342) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592311) (lf 9297978763947629002798) (lf 4362592311) (lf 4362592311)) (node (lf 15638257831) (lf 138001058758712) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 1153012775078117412) (lf 3350935) (lf 3350935))) (node (node (lf 15637815463) (lf 1135023662652096579) (lf 15637815463) (lf 15637815463)) (node (lf 44535120453641) (lf 1144013269855109172) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574823) (lf 140754334679156) (lf 69826572574823) (lf 69826572574823)) (node (lf 3350935) (lf 1044936280431722552) (lf 3350935) (lf 3350935))) (node (node (lf 97318524510375) (lf 1135002771930857488) (lf 97318524510375) (lf 97318524510375)) (node (lf 16309215443) (lf 1117009269242888264) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415253) (lf 9076861010750892507148) (lf 68727329415253) (lf 68727329415253)) (node (lf 3342703) (lf 1153035866970128452) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 155653) (lf 3195253) (lf 1107993268392230980) (lf 155653)) (node (lf 105015240155279) (lf 98962489376784) (lf 105015240155279) (lf 105015240155279)) (node (lf 64327672078421) (lf 136352864403528) (lf 64327672078421) (lf 64327672078421)) (node (lf 13724936101522781798484) (lf 882783596853755918) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1188959098322862084) (lf 963864884029186092) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 135802102669463) (lf 810742497369554988) (lf 135802102669463) (lf 135802102669463)) (node (lf 942181) (lf 1130533258238197772) (lf 942181) (lf 942181)) (node (lf 141303956185273) (lf 101166881374228) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429905047) (lf 1135007169977540662) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 95663954591790) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 138004279984232) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 140749300858916) (lf 3547567) (lf 3547567))) (node (node (lf 11879620745) (lf 117654187327555) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874309) (lf 1080963973643763766) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538450182190) (lf 74772696432648) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3506497) (lf 891820490170613828) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1204363) (lf 3539325) (lf 1153049061244076102) (lf 1204363)) (node (lf 16174686381) (lf 131948912050192) (lf 16174686381) (lf 16174686381)) (node (lf 48934106488855) (lf 1144030862041153620) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641074869) (lf 6789149494732342476814) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11476787339) (lf 95662008434734) (lf 11476787339) (lf 11476787339)) (node (lf 171528109367348) (lf 94564442964012) (lf 171528109367348) (lf 171528109367348)) (node (lf 1990891) (lf 138004279394324) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675216444) (lf 1107994367903711252) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 303139) (lf 13087014976) (lf 303139) (lf 303139)) (node (lf 565315) (lf 9371900848231422787630) (lf 565315) (lf 565315)) (node (lf 16175145189) (lf 140754334187576) (lf 16175145189) (lf 16175145189)) (node (lf 3195157) (lf 8781587017975575740452) (lf 3195157) (lf 3195157))) (node (node (lf 3154485291) (lf 131954482479200) (lf 3154485291) (lf 3154485291)) (node (lf 936859236700815496) (lf 8855401025763917086774) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114718383) (lf 1098975075229401096) (lf 17114718383) (lf 17114718383)) (node (lf 3391829) (lf 140751448440912) (lf 3391829) (lf 3391829)))) (node (node (node (lf 78582687194285503361908741) (lf 4496818192) (lf 1099005860212703320) (lf 78582687194285503361908741)) (node (lf 64324987412517) (lf 1144030862041055248) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951382) (lf 9372081014206750490710) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13798732086116386390102) (lf 1071953477867782158) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 3154255887) (lf 1144021519413788718) (lf 3154255887) (lf 3154255887)) (node (lf 516139) (lf 1117010366875484204) (lf 516139) (lf 516139)) (node (lf 6778560549) (lf 1130538756467507222) (lf 6778560549) (lf 6778560549)) (node (lf 140204310388959) (lf 7674593214670058078230) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12148121765) (lf 954873077803057219) (lf 12148121765) (lf 12148121765)) (node (lf 15369576645) (lf 819754092523339828) (lf 15369576645) (lf 15369576645)) (node (lf 1126030764565946538) (lf 1130537660177088582) (lf 1126030764565946538) (lf 1126030764565946538)) (node (lf 3309861) (lf 828753596807315494) (lf 3309861) (lf 3309861))) (node (node (lf 11068532865973856059404) (lf 138555109113923) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027382927) (lf 136352864206912) (lf 14027382927) (lf 14027382927)) (node (lf 132507191877809) (lf 8560181037701221892104) (lf 132507191877809) (lf 132507191877809)) (node (lf 3318163) (lf 8560181064089500958776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 16644333584) (lf 2617434119) (lf 2617434119)) (node (lf 1098981675319574692) (lf 6641611587432091074604) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056415) (lf 138000521560072) (lf 2056415) (lf 2056415)) (node (lf 140204310192311) (lf 8781541969884674048014) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14161207443) (lf 900819991971561526) (lf 14161207443) (lf 14161207443)) (node (lf 8389140541) (lf 7896017207143898185774) (lf 8389140541) (lf 8389140541)) (node (lf 7047274567) (lf 1130504672680280102) (lf 7047274567) (lf 7047274567)) (node (lf 141304157634800) (lf 8781541974282720559126) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 15503646887) (lf 1144024269602144328) (lf 15503646887) (lf 15503646887)) (node (lf 15503909063) (lf 1117002670830846004) (lf 15503909063) (lf 15503909063)) (node (lf 16175177957) (lf 1130537662458789992) (lf 16175177957) (lf 16175177957)) (node (lf 3391797) (lf 8781587019075087368230) (lf 3391797) (lf 3391797))) (node (node (lf 8707709976289488486540) (lf 136350984929296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843385361) (lf 138546787385408) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986913395) (lf 1153055654153191432) (lf 7986913395) (lf 7986913395)) (node (lf 3211625) (lf 9076861034940148318264) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 548871) (lf 3211639) (lf 936857580050448454) (lf 548871)) (node (lf 131403384971407) (lf 1144013269854748688) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610133) (lf 9298239987019668127816) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936101521842143284) (lf 6124994650483552600078) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1188989885118226438) (lf 1080958476085461027) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 135802505322663) (lf 9371756731943835041836) (lf 135802505322663) (lf 135802505322663)) (node (lf 843843) (lf 1130511268139532302) (lf 843843) (lf 843843)) (node (lf 1153058410315186360) (lf 17181310996) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1515671) (lf 109962102112320) (lf 1515671) (lf 1515671)) (node (lf 1040447) (lf 1144009971319963694) (lf 1040447) (lf 1040447)) (node (lf 13282160193960349040712) (lf 138005219508342) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3260681) (lf 7674728330355460833316) (lf 3260681) (lf 3260681))) (node (node (lf 15637717129) (lf 1080981565829988419) (lf 15637717129) (lf 15637717129)) (node (lf 57729259970569) (lf 7896107283534492270646) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203907735783) (lf 1153003977105915912) (lf 140203907735783) (lf 140203907735783)) (node (lf 3260741) (lf 140750643134532) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 3441023) (lf 1044949469739286608) (lf 1597587)) (node (lf 12282405043) (lf 954873077803057168) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 1135043459767304276) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 747675609374965774) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 24740152582149) (lf 954858784151855150) (lf 24740152582149) (lf 24740152582149)) (node (lf 1515703) (lf 1144008871808335916) (lf 1515703) (lf 1515703)) (node (lf 1990819) (lf 138005219033108) (lf 1990819) (lf 1990819)) (node (lf 1153060609606975724) (lf 1071971067906097172) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1351843) (lf 131954482479168) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 9298122879135705120814) (lf 1614019) (lf 1614019)) (node (lf 136905372803273) (lf 138001863344196) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277079) (lf 1044925280483475492) (lf 3277079) (lf 3277079))) (node (node (lf 11611234443) (lf 16644595808) (lf 11611234443) (lf 11611234443)) (node (lf 1044949476249731208) (lf 136351656443958) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129856946257) (lf 828737104132898824) (lf 62129856946257) (lf 62129856946257)) (node (lf 3408215) (lf 135251742343256) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074117765) (lf 109964249595920) (lf 140753863868504) (lf 11074117765)) (node (lf 64324987297813) (lf 1135024762163740688) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348821) (lf 138555109113952) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775538391) (lf 7305739393590442262542) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11745222791) (lf 900827139937992756) (lf 11745222791) (lf 11745222791)) (node (lf 1548467) (lf 136350985355308) (lf 1548467) (lf 1548467)) (node (lf 15638241477) (lf 1130504672546062372) (lf 15638241477) (lf 15638241477)) (node (lf 9445881521099733975230) (lf 96767090294806) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413499013) (lf 109962102308936) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 1116992775226048564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129722662957) (lf 1130531063778312272) (lf 62129722662957) (lf 62129722662957)) (node (lf 3227943) (lf 882796792335859750) (lf 3227943) (lf 3227943))) (node (node (lf 95119232770189) (lf 1144052854756982908) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845511) (lf 116554675683392) (lf 16040845511) (lf 16040845511)) (node (lf 141303419347121) (lf 936823495189987336) (lf 141303419347121) (lf 141303419347121)) (node (lf 3473761) (lf 936849883469054008) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10134560903) (lf 139648916504592) (lf 10134560903) (lf 10134560903)) (node (lf 31339772796951) (lf 7822203208151649861676) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389402717) (lf 1130517864806744072) (lf 8389402717) (lf 8389402717)) (node (lf 9150697582724241866934) (lf 8560226076996030562318) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1243039678052057092) (lf 963870381587218467) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12685058221) (lf 9297969756748374245422) (lf 12685058221) (lf 12685058221)) (node (lf 7449927719) (lf 137999850078246) (lf 7449927719) (lf 7449927719)) (node (lf 3219847) (lf 1153035863883120662) (lf 3219847) (lf 3219847))) (node (node (lf 127005338427527) (lf 116554675683395) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646665) (lf 9298113875234985246772) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 1130537662727225452) (lf 16175177901) (lf 16175177901)) (node (lf 3211577) (lf 140748629147686) (lf 3211577) (lf 3211577))) (node (node (lf 25841409253391) (lf 819750793317302288) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948553) (lf 1144046255204073536) (lf 16174948553) (lf 16174948553)) (node (lf 16443662547) (lf 1153012773467504652) (lf 16443662547) (lf 16443662547)) (node (lf 3195245) (lf 7674737355146901635140) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 1153035867104346182) (lf 77978150488493595035746308)) (node (lf 8781505959783715651750) (lf 100062001020944) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632852) (lf 9372081006510169096264) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576213) (lf 7674521152677973508110) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1122437) (lf 1135001675037114412) (lf 1122437) (lf 1122437)) (node (lf 9076653869361651925142) (lf 819749696624312364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 137999715434516) (lf 1925349) (lf 1925349)) (node (lf 1040507) (lf 891820483057057812) (lf 1040507) (lf 1040507))) (node (node (lf 1548429) (lf 116553870237760) (lf 1548429) (lf 1548429)) (node (lf 139650796011694) (lf 1117002670428192814) (lf 139650796011694) (lf 139650796011694)) (node (lf 1621357445551800392) (lf 1130517868027969592) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3244301) (lf 891802892078989348) (lf 3244301) (lf 3244301))) (node (node (lf 15637880969) (lf 136353804738646) (lf 15637880969) (lf 15637880969)) (node (lf 57730333745161) (lf 9298059833138968330294) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203907735727) (lf 738665111585325064) (lf 140203907735727) (lf 140203907735727)) (node (lf 3211591) (lf 1071965574777389126) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 117660831105059) (lf 8707908152260916215888) (lf 1409359877)) (node (lf 16308953267) (lf 136352864206864) (lf 16308953267) (lf 16308953267)) (node (lf 135804116164807) (lf 136353803927638) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 9002758783581515202574) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 11610988683) (lf 95668451147822) (lf 11610988683) (lf 11610988683)) (node (lf 16711622837) (lf 7896161321232462676012) (lf 16711622837) (lf 16711622837)) (node (lf 7852597349) (lf 138000521674774) (lf 7852597349) (lf 7852597349)) (node (lf 2089087) (lf 17180590100) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 16644595776) (lf 1351717) (lf 1351717)) (node (lf 46734143692805) (lf 1135002771931267118) (lf 46734143692805) (lf 46734143692805)) (node (lf 9150666052579048063176) (lf 1130537660042870852) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440927) (lf 828759099599945766) (lf 3440927) (lf 3440927))) (node (node (lf 8633859947400709554314) (lf 139648916504672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906513037) (lf 9298239977124063477814) (lf 15906513037) (lf 15906513037)) (node (lf 1657386792662171752) (lf 7674728314962298044424) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3277145) (lf 140753327489132) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1105927) (lf 117653515821072) (lf 9076897092324469669996) (lf 1105927)) (node (lf 134702591025331) (lf 138546787385360) (lf 134702591025331) (lf 134702591025331)) (node (lf 12691792317210438565960) (lf 1144050660901109872) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204444672183) (lf 7305793436785970806798) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 44531361882121) (lf 107214464090164) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564843) (lf 9298239971626505338924) (lf 1564843) (lf 1564843)) (node (lf 15906676901) (lf 137999715860516) (lf 15906676901) (lf 15906676901)) (node (lf 141304359002353) (lf 828744800714293270) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10846928735012479320070) (lf 1080973874818842696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736550504451858498) (lf 1080962874132135988) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13429734148749317144620) (lf 138004279394392) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3375405) (lf 8560181054193896308774) (lf 3375405) (lf 3375405))) (node (node (lf 103915728511117) (lf 810742494416699408) (lf 103915728511117) (lf 103915728511117)) (node (lf 130856783577286) (lf 1144030862041055296) (lf 130856783577286) (lf 130856783577286)) (node (lf 132506789224625) (lf 1044909887320686600) (lf 132506789224625) (lf 132506789224625)) (node (lf 3162467) (lf 9002947957855609290808) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208351879) (lf 810742501865848876) (lf 11208351879) (lf 11208351879)) (node (lf 65424633258007) (lf 1116988376642601004) (lf 65424633258007) (lf 65424633258007)) (node (lf 2089183) (lf 1130533257969762312) (lf 2089183) (lf 2089183)) (node (lf 136905775554793) (lf 1107963581578280974) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838659603) (lf 100062001127478) (lf 5838659603) (lf 5838659603)) (node (lf 16980091053) (lf 7896026214343152943150) (lf 16980091053) (lf 16980091053)) (node (lf 16040927463) (lf 1130537658029604902) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 1153055655092715542) (lf 3293443) (lf 3293443))) (node (node (lf 15637733541) (lf 136353670258772) (lf 15637733541) (lf 15637733541)) (node (lf 40136939708425) (lf 1080962874132398132) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368016167084) (lf 1130538762373087342) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391803) (lf 891813893100847160) (lf 3391803) (lf 3391803))) (node (node (lf 11142328850567594852390) (lf 963865983540641808) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14430150867) (lf 7896161336625625464904) (lf 14430150867) (lf 14430150867)) (node (lf 16309182643) (lf 1153030365653811212) (lf 16309182643) (lf 16309182643)) (node (lf 3244399) (lf 1153030369411907652) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1107994367903858758) (lf 1335429)) (node (lf 8781505959233624260750) (lf 109955995140112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16376307922) (lf 9298122900026426048596) (lf 16376307922) (lf 16376307922)) (node (lf 139104933028053) (lf 7231862345302922264590) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1006739467) (lf 819750800632234030) (lf 1006739467) (lf 1006739467)) (node (lf 1515577) (lf 9371765739143089799212) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 138001863180308) (lf 1925351) (lf 1925351)) (node (lf 2056427) (lf 108857557303316) (lf 2056427) (lf 2056427))) (node (node (lf 19193643030) (lf 117653516083264) (lf 19193643030) (lf 19193643030)) (node (lf 175926223028284) (lf 954858784957300782) (lf 175926223028284) (lf 175926223028284)) (node (lf 16175145191) (lf 1130534360702631992) (lf 16175145191) (lf 16175145191)) (node (lf 3408145) (lf 1153030367264423972) (lf 3408145) (lf 3408145))) (node (node (lf 1044936279761125512) (lf 1144031961552699459) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128107132035271) (lf 1117009268034928694) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943791) (lf 747672310840082440) (lf 16040943791) (lf 16040943791)) (node (lf 3195211) (lf 1044949474571255888) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 95668450738192) (lf 9076870055333542608976) (lf 4630618117)) (node (lf 31339638579237) (lf 116554675683344) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609976533143) (lf 9298239994716249522262) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975260727) (lf 891809492772634638) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1417357) (lf 136351119335470) (lf 1417357) (lf 1417357)) (node (lf 499763) (lf 9298113870836938735660) (lf 499763) (lf 499763)) (node (lf 7315693637) (lf 137998776336406) (lf 7315693637) (lf 7315693637)) (node (lf 141304358953199) (lf 7305649325995941199894) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10773132750418740527108) (lf 138551552344128) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953940559313576148996) (lf 9372026949020989390894) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960523) (lf 138001997561926) (lf 7449960523) (lf 7449960523)) (node (lf 3178789) (lf 1107982276497424422) (lf 3178789) (lf 3178789))) (node (node (lf 59926403915789) (lf 1135039058432458864) (lf 59926403915789) (lf 59926403915789)) (node (lf 15839395980) (lf 954873077803057216) (lf 15839395980) (lf 15839395980)) (node (lf 141303419363561) (lf 9076680864566774104072) (lf 141303419363561) (lf 141303419363561)) (node (lf 3391835) (lf 882806687940509752) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764803079) (lf 10939531280) (lf 4764803079) (lf 4764803079)) (node (lf 846777897163571364) (lf 1144046255204073488) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1549291054346960968) (lf 137997836255240) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 140204310421719) (lf 7674737325460087685134) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1225023080250834952) (lf 1135006070465912884) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 2056363) (lf 9372080991117006307372) (lf 2056363) (lf 2056363)) (node (lf 9003074085041038983332) (lf 1130537657895387172) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1157564759124410608) (lf 7674737329858134196246) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 12282355879) (lf 1135017068199903304) (lf 12282355879) (lf 12282355879)) (node (lf 14430052551) (lf 7822320306140008218676) (lf 14430052551) (lf 14430052551)) (node (lf 16980484331) (lf 138005219033176) (lf 16980484331) (lf 16980484331)) (node (lf 3359023) (lf 9076689888258703278118) (lf 3359023) (lf 3359023))) (node (node (lf 130303739076749) (lf 954857684640038928) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783495310) (lf 1135024762163740736) (lf 130856783495310) (lf 130856783495310)) (node (lf 8892402629997261095088) (lf 140746615881736) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3309923) (lf 1107986671322464312) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13356032135) (lf 107213926957100) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730988573316399126) (lf 810742495222071340) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 193520556802136) (lf 140754333794312) (lf 193520556802136) (lf 193520556802136)) (node (lf 136905775456441) (lf 936838887815544852) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159251) (lf 136351656992822) (lf 12282159251) (lf 12282159251)) (node (lf 4362592303) (lf 9371765740242601426990) (lf 4362592303) (lf 4362592303)) (node (lf 16577847527) (lf 138001864065092) (lf 16577847527) (lf 16577847527)) (node (lf 3416479) (lf 891809494249029668) (lf 3416479) (lf 3416479))) (node (node (lf 12416508041) (lf 1144030862041055299) (lf 12416508041) (lf 12416508041)) (node (lf 57730333745223) (lf 900819985864589366) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826572574767) (lf 140754334695542) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375425) (lf 1062950678941237304) (lf 3375425) (lf 3375425))) (node (node (lf 97318524510351) (lf 1144009971319816208) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134419) (lf 9371900862525073948744) (lf 14430134419) (lf 14430134419)) (node (lf 68727329415221) (lf 1153055654421626892) (lf 68727329415221) (lf 68727329415221)) (node (lf 3375473) (lf 1044942872669519940) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 90119) (lf 3228021) (lf 140750642413636) (lf 90119)) (node (lf 131404458762415) (lf 1080962874132037648) (lf 131404458762415) (lf 131404458762415)) (node (lf 51133264076821) (lf 1135017065582428232) (lf 51133264076821) (lf 51133264076821)) (node (lf 13724936101522781798452) (lf 891790796242714638) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9740205138888510980100) (lf 94568939520044) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617327796375) (lf 8855247897879028072492) (lf 100617327796375) (lf 100617327796375)) (node (lf 827459) (lf 1130493675953225742) (lf 827459) (lf 827459)) (node (lf 1153058410315284712) (lf 108863462883348) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 118209782145171) (lf 1144014371850010678) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341879) (lf 1080959575597252654) (lf 8523341879) (lf 8523341879)) (node (lf 15503777959) (lf 138004548419692) (lf 15503777959) (lf 15503777959)) (node (lf 3383707) (lf 7674674287159932289060) (lf 3383707) (lf 3383707))) (node (node (lf 15637815461) (lf 117660831187030) (lf 15637815461) (lf 15637815461)) (node (lf 44535120437257) (lf 136351656181814) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735787) (lf 140746615324680) (lf 140203907735787) (lf 140203907735787)) (node (lf 3522881) (lf 936856486444400708) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 3359103) (lf 9076861042636729712710) (lf 1335435)) (node (lf 131953275027628) (lf 16643522576) (lf 131953275027628) (lf 131953275027628)) (node (lf 65426915254295) (lf 1117024663211212884) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461525) (lf 7231871352502177021966) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 93468018966667) (lf 900815587817930787) (lf 93468018966667) (lf 93468018966667)) (node (lf 12416639157) (lf 1080958476085624876) (lf 12416639157) (lf 12416639157)) (node (lf 1925315) (lf 138004547862548) (lf 1925315) (lf 1925315)) (node (lf 14020088513050138345532) (lf 140750776483860) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 319523) (lf 131948912050211) (lf 319523) (lf 319523)) (node (lf 581699) (lf 963865984212058158) (lf 581699) (lf 581699)) (node (lf 136904835899593) (lf 891820486613844036) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277077) (lf 9002947946860493013028) (lf 3277077) (lf 3277077))) (node (node (lf 3020251147) (lf 16643784739) (lf 3020251147) (lf 3020251147)) (node (lf 8560226109437932765320) (lf 9298122883533751631926) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9372026984762366017710) (lf 140749300629512) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3424597) (lf 127555160834136) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 13086752784) (lf 1108013059601662040) (lf 9463472261)) (node (lf 31339638464533) (lf 117654187327504) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 136355548889184) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13798732086116386390070) (lf 1107982274886811662) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3154239499) (lf 819754099167117364) (lf 3154239499) (lf 3154239499)) (node (lf 417835) (lf 9298122878036193493036) (lf 417835) (lf 417835)) (node (lf 107598678076773038304034852) (lf 140754333909014) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 140204310388927) (lf 828759098526203926) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15369347237) (lf 954873085252239432) (lf 15369347237) (lf 15369347237)) (node (lf 13490495621) (lf 7379517383576880857140) (lf 13490495621) (lf 13490495621)) (node (lf 1941613) (lf 1130538759688732742) (lf 1941613) (lf 1941613)) (node (lf 3326245) (lf 1153022670817132582) (lf 3326245) (lf 3326245))) (node (node (lf 11068532865973856010252) (lf 139654621061246) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040845521) (lf 1135017065582231616) (lf 16040845521) (lf 16040845521)) (node (lf 141303419347177) (lf 9002902895471056437256) (lf 141303419347177) (lf 141303419347177)) (node (lf 3375457) (lf 8781541992974418231352) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764917767) (lf 16643547152) (lf 4764917767) (lf 4764917767)) (node (lf 1098981675520925860) (lf 6715398563727063498796) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 2056403) (lf 1130504670667014152) (lf 2056403) (lf 2056403)) (node (lf 9372063017957968363734) (lf 9076689875064563744782) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 115460667523219) (lf 900827140072210486) (lf 115460667523219) (lf 115460667523219)) (node (lf 4094074925) (lf 810743596881182766) (lf 4094074925) (lf 4094074925)) (node (lf 7047274535) (lf 1130511269750145062) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 1153030366324899862) (lf 3162371) (lf 3162371))) (node (node (lf 15503515783) (lf 963886874261880899) (lf 15503515783) (lf 15503515783)) (node (lf 14430036103) (lf 9298059832039456702516) (lf 14430036103) (lf 14430036103)) (node (lf 132507057823917) (lf 1130538761970434152) (lf 132507057823917) (lf 132507057823917)) (node (lf 3408183) (lf 9002947947960004640806) (lf 3408183) (lf 3408183))) (node (node (lf 8707709974640019669132) (lf 1135001672419213328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192721) (lf 139646433230912) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 1153003977374351372) (lf 7852679219) (lf 7852679219)) (node (lf 3260777) (lf 1153051259327840312) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 8560226107782356140102) (lf 155659)) (node (lf 105015105872015) (lf 100059853537296) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135043605) (lf 9372026963314640552008) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 792716007318929422) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1188989885118226436) (lf 1080958479508570156) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 135801968320663) (lf 819749694476828716) (lf 135801968320663) (lf 135801968320663)) (node (lf 942147) (lf 1130531059349127182) (lf 942147) (lf 942147)) (node (lf 1153058410180968632) (lf 936849882931986452) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12416376969) (lf 109955995164736) (lf 12416376969) (lf 12416376969)) (node (lf 12819292335) (lf 7822320302841473335342) (lf 12819292335) (lf 12819292335)) (node (lf 1621357445551800420) (lf 17181925552) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293449) (lf 882795692824231972) (lf 3293449) (lf 3293449))) (node (node (lf 12416589961) (lf 1080981571400237142) (lf 12416589961) (lf 12416589961)) (node (lf 57730333810761) (lf 900819987475267638) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175194343) (lf 7231862342004387381256) (lf 16175194343) (lf 16175194343)) (node (lf 3293509) (lf 936857585956028486) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 1098992666073038928) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 963880277192015888) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419557713788998) (lf 1144050659022061652) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9298276040563618513076) (lf 8560036925811680657422) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9887652990688889487364) (lf 963865983540641827) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16711622839) (lf 900814489917128748) (lf 16711622839) (lf 16711622839)) (node (lf 8929278100447367282850) (lf 17181925396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153060609606975676) (lf 140751447654420) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1368227) (lf 16643522595) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 9371909855430677545006) (lf 1630403) (lf 1630403)) (node (lf 16712081641) (lf 1130531062973005892) (lf 16712081641) (lf 16712081641)) (node (lf 3326231) (lf 140748494929956) (lf 3326231) (lf 3326231))) (node (node (lf 15772000427) (lf 138549404860512) (lf 15772000427) (lf 15772000427)) (node (lf 1486246156182241290) (lf 1135007169977778230) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 62129856913489) (lf 9002839845076273135624) (lf 62129856913489) (lf 62129856913489)) (node (lf 3539287) (lf 17181311064) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13221601413) (lf 116559171977232) (lf 9076861061328427384936) (lf 13221601413)) (node (lf 93089501971846011145191444) (lf 1144031961552699408) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106603593) (lf 139654620758112) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775538359) (lf 7674674275065304383502) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 95667109314694) (lf 954862082686738484) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548459) (lf 1135001672419639340) (lf 1548459) (lf 1548459)) (node (lf 15638241445) (lf 1130511269615927332) (lf 15638241445) (lf 15638241445)) (node (lf 9445881521099197104318) (lf 1107982275423682582) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125906229502117) (lf 109957605818435) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 900818886352961588) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 1130533262801600592) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260711) (lf 1153029267886997542) (lf 3260711) (lf 3260711))) (node (node (lf 103915728511141) (lf 1144052852273938499) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966907023) (lf 1080980466318344256) (lf 14966907023) (lf 14966907023)) (node (lf 132507057660081) (lf 8560226073697495678984) (lf 132507057660081) (lf 132507057660081)) (node (lf 3490145) (lf 8560226100085774745656) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208302727) (lf 139646432993296) (lf 11208302727) (lf 11208302727)) (node (lf 31339772698647) (lf 7895990184446622285868) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369941) (lf 74775045799944) (lf 8389369941) (lf 8389369941)) (node (lf 9372063017957162926262) (lf 8781587005880947834894) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10182981059645083369476) (lf 963877534855512118) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548469) (lf 819750793988456494) (lf 1548469) (lf 1548469)) (node (lf 7986798663) (lf 1130531060959739942) (lf 7986798663) (lf 7986798663)) (node (lf 3227907) (lf 1044917583902081046) (lf 3227907) (lf 3227907))) (node (node (lf 8486322024707295297670) (lf 116561319559252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 963869282746941492) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980484325) (lf 1130538762238869612) (lf 16980484325) (lf 16980484325)) (node (lf 3277113) (lf 9076861025044543668262) (lf 3277113) (lf 3277113))) (node (node (lf 61026049810471) (lf 95661806960656) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948553) (lf 138555109113920) (lf 16174948553) (lf 16174948553)) (node (lf 16443662515) (lf 140749300662284) (lf 16443662515) (lf 16443662515)) (node (lf 3244397) (lf 891820484265033796) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1044943972181147718) (lf 1106053)) (node (lf 8781442908838841073806) (lf 1080963973643681808) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704470319301) (lf 963886874932985940) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576181) (lf 8559964868217642598414) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13490004101) (lf 1135001672419401772) (lf 13490004101) (lf 13490004101)) (node (lf 9076626847213796245654) (lf 8855256905078282829868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990885) (lf 137999849668628) (lf 1990885) (lf 1990885)) (node (lf 2072827) (lf 107758045659156) (lf 2072827) (lf 2072827))) (node (node (lf 1540236) (lf 116561319460928) (lf 1540236) (lf 1540236)) (node (lf 1441187619047702584) (lf 9298059828740921819182) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1621357445551784008) (lf 138001058037816) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3211535) (lf 8560181053094384680996) (lf 3211535) (lf 3211535))) (node (node (lf 828759099600830600) (lf 1135024762163740707) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912455614661) (lf 9371846809433940754486) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194287) (lf 1153011673687425032) (lf 16175194287) (lf 16175194287)) (node (lf 3260743) (lf 1098987172541661254) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 131952334995523) (lf 8781695128555888640080) (lf 2483101701)) (node (lf 16308920467) (lf 1135017065582231568) (lf 16308920467) (lf 16308920467)) (node (lf 118211661586583) (lf 1135024762163822678) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040562678857908) (lf 9076545759876487626766) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1155211) (lf 95663954616366) (lf 1155211) (lf 1155211)) (node (lf 16711622837) (lf 954857685445673004) (lf 16711622837) (lf 16711622837)) (node (lf 7047258181) (lf 1130504671606538262) (lf 7047258181) (lf 7047258181)) (node (lf 1720444884832141374) (lf 1108015258624950292) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 29140078338053) (lf 138546787123235) (lf 29140078338053) (lf 29140078338053)) (node (lf 55531042021381) (lf 1144009971320225838) (lf 55531042021381) (lf 55531042021381)) (node (lf 1925227) (lf 1130538759554515012) (lf 1925227) (lf 1925227)) (node (lf 3473695) (lf 891809494383247398) (lf 3473695) (lf 3473695))) (node (node (lf 1417261) (lf 139646433230915) (lf 1417261) (lf 1417261)) (node (lf 15906414733) (lf 9372026953419035902006) (lf 15906414733) (lf 15906414733)) (node (lf 1657386792662171728) (lf 882780299661443080) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3293529) (lf 140753864360052) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1006706695) (lf 117658683621392) (lf 1153056760375722092) (lf 1006706695)) (node (lf 134702322573477) (lf 139646433230864) (lf 134702322573477) (lf 134702322573477)) (node (lf 1549291054346977364) (lf 9372081028500401651824) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905775440087) (lf 882783598196326414) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1224988445433233416) (lf 1080971125033140276) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2056383) (lf 9372026947921477763116) (lf 2056383) (lf 2056383)) (node (lf 16443547845) (lf 1130531060825522212) (lf 16443547845) (lf 16443547845)) (node (lf 141304358969585) (lf 1153022669743390742) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10847144912193109418018) (lf 136352864952392) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736542807803314182) (lf 136351521964084) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 139104396091627) (lf 138004547862616) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391789) (lf 8707755006783841157158) (lf 3391789) (lf 3391789))) (node (node (lf 130304812916909) (lf 819749693805658128) (lf 130304812916909) (lf 130304812916909)) (node (lf 122059750949006) (lf 117654187327552) (lf 122059750949006) (lf 122059750949006)) (node (lf 141303419117745) (lf 1071931485487562760) (lf 141303419117745) (lf 141303419117745)) (node (lf 3195235) (lf 1153035866164822072) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355835527) (lf 878300894926897196) (lf 13355835527) (lf 13355835527)) (node (lf 65424633159703) (lf 9297942734051098345516) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555800657) (lf 1130534357481406472) (lf 53332555800657) (lf 53332555800657)) (node (lf 136905775554745) (lf 140747018534926) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838659591) (lf 107214598307894) (lf 5838659591) (lf 5838659591)) (node (lf 2072765) (lf 819750796135940142) (lf 2072765) (lf 2072765)) (node (lf 16577798375) (lf 1130538757541249062) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 7305658340891777351716) (lf 3318163) (lf 3318163))) (node (node (lf 12416589991) (lf 136353669611587) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852103) (lf 136351522226228) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 140754334629998) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 936849889374634040) (lf 3506491) (lf 3506491))) (node (node (lf 11142328850567594852366) (lf 95663954444304) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16309199059) (lf 954873078608461896) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 1044912086343942156) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3260783) (lf 936856480538820676) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 140750776631366) (lf 1204359)) (node (lf 11879702701) (lf 116553870213136) (lf 11879702701) (lf 11879702701)) (node (lf 16376307908) (lf 9371909876321398472788) (lf 16376307908) (lf 16376307908)) (node (lf 139104933028021) (lf 7305649321597894688782) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5033287691) (lf 819750794189783086) (lf 5033287691) (lf 5033287691)) (node (lf 35737953558581) (lf 900814488306450476) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990887) (lf 138001997414420) (lf 1990887) (lf 1990887)) (node (lf 2072701) (lf 1044943972181000212) (lf 2072701) (lf 2072701))) (node (node (lf 19193643022) (lf 117660831105088) (lf 19193643022) (lf 19193643022)) (node (lf 175926223028280) (lf 8855392014166615818286) (lf 175926223028280) (lf 175926223028280)) (node (lf 136904835915977) (lf 1130537659237564472) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457297) (lf 936838888352776228) (lf 3457297) (lf 3457297))) (node (node (lf 1044936280432230536) (lf 1144031966183538774) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128106595147913) (lf 9298113876334496874550) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718439) (lf 1153012773199069192) (lf 17114718439) (lf 17114718439)) (node (lf 3244363) (lf 1071971072335528016) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 98966985670672) (lf 1153055658985029712) (lf 2483200005)) (node (lf 31339638579221) (lf 1080980466318344208) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 9372026971011221946454) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162455) (lf 936845489046421518) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1171471) (lf 1135002774548742190) (lf 1171471) (lf 1171471)) (node (lf 499755) (lf 9371900847131911159852) (lf 499755) (lf 499755)) (node (lf 7315693605) (lf 1130531059885998102) (lf 7315693605) (lf 7315693605)) (node (lf 141304358953183) (lf 7674584207470803320854) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10773348927599370608674) (lf 139648916504640) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 97926681115941660810297348) (lf 1135043457217167406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 1130531063107223622) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 140749300875302) (lf 3195173) (lf 3195173))) (node (node (lf 11068316684945203691532) (lf 1144046257687216240) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15839297676) (lf 963880277192015936) (lf 15839297676) (lf 15839297676)) (node (lf 132507192074417) (lf 1153029265873731592) (lf 132507192074417) (lf 132507192074417)) (node (lf 3440987) (lf 1153029269094957112) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1543626759) (lf 6442999824) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424759972) (lf 138555109113872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007709) (lf 1130485978969063432) (lf 1007709) (lf 1007709)) (node (lf 140204310421687) (lf 891790797451083790) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1204243) (lf 1144021519816441908) (lf 1204243) (lf 1204243)) (node (lf 1126004373065187498) (lf 810743594733699118) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1892455) (lf 1130538757407031332) (lf 1892455) (lf 1892455)) (node (lf 141304291885304) (lf 891795195497594902) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 11745419399) (lf 1135017065582231619) (lf 11745419399) (lf 11745419399)) (node (lf 15503794375) (lf 7896107282434980642868) (lf 15503794375) (lf 15503794375)) (node (lf 139104127639725) (lf 17181925464) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408175) (lf 1153030367398641702) (lf 3408175) (lf 3408175))) (node (node (lf 6936768500368374268044) (lf 963864884028997648) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 1144031961552699456) (lf 1712209) (lf 1712209)) (node (lf 9445818464107209818288) (lf 9003056017858387312648) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3342691) (lf 140749837107256) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1122313) (lf 900827139401121836) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 7379508371979579588652) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520556802128) (lf 137998104690700) (lf 193520556802128) (lf 193520556802128)) (node (lf 141303956283625) (lf 140748494503956) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642899) (lf 136351656206390) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 900815587818078254) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 138001998282822) (lf 16040911047) (lf 16040911047)) (node (lf 3424517) (lf 936845490522816548) (lf 3424517) (lf 3424517))) (node (node (lf 15637880999) (lf 1144030866671910996) (lf 15637880999) (lf 15637880999)) (node (lf 48933166964745) (lf 954863182198341686) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324271) (lf 1152998479547695112) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408193) (lf 1098979475960266808) (lf 3408193) (lf 3408193))) (node (node (lf 105015240155303) (lf 98960341893136) (lf 105015240155303) (lf 105015240155303)) (node (lf 8929188018558074372242) (lf 8855401035659521736776) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329300533) (lf 675618010907705358) (lf 68727329300533) (lf 68727329300533)) (node (lf 3457393) (lf 1062957271447437380) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155655) (lf 3277173) (lf 9076861041537218084932) (lf 155655)) (node (lf 131403519221903) (lf 136351521865744) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327403610181) (lf 1144024264971386952) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781667380) (lf 936826793187508238) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 9740205138888510980100) (lf 94564442988588) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135801968418983) (lf 1116991675177533484) (lf 135801968418983) (lf 135801968418983)) (node (lf 827427) (lf 1130494775464869902) (lf 827427) (lf 827427)) (node (lf 1153058410315284664) (lf 114361021104148) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 963870385950048390) (lf 1144014369366499382) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516143) (lf 136351119310894) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 138004682637422) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178761) (lf 1153022670682914852) (lf 3178761) (lf 3178761))) (node (node (lf 12416491657) (lf 1080981565829988387) (lf 12416491657) (lf 12416491657)) (node (lf 57730333745221) (lf 1135007169977516086) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194347) (lf 6124994647185017716744) (lf 16175194347) (lf 16175194347)) (node (lf 3547567) (lf 107763951403076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3383707) (lf 9076870049835984470086) (lf 1597579)) (node (lf 1466419) (lf 138546787123216) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 9298239993616737894484) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 7305658328797149446158) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1155085) (lf 900815593925050414) (lf 1155085) (lf 1155085)) (node (lf 12416639157) (lf 136350985093164) (lf 12416639157) (lf 12416639157)) (node (lf 1925283) (lf 138004682096660) (lf 1925283) (lf 1925283)) (node (lf 141304224719085) (lf 1044949469739221012) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 352291) (lf 131952334995520) (lf 352291) (lf 352291)) (node (lf 614467) (lf 8855401021365870575662) (lf 614467) (lf 614467)) (node (lf 16712016101) (lf 1130512371275055172) (lf 16712016101) (lf 16712016101)) (node (lf 3293461) (lf 9076734923155465437220) (lf 3293461) (lf 3293461))) (node (node (lf 7181017131) (lf 16644333664) (lf 7181017131) (lf 7181017131)) (node (lf 1044945627757707400) (lf 9371909859828724056118) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974385) (lf 7231952413996934955016) (lf 1974385) (lf 1974385)) (node (lf 3539285) (lf 130853695766616) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074084997) (lf 109962102112272) (lf 140753058463832) (lf 11074084997)) (node (lf 64325255864357) (lf 1080981565829988368) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553853078) (lf 1135039055815114848) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13798700558169410289718) (lf 140749300678670) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 9961448974183116652550) (lf 98960543318068) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11585104751533025017898) (lf 9371909854331165917228) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15906709733) (lf 1130494776941264932) (lf 15906709733) (lf 15906709733)) (node (lf 9445881521099734106334) (lf 891809493309505558) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12148056197) (lf 963880277192015939) (lf 12148056197) (lf 12148056197)) (node (lf 15369674949) (lf 7896026217641687826484) (lf 15369674949) (lf 15369674949)) (node (lf 68726792478765) (lf 140754334302278) (lf 68726792478765) (lf 68726792478765)) (node (lf 3162407) (lf 7305793449980110340134) (lf 3162407) (lf 3162407))) (node (node (lf 97318390292621) (lf 139654620758083) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966988943) (lf 1144024264971190336) (lf 14966988943) (lf 14966988943)) (node (lf 132507057856689) (lf 9076689871766028861448) (lf 132507057856689) (lf 132507057856689)) (node (lf 3408225) (lf 9076689898154307928120) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4765048839) (lf 138549404860432) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 783720897457799212) (lf 1499191) (lf 1499191)) (node (lf 16779034834) (lf 1130511267736879112) (lf 16779034834) (lf 16779034834)) (node (lf 9372063017957968363702) (lf 1153030365788028942) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 46732801122309) (lf 954863182198366262) (lf 46732801122309) (lf 46732801122309)) (node (lf 8389107765) (lf 8855247898978539700270) (lf 8389107765) (lf 8389107765)) (node (lf 7986864231) (lf 1130512369261789222) (lf 7986864231) (lf 7986864231)) (node (lf 3187075) (lf 8560226081394077073430) (lf 3187075) (lf 3187075))) (node (node (lf 100617059360903) (lf 963886881576763476) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503777927) (lf 9371846808334429126708) (lf 15503777927) (lf 15503777927)) (node (lf 16980517101) (lf 140754334580840) (lf 16980517101) (lf 16980517101)) (node (lf 3424567) (lf 1153035864956862502) (lf 3424567) (lf 3424567))) (node (node (lf 8707709976289488437388) (lf 1144008871808172048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712329) (lf 136355548889152) (lf 1712329) (lf 1712329)) (node (lf 7986896947) (lf 7674584201973245181964) (lf 7986896947) (lf 7986896947)) (node (lf 3309929) (lf 1153052358839484472) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286739) (lf 3277175) (lf 8781587036667273412678) (lf 286739)) (node (lf 131403384938639) (lf 954863182198259728) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632900) (lf 1135043458961997896) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641320661) (lf 6789077437138304417806) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1122439) (lf 136350985904172) (lf 1122439) (lf 1122439)) (node (lf 7010591510958326464662) (lf 7822239236948668891180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 1130533258372415502) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056315) (lf 1098979471933243412) (lf 2056315) (lf 2056315))) (node (node (lf 1515657) (lf 109964249595968) (lf 1515657) (lf 1515657)) (node (lf 17114325175) (lf 900815589428756526) (lf 17114325175) (lf 17114325175)) (node (lf 13282160193960349040712) (lf 1130511270958104632) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326217) (lf 1153029267752779812) (lf 3326217) (lf 3326217))) (node (node (lf 15637881009) (lf 136353804476502) (lf 15637881009) (lf 15637881009)) (node (lf 48933703852041) (lf 8855337975369133785142) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192058031) (lf 7305649318299359805448) (lf 132507192058031) (lf 132507192058031)) (node (lf 3342661) (lf 108863463030854) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 3539327) (lf 1107999865461997648) (lf 1089541)) (node (lf 16308936883) (lf 109957605818384) (lf 16308936883) (lf 16308936883)) (node (lf 12617969311018801217558) (lf 9372081013107238862932) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9298276040563618382004) (lf 8707610878401625505806) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 9887652990688889487364) (lf 963865988708352046) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16711622839) (lf 1117002670293975084) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 1130493676490096662) (lf 1876069) (lf 1876069)) (node (lf 1153060609606910140) (lf 127550328864788) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1400995) (lf 16644333632) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 1080959575597514798) (lf 1728707) (lf 1728707)) (node (lf 16175145161) (lf 1130533261996294212) (lf 16175145161) (lf 16175145161)) (node (lf 3359007) (lf 9076861023945032040484) (lf 3359007) (lf 3359007))) (node (node (lf 11745452171) (lf 138546787385411) (lf 11745452171) (lf 11745452171)) (node (lf 15906513093) (lf 1144014369366736950) (lf 15906513093) (lf 15906513093)) (node (lf 62129722695761) (lf 1153022668803866632) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178841) (lf 1099008063262589036) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221798021) (lf 116553870237712) (lf 1153055660595642472) (lf 13221798021)) (node (lf 93091568025198314593337380) (lf 131948912312336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348809) (lf 1144052852273938528) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204444672231) (lf 828740402667782158) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 9346855575561) (lf 98966986031156) (lf 9346855575561) (lf 9346855575561)) (node (lf 2056381) (lf 1144008871808598060) (lf 2056381) (lf 2056381)) (node (lf 16443613413) (lf 1130512369127571492) (lf 16443613413) (lf 16443613413)) (node (lf 9408965512754617893054) (lf 140749300744214) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526040113556504708) (lf 109964249792584) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 963869282075672628) (lf 56630687899719) (lf 56630687899719)) (node (lf 68726792429613) (lf 1130537660848177232) (lf 68726792429613) (lf 68726792429613)) (node (lf 3309863) (lf 7674737338654227218470) (lf 3309863) (lf 3309863))) (node (node (lf 97318390243469) (lf 1144052856904466556) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040648847) (lf 136353669611584) (lf 16040648847) (lf 16040648847)) (node (lf 141303419314385) (lf 9002947931467330224136) (lf 141303419314385) (lf 141303419314385)) (node (lf 3514795) (lf 8707800052675719594040) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 139651063988240) (lf 13355786375) (lf 13355786375)) (node (lf 65424767508519) (lf 783720899605282860) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827031) (lf 137997836812296) (lf 1827031) (lf 1827031)) (node (lf 9372058511608756486326) (lf 9076734911060837531662) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1237015) (lf 100062001020963) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 7379517380278345973806) (lf 16980091061) (lf 16980091061)) (node (lf 7986798631) (lf 1130533259983028262) (lf 7986798631) (lf 7986798631)) (node (lf 3260675) (lf 140747555405846) (lf 3260675) (lf 3260675))) (node (node (lf 11879637157) (lf 1080980466318344259) (lf 11879637157) (lf 11879637157)) (node (lf 48933166964805) (lf 9298122882434240004148) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104127590573) (lf 140754334613612) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309881) (lf 1153055656166457382) (lf 3309881) (lf 3309881))) (node (node (lf 61026049777679) (lf 900815587817930768) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 139654620758080) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 9002839847275296391180) (lf 16577880275) (lf 16577880275)) (node (lf 3162479) (lf 8560181070686570725444) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1071965570348023878) (lf 1138821)) (node (lf 8781505959783715651726) (lf 136351656099856) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134154714497220) (lf 8855401042256591503444) (lf 134154714497220) (lf 134154714497220)) (node (lf 134706483601589) (lf 8781325797102559870990) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1646729) (lf 1144008874291871788) (lf 1646729) (lf 1646729)) (node (lf 9076653869361651826838) (lf 1116992774689177644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876163) (lf 16845766676) (lf 1876163) (lf 1876163)) (node (lf 2089211) (lf 140750642249748) (lf 2089211) (lf 2089211))) (node (node (lf 157234323701774) (lf 117653516058659) (lf 157234323701774) (lf 157234323701774)) (node (lf 1441187619047702584) (lf 9371846805035894243374) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 136905372803303) (lf 1130531062167699512) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244303) (lf 8781541981979301953572) (lf 3244303) (lf 3244303))) (node (node (lf 1044936280432230564) (lf 1135024764781297750) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128106595147973) (lf 954863183003811894) (lf 128106595147973) (lf 128106595147973)) (node (lf 17114718443) (lf 7231871349203642138632) (lf 17114718443) (lf 17114718443)) (node (lf 3293511) (lf 140750777352262) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 94568939094032) (lf 9003056057440805912656) (lf 4630585349)) (node (lf 8929043885775664726162) (lf 1144024264971190288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116164759) (lf 1144031961552781398) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 828759097989333006) (lf 2023543) (lf 2023543))) (node (node (lf 11610988677) (lf 107214061436974) (lf 11610988677) (lf 11610988677)) (node (lf 2039993) (lf 8855392013067104190508) (lf 2039993) (lf 2039993)) (node (lf 7047258149) (lf 1130511268676403222) (lf 7047258149) (lf 7047258149)) (node (lf 1720444884832075838) (lf 140753863868436) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 55528894341157) (lf 138549404860480) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940565910847266882) (lf 1117024660661076014) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7449976939) (lf 140754334285892) (lf 7449976939) (lf 7449976939)) (node (lf 3490079) (lf 936845490657034278) (lf 3490079) (lf 3490079))) (node (node (lf 24741897609229) (lf 139651063988320) (lf 24741897609229) (lf 24741897609229)) (node (lf 15839396036) (lf 1135043457754038326) (lf 15839396036) (lf 15839396036)) (node (lf 1657386792527921232) (lf 8560172030501967134728) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3342681) (lf 140753998577782) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1543577607) (lf 117653516083216) (lf 1543577607) (lf 1543577607)) (node (lf 134702591025317) (lf 136355548889104) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549287205854937160) (lf 1144052860461236348) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 136905775440055) (lf 8560172033800502018062) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1225023080250851340) (lf 136351522775092) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1466539) (lf 1135043457082949676) (lf 1466539) (lf 1466539)) (node (lf 16443547813) (lf 1130533259848810532) (lf 16443547813) (lf 16443547813)) (node (lf 141304224751857) (lf 7305793441184017317910) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 10847144907794593103878) (lf 136352864206915) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 1135006070465888308) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177963) (lf 138004682096728) (lf 16175177963) (lf 16175177963)) (node (lf 3457325) (lf 8781541983078813581350) (lf 3457325) (lf 3457325))) (node (node (lf 130304007577741) (lf 94562295316496) (lf 130304007577741) (lf 130304007577741)) (node (lf 130855843971214) (lf 1080981565829988416) (lf 130855843971214) (lf 130855843971214)) (node (lf 9445818464107210014928) (lf 1098953083654438920) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3228003) (lf 1044936275599753272) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11208417415) (lf 819749701120606252) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855654) (lf 9371729710346070769708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585320401323098192) (lf 1130537656016338952) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956300009) (lf 9076861011850404134926) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5838921751) (lf 1080963977066709046) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 1116992774823395374) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 140754334040102) (lf 15638257863) (lf 15638257863)) (node (lf 3326211) (lf 7674593222366639472676) (lf 3326211) (lf 3326211))) (node (node (lf 11879637129) (lf 1135023665269669972) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874311) (lf 1135006070466150452) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826572574827) (lf 1130538762775740532) (lf 69826572574827) (lf 69826572574827)) (node (lf 3522875) (lf 101166881636408) (lf 3522875) (lf 3522875))) (node (node (lf 11142328850567594819598) (lf 136351119163408) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14295916691) (lf 8855392028460266979400) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 140746884317196) (lf 2007157) (lf 2007157)) (node (lf 3285391) (lf 8560226106682844512324) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 8781695123058330501190) (lf 1335431)) (node (lf 132503030849709) (lf 117653516058640) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 1080980466318442580) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 7674584203072756809742) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9597722763) (lf 95661806960675) (lf 9597722763) (lf 9597722763)) (node (lf 171527639580724) (lf 954857684640202796) (lf 171527639580724) (lf 171527639580724)) (node (lf 1892547) (lf 138002668584980) (lf 1892547) (lf 1892547)) (node (lf 68727329366077) (lf 1071965570347876372) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 157234323701774) (lf 10939531328) (lf 157234323701774) (lf 157234323701774)) (node (lf 175926223011896) (lf 1117009267498057774) (lf 175926223011896) (lf 175926223011896)) (node (lf 16712016103) (lf 1130538758749208632) (lf 16712016103) (lf 16712016103)) (node (lf 3490065) (lf 8560226089090658467876) (lf 3490065) (lf 3490065))) (node (node (lf 1044936280432214152) (lf 131952334995552) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128107132035269) (lf 9371900852629469298742) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773452463) (lf 882802293115224072) (lf 140203773452463) (lf 140203773452463)) (node (lf 3293515) (lf 1098992670099800144) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 100066497314832) (lf 1062977062656868440) (lf 4630683653)) (node (lf 64325255864371) (lf 136353669611536) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553951430) (lf 1135043459901522006) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975162423) (lf 96766553423886) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1140973579) (lf 1135002771931029550) (lf 1140973579) (lf 1140973579)) (node (lf 1007677) (lf 963864884700430380) (lf 1007677) (lf 1007677)) (node (lf 7852564549) (lf 1130533258909286422) (lf 7852564549) (lf 7852564549)) (node (lf 141304358953151) (lf 792724803948953622) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10773348923200854310916) (lf 139646432993344) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940565910645915652) (lf 1144050656471924782) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 1130533262130511942) (lf 15906726059) (lf 15906726059)) (node (lf 3227941) (lf 7305739406784581795878) (lf 3227941) (lf 3227941))) (node (node (lf 11068532865973856059428) (lf 1144046255204073539) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14966988999) (lf 109957605818432) (lf 14966988999) (lf 14966988999)) (node (lf 141303419363537) (lf 7674737322161552801800) (lf 141303419363537) (lf 141303419363537)) (node (lf 3490139) (lf 7674737348549831868472) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2617368583) (lf 13087014928) (lf 2617368583) (lf 2617368583)) (node (lf 1098981675520925874) (lf 139654620758032) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1558312547454173258) (lf 1130493675550572552) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 140204310323415) (lf 8560181040999756775438) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1543675923) (lf 100059853537315) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 7379508373079091216430) (lf 4362575925) (lf 4362575925)) (node (lf 7449944167) (lf 140754334023716) (lf 7449944167) (lf 7449944167)) (node (lf 141304291885296) (lf 8560181045397803286550) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 15503581351) (lf 1135017070347386952) (lf 15503581351) (lf 15503581351)) (node (lf 13490512007) (lf 900818887963639860) (lf 13490512007) (lf 13490512007)) (node (lf 15906726061) (lf 1130533264412213352) (lf 15906726061) (lf 15906726061)) (node (lf 3457327) (lf 936839987864404006) (lf 3457327) (lf 3457327))) (node (node (lf 8707709976289488486564) (lf 94564442800144) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192777) (lf 131948912312384) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818464106941382832) (lf 9076861008551869251592) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3457381) (lf 9003056044246666379320) (lf 3457381) (lf 3457381)))) (node (node (node (lf 40133315338247) (lf 954857684640227372) (lf 40133315338247) (lf 40133315338247)) (node (lf 101717107859607) (lf 7822230229749414133804) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520556769360) (lf 1130494775330652172) (lf 193520556769360) (lf 193520556769360)) (node (lf 141303956283577) (lf 891803990382395412) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159239) (lf 136352529563702) (lf 12282159239) (lf 12282159239)) (node (lf 8523358271) (lf 954858784151830574) (lf 8523358271) (lf 8523358271)) (node (lf 16040911015) (lf 138002669371472) (lf 16040911015) (lf 16040911015)) (node (lf 3482023) (lf 96768029818916) (lf 3482023) (lf 3482023))) (node (node (lf 15637733513) (lf 117654187327523) (lf 15637733513) (lf 15637733513)) (node (lf 57729259986953) (lf 963870381587300406) (lf 57729259986953) (lf 57729259986953)) (node (lf 110621361578709332567834670) (lf 792711608869699592) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3440961) (lf 1107986675215024184) (lf 3440961) (lf 3440961))) (node (node (lf 97318524477583) (lf 954862082686615568) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 1117010368754532424) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 747675606019375118) (lf 68727329169461) (lf 68727329169461)) (node (lf 3482023) (lf 1071964470836396100) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p33576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91464550db80b615fc0ff8cfd0e8a3e0c107820904ce01fc02983c7019238d486950cf81da43643b54e3582163dcc742832b1f2633f4096805301fa00b40278efb048a322c7c884cb09f2119c1fc84ad075e150a645c0090002137c25b90ce8aff099c069805900aa014c2bf90af191638a467480cd079a008c7e181069c5f13640cd4c8b84ce42bc1e18c87077e099c86b90d28aff322c3a2826701a6016402a80530afe38a467483cd21a60164069805519161d142bf8e29079a33a47e1457f83d20cb403f805900aa014c1e18e25072a0f041df8e3121ae0da428084f71c6a38b42bf83af1c5d435e6438fc299171d14069807f00aa01f400480010216322c86b8e3d1c0e3934100817902de39b47358e1f09be434286bc0530a0a0cb40ff8f8519fe435c7cd839706d20f347e15099800e000484c50d9902e1c8a86bc1ff19fe014c096832d0a1243560cf804f079a0324854802ca13b20543f74c8b80aa029c3a2909d0a0a014c03e878b065a43541b4478b877e07fc1968395191642a43c550d5877e029c21ac435218d434625b8245219f14440a090cda1961f8a84ec0530a0a0cb402a83c31c72322480bc39506d20efc7e1c43508cd397639180e88aff139c0058009096216a429b85110fc21b9c3e987ef091e18ec2bf478d8f861e323a2c74504ce034c02b805900b6014c72e8fc31db642bc7614fc381a601fc02c805b00a63f0c7a7812d02da13fc27c900f212e40327e1c0d300fe016402a8053215e38a47af8e81019a008c083841f1e2939763a2826700fe015c02c805b00a6390c72e8ec1025a05b427f84f91dc6425c76f4e5d84ce1d1484e4e0b8786382a721c07f00b2016c029810b1c86427472e80cd004600941e48107083e3a747a88e7f1e2b1024003800121993a760298007000205b427c816f202e40547e18e9d1e2a1024122909981da426422b50178012000425a90971e2e405c74f8fc5048a102422b81410f62432e40b873c9cbb01fc02c805b00aa014c7138e5d1c0a04b40b6840909fe13e473190cf1cbd427603f805900aa014c19690af07860f047158dff1c6210248678e2d07364272734c41f08ad390e02c805b00aa014c7218e3b1e6a3a147c783c9025a05b42048f9309f2433c7c84e43a15e0f0c710474584ce034c03f805700b2016c02a8e430e4a431486583c30782382c70b8179212e385237cc6f90e891c9672180d300b2016c39290d51cd243447a74e6981a601fc02c805500a6001c000832d1cd238a47408f5f040e10247b190cf1ec213dc1b4841f219939a610081ff1cda381c734840902f2433c73550d58662034c02c805500fa014c1d183ab06b605e47148ce9079a434e08390a981c6119a392ce4300fe029c02c805b0e4a430c8688e7f1ea210240058007000242a2868c07f00b6015410081ff1cc6381472e8409219e05e472f50c3866201fc02c805500fa014c19683c30782430c6ff8e2b1c6210248678e2d213b13dc84e50c3865a04b40fc850506d205bc07e8051014a00b2392c7251c851e2e09681f9014a05bc028802c8e4b0cc403f80a700b2016c03e800b000e000486883a702f239fc7a8840901d61c94378878b067a130c86150d180a60efc1ad810701c6431a85fc409219d07f60fe81f905b9390e069805700b6015485f80d300fe042c72190ab80b2016c02a800b000e000471e8f8d1e6e3a1c7ba8f99079e10247ce90cf1f3605cc8558efc9c87042c03f805900b6015400580070002390c85d8e3b1e6a3dcc7428f8f079210247c990cf1f2205cc77d90ab89860914855833ca19f002c00090cea17701fc02c805500a60cb41e18e211c7e38042828409213b0da420f909c9c8701fc02d805521763906005800107860f041cd8e3f1c0239047218409219f12d426f8511212a0cf2866c4570f62205c39180eaa19738440ff8ec0a1931fdc3d950c788ce0b3c08a50c59c2607fc76150bb8016001c0008e8521763e3a861c39b2173061477a50b5878642e2397d0b50e5d43062ba82168e0b1cbc38287c508f942fe76490bd9d8e0f0c70650bb881242a607590a9067142e61e08216a16f04b40b650b5904e1f12859c4a30c594286850847ca1631a5c23985a30d9942be096850502d942b63c488170ed51c4e4068712a12f137c84b50ab81da42a63c590a78fee1c923f6c80d0fd9426e84d8452a133426439150a58d2a1aba851c8170f111ea641387a88eab20743aa50a1a0d21f1a84fc78d0f861d0a84ec00b00020ce422b909b8f12426640b87b08d931a5c36450978016000425a833b0a2242563c488170fc5424e2f583fca12314f42b947fd8ffa16d2847c1a90425209627d86668ffb209441387fa8dff1bfc3fe508d8532422e16b821aa11304bc09882dca10f1a5417985710d61421637f871d01ad1c7e83b83168e031c0438f508385c60b8455850818efa1d8e40e8762a0ff0cbc233443187e210c283ec54d038541ee115907983520bac16e5077a0d21df283ac73b20e720543a35071814e035a837c82f0f0b0c5c381c7030f0941b637387d3091d1d7e3ff875e8eb7209c3ad506b87e6106a834c81d1035419e17e90658636418e08e90618ef6417e413872ea0bb20b439bc7cf0e6d416e4138824a0b31f8440a87d2863f0c6c18ec825104e1dea15cc31f05720c7282bc2fd0235) (ReplayFast.packedGroup 6 0x3f1c751902121ba05bc78c443580b601447c7810b1ee63a1467e81d900a60824103807f07920f1c7c98435051a0a2414280fb0d9e0b743a280cd002e009c233805b1ee6381c0b98efb035609147c1839f8f160e7c26583ff0695381e02d8f7300fa3e440cf90bf1f06136437383ff082a1e2c1248f948e8b0f247c980c90e8a3e447cb85cf1bff0bd436f474580a642fc86e8f831fe23bea21ac3c719fa014c86941d980a201fc02d81d903fe0f2420f812d0216040c74e8f088413028c10480cc83b3107c028807f00b6040c7428f8f1e2a3e0c784820f04120f1c0648e3481c3191c241851080a3014410380d300fe016402a81d9086a38a47af810b1e823a0419680a700a61d140708f6109ee0da41cb8f490356061477b4dfd84660b72070c3cf1ec6014c86e90bf1dee3d246fe80e1019937f61e78f63217e3d2486e8ef7079a0cb401183bb09b2013c0958ce903a2053c11c878b07fe102c7b281cda126119a070c4d9009e04ac6748053040607ec064821d1fe2053c070823905ba1e2c0e6840b1ec91d1667486a988763f0a21ac05100aa01641e18e2b021637fc103807f00a610d41cd86a88e47188c344439b865a0e6c27b83688d53015402c83c11c620efc7118c8700fa38b40cd90bf1c4a013c26c86e707fe119c3c58415049238ca21ac05100aa01641e1843b21ad0966115829083b30144069805900aa38841e18f3683ab0b8c18d41cd89aa013c0e68259029d014621a828505120a3413f81d900a21414196820701a601fc02a807d00a60024000810306d207547268e6f1c0e05e40b78e6b0bc2387a0eac505025a0cb40298009000207fc1e780cd02f205bc05183ab03aa40ec7918eab1fa240d42f0c4e121a107560048007000207542d385e11d1a3c146898fcd096e0b7426f85130fc61bac391873d028204fc11c824b03763f4c0758fcf09aa0ffc2e586a90e89178600380010bc23a9c78f8c8b848a0a7c3b586f18dd639722f0c5a709be144c3f286f10eda0a7c26f85a70a261f8c375873d001200042f084b721ba04fc0dd8ea90b963ab22f0ce7b19a2092479284d51e52172c2a18f21095a178470441d5801200040ea8f051f9a12dc26f85110fc6089437581b51bf907560ea8c9f19a243746a541d58012000416e8225036a07542a18c8b1d4e3c7c8198245097a0a7c0a08e0fa1961daa645c4df191612b42f08e091d5243747904e0989be002c00485370b5212c424790590a25322e0048001095e135428887e30fca1bac378873d0eda04fc14f8e7b04923c9221ac1d900a2034c03f805500a642bc0ff820102f205bc0ba8e4d1cda39ac70f90dd1c0d07660288505025a081c069807f00aa38f421a8f85191609fc1468289050a3e847ba8cff065a014c08180fb1d0e0da41e783cd072e3e743678f9b09ce437477e84d9009e3fc405182dd1c12383c2d385db0a2607643f2814f0de208e43b6829e9c1f1b7c7d14e0985de0bcc0a74c8b80a2034c21a8f8500aa38f4282812d065a081c03f807d00a642bc0858e871eea3e64645839702e60da477e841f048a2e4484c840b1f4619f47cf4c8b821633fc19690d48f671bc43d984568f17001c00090cf053d10d602880d300fe042c85540518a0a01fc02a805319160f0c0288435215e09fc0bc816f0f15380e0da82249bfb1cf409f478b865a014c081836907820e5472c8e491cae386c86e8e02886b322c282805300a20cb4053805500fa0efc3c5843506d1014664583c30a0a04b419680531bfa0da41f58e09215e05bc02841ab8986002c0008409048a0cf4856829e80a30cc4053807d00a603ec028802d014a06ac1124e0982b61c926fecc8b014e014c6fe8103215d37f61ad90c28d9f1a5c3674c8b8a0a0cb402a80530786322464590171c71322e02a807f0a0a0cb40298c8b1c820da2645c35b21751fbe3fb876c8e8b1a2c31a420784ce034c03f805700b2016c02a8053001200043a282070fde3b6c7088ed71d8e3b040ff812d02da137427c816f1dbe3aec25b85110fc61bac39e813f03760ebc77047ef84ce015c02c805500a61fbc7648ec3218a42ba3f7c07f00ae016402a8e0b0aff015c02d805507860f0485e8e1702f205bc0ba8e151c12383c64582451bf9081e13380d300fe016402d805500a615fc1038e5b1f1a3d3c0ff812d02da13fc27c816f02ea403c8068f111f7e437474c42078afe1d14133805900b601540298e4b1e8e389c673832b040e03341e3810b002e008c08387d38fa60e7c2658fb88fa7016402d80551c4e0f1c673807d08ce0fcc71786e78656436a103c05900b615fc72580551c4e339c1338053078e434c2bf805900b601547258e270e8a3d1c79a80c9078e081c7ab81e919ce014c0058009000203f47f88ef508ce10dc7ad84e7075e3d5429b81bb097a04fc39d86e70fa61fbc247863b0b053fc6195812b009e00b27dcc34b1ca70fcc2334e4b8afe1d14133807f00b601540298009000204b4725816d09ba13e47848e531c76397c0b78e1d096e14443f186eb0e7a04fc0dd83af1cc13c26096805302da13e427f8503019a0f1c08580170046041c21f83f321be3fc47c18fef1d263ee40b790dd1e11437e24f849121b70f9c1a54e4b8afe016c02a90db1c760804731805b00aa38160858e051c9601fc02d805502f205bc72f8e1d21bb)) (q (ReplayFast.packedGroup 6 0x39a2807c67d1e5139660928059011b13bc72c408b81160004046500d872e14ca7e9c323006e0cf27e8cf051f9f063c77e4fcd89de3e347934f9d84ce09b47ce8fc7887a3af27e2c12509ee05642758f230b761aec299835b0cc93f0e07c80df1cf53efe3418f289f73102c73d4fa183620b727cec4f7065a0da433583970bd23c2c7cd8f249c6738cc3c44f9b806e3d1a336c037067a3d1c1ff8f25099219b27cac12509e2056271ec12504da38f40454f938e1e1de43cc8e4c9f230c94276842106ad3e3633b8f289f0b08e414f4f8387263c72784cf090ea13dce0448f658e1e1de43f485109ec738940444f61902a1c1c04441d383a6071c16e4f5b8f861d3a7acc4b10a213d5e7a785109eab14447a9c3551e9f386c3f04f49806639ea7a3c323097e3d06203833c9e7f05e477e4e258e1e1de43cc8354888f0cb41cc8e24888b111423084469e6f0fcc2214f358bd213542564f1988120cf2001c05701f2000c0444f17806e022278ac2751dbd3c263bc87e90a193bd6276842b06ad3ba674c805b1dcf1f9c0448ee38f861c3214bc50100de0da214ac29505a20a5a770c05d0136004a708c1231c213b7e0928ec89db7049413781591c62144a38bc74b101a1c5a76bc12502ae3b4671d80889d93139403181589d8f17a433a866a9d87049406f826d02b203e475dc74d1d5b1fdc3954265828e098613282cb04c13aae349830b0d6a3aa682e811a9d4f11bc1ad843e9d4711cc2c886c69d430c448584e9f85c60b7c1708a889d3b194c03f463585fa37fa317c635092a18ba40fc81f0eaf1ffc3ab4e9989c61442749c1a303e93a1e26c814e9d0b17a43164e818bd213543164e7f861a0a3a73cc7790fd104fe0918039037604fa737c09f019939b634b86950db919b62f486308cd319a424e866c9cd704b4732c50302d9398e4178777858e1e1c3bb4e6184f220ae415876790261d9a72fc6670cca0a342204e5d87ea17d2401c817100538be02d8e2e9cb71b043704e5984de056272bc01f095939362788355864a0d52725c32500ce0d5a724c741100f1fdc4034e4384560b72720c12d09fe12b271ec1591c7741cc3834e35810e1cf639e8e33902e1c22718d0730fc138be1928355010e38b63c888150e0d38a61c8837718d1389e68e824519511e9640987a49c4b01241a5481b895a1a642f784668df7206c37d87c708f5388e17186a086770c8c19d4e1d864a0d4a70dc8150f21385e091813e8d431a443504e158d220b9c35045eb8d3217aa709c323096a0e0c19d45eb8bd6119a708c245096e00f40a04e0b896a0e1c2884e09853e1d1c40a87689c0f06a405180cc9c0b18a43564dff8dea11ea645c34107711f4e17d81d48e8b189430984ac8e4f0b8c235872588fa1bd618d86eb8f9a1f3c3c146e788d2114423b46af8d2a186c35845e18d3611cc2cb86cd05a6150a2bfc6950d5a1abc2f484cf095910d600986eb0dd10e7e34b86490d9611842fa428988fa1adc103d05b0f8906ae18886ce80a312dc09f400981a6015c02d805500a206ac76d8e1100120f24771400980a2015c0d5805b00b23b0476381791dbe137c004407f861e1b22004c05100ae06ac02d80591d823b1c02a8e1103fe05e476f80d31db601fc004800102de3aec25b85110fc61bac39e813f036a06ec11285cd1dc106ae02880d300fe015c02c805503563b247098ec302f205bc0ba8ebd040e0f3c774427f8dea1c9a103cee709be12dc7688009000214443f186eb0e7a05041228e788357014402b805900aa06ac70541d98cfe1b820e6c07d022106ae028807f0afd0146069807f00b2016c02a80530012000402881ab1cb63e347a781ff025a05e480681cd201e13fc0b6827f051a05bc7df90111e22138425b85110fc61bac39e8141048a3a620e6c179201a042c74c8fbf21ba05bc78841ab80a2016402d805503b2389c0d583c91ead06ae028805900b6076479a820700fe06ac0e6805900b601547138053019a39fc7a8801700b2016c1cf828921710e7e14d805900b6015471383c719ce01f47a9819b217e3d1c26c86e707fe1e2c1248f59050b105423341ab80a2016402d81d9035607360858f3e8357014402c805b00aa0764713807f040e3cd414280c9078e040c07d8e7f1ea20e7c7a990b900b60164673824503561e2c7a383ff08160cac0e68f58873f01fc02c805b00a642fc86e8f471fe23bd2144c027002e016402d81ab048a0e7c7a3428580a2016402d81d902163cfc142805300aa016c02c805103b2042c7138ce7019a0f1c00b8023004e390c08387d31e8d0a16028805b03b2016402980551cfe389c06483c719ce081c00380010e4a3d1c8548ff119163bd20ecc05100b60154029812d03b238ec1448e63040213fc0bc816d1cbe0a3473284e105090a26028805b00aa07647028e3a850b016c02a8e3b02f2397c03f8009000205bc70e84b70a221f8c375873d027e06d40dd82250b9a39820ecc05100fe016c029820903b210d40ff80cd07920f1c011810b020e0a3414482850e8a35042f0474582f217846888c9d1a7a43740b78cce8bc31b3c004800105ba119c0bc8dff02de1d14813901f1e2e3a7c2f08fc48e8b1d148118fc909ce1a2c0048001212e3c6c25b85110fc61bac39e81410472091c1228ea11d2613542f584150c6137fe2ea8dfe8e8b) (ReplayFast.packedGroup 6 0x10ec029805900ae015477b8ebd1c3e04b4282843d03fe3c9c0b6826701c21de4387808b001239bc6f3443b9e0a433c78e8d9100d61db420f8efd1cf642a4387870d0ef21f0c3db87e910221d3c86d8f25022210f421d80791e4e138404680e10a223d642898ef704ce120c79085a7025a14140b690e503563ca435386de8edb1db40858ebd0eda3b1c77b8d911e3a015c849806b09ca1c3c38687790f861fa43a785111e2a12cc793878b1e493b1e3b6879982ea3bf23c5c06b0f163bdc272870f0e1a1de43e187990e9e3b7c1338ec70a023c44668c32520191e2e28182811d8d1dbe01b8ee71c151db66c8876d1dee016403584e5219e3c1473d90a90e1a1f0c3a7808d1e4e14043b7476d9cf60444867850500f204b477e8d912042015470f81ff02da099c19683cd00d63c8c79384e10a120da41d58f0519a21e2c87487e50fee1db414f824921cd43a60358cd10a2212cc873d0e11e491e2e66883ff0f1609241428f24a0433644849806b1e463c9c27090cf022201e42828efd0e1e1de43f488110a223d6428984831e42169c81090e5825a080429e816d0b4a099c3598644a04301ac79384e10fd214442598f250a26169c7ac8f210906204479486a720421b7a870c5eb08ce038c1fe5021825a1acc2398645035640827c2c47308cd3c8e03590cf022214146c88f051dfa399487081ff1e46387c26f805521261dbe38687c30ede1c3c3bc87e900d614447ac84af09663c8479285e91e5219c4353866b1f0a18b2867cd911e22016c867909281c31384070433d86460cf2871c12502b142f609284e5217943861008e64a1bf138c71250dd819e021a732c077025a0a347324f8584ce3e12867c70f0ef21e6403584e306a903863f4881101c142e62598e98a15300cc044500f819200b2806c42306ad3d4e2718f529cf31c3c73c850e9f9f168c0d54fc79c66022278fc751091e1de43ee406b9e3e3f3c0354f8d879a119a7a0c32d00f210f41b44f3f89ce3b0e29b87d58b02123c3f888170fa91e260318ec280d73c7c8548f3f1dee3c143c48d9100b201ac03c8ebd1e823c9c2778f1d084a1dc27a0cf1f1f1a3d02035cd911e7e3bdc7828f1f0f1213dc196806b06d60da420f8fc7201a3c947e68f27087a0442806cf1f201e3d0679f8d911e3e1e240358f1d07123c2c7a087469f9b016427790b89e833d040ca47f5901e1fdc3fa4f3f9e7e3c7a007c4e7001d3f1612487f88fd7205c3f547f984de382404647f3901a1fca3c4cf1100d63c7c78e837d219d1dc67618e7a890f1d443bc87f882fb209c3b882c6801f14dc323880b1022205c3bc87d50e5a123c00780f880d73c7c243806b1f9e01ec77b806f1b2201e475e80531e0a1e247e6817c9f73149c25647899dee3c1475e826d1dfa05f427784eb1e4e3c8c2de8f1d0e8e3c2c01b80890e121c3440b87c30f121d3c7a38f251e5213242f48fc48e8f13dc806417d84da04940ac8fb90e8d01ae243806b021e05f286dc40b08ad05f678f817d090d3e4e17682dc8e5717a4332417d80d6042c0be8ef700a63af46c88f1109e20c9478e842306ae3ee43c8417d82fa01ae7888f9300da3bdc2788f0500d63af4136832500a61caa394c4230e51435e3bc872c9f2736447888053022201dc7c98ef6a1ab00cc7b04729864a1ca2869c2ef04b51ca6278872921a309b47ca44879e3e121c867d0a91b21431603184ef1d8542e604685e30c8e40443a850ad8cb20a52854c1911df93f0e03390ac8e573c7421183570f2a1fdc3958fc2a03f1964222501789ea3b1a7a4c32b06951ca67ad83568cdb205439444879e3e3f3c782901721723d2427b832d0cda121c2408f3f1dee0164044870d0f861d3c04681591e4e3f1c33983691e4a0e5c25f8f0aa02f407c33690b9218a3af48548f271e92022438687c30e9e023480b50a99e9213dc1968487090210f41b483971e1612fc79285e90cd6099c1468ef700b242a2862c66d1e92015c044870d0f861d3c85f9016a18709c432350bf890e120485ec26d02b142ee0f48580a1733c447a4805b0cda12047b150ad9f223d6c0464fb9902a1c1c8494e6988161822336c66d1cd23ee2046c125011939a677e866d0a62147c0bc8ef7024a01648568f11065a0da47e38f4901121c24387870d102e1de43e187890f6e1d3c0ac84ef1e4e19cc78e8e691e493f1e137826d1f8e3c9a856cefd02f23bdc02c866d1f1a3c9c85687510ef21e648118f1c88b71e2420488170f62116a2a9c5370aa542c606f80f88cdb407c79f8ef70cda3c9c7a48efd1da242b6277812502b209bc0c78f04a1533b440ac4fd1864a09d477a8f951eb73d6c3cb4f9d80b20222336cf3f1dee42a47888f9d0cda3bf27cec32d09ea334401b8f0b072e0da421cc4330872119a336cfd11e3a016404487090e1a205c3e187890e9e1dbc7ce8059024a13d40ac829f091613ac11c8f230cda16f4785900d89964032855c43308cd42a679f8ef700b23e4e7c980592125425e2378466a1273d24044505980b23d867268f610f2140ee2748580a06b13a41aa5033902e1e247a350278c9212b2811c05b1f214086133816c851711cc3674287850e0a2c16e501f80b2405e79f8ef6a0231de44084fbf902e1f542474fb99f7e3c127a0c5d11e5139a627b8e69072e3c2c19180371e8139a619683691f72))) (q (q (ReplayFast.packedGroup 6 0x34c71750e5a1ca4092707ce0f053d43ae7e88ddf00b205e47b6507da0fa03b2808d05102f23db42758fd11bbe01640c28f2f006a43ac808815703de39dc1e19025206a3d8277ecefd0e0d40467e88ddf006a1d3c771808920920e2480850eb9fa2377c81c90e920a205e47b684eb1fa2377c02c81851e5e00d40c78fe32072439c73b809f21d60224383907321a23bc403880cc9c07380c09d50eb9fa2377c0f4880ca1d30e3c82450e789d601640688e3b83de021c71d8156a1cb0f0c73b50e19fa2377c1be9048a06b3f446ef837906e640d2285c50b0675436e01f824502814346031826d21c5433e115830d052542fe07e80e4a12f0fcc84b50bd8082130c858824521731e3c37c8140a163102419e50af9dfa1cea7e8cfd11f6140d681c90118762401a7e8cfd120691ece66884230f2b1ecc3ca4fd1a0223ad40c8818d030641347f18f2f09ca38448668fd0a12705047975011a12640e48088e7700be3ad48248191209a0dec2729025031a060c7f18f2f1c221cec839815703de0f048285093a0920e340c8904ca11b11bc1ec507b88de10fa82ac5c120a9404675a818d1fc60644826904903063cbc83d8e1121961f8c7e8838d06f6404481c507da14e1d0283dc4e5206b05dc7b6502384da3bda810c1ff019940461e19024a01b384475a4fd183063cbc25b85109f9f13940ab47658eca09e27e6c05921510ce601f83389f8b2924528844b147d3c662b585da841f083c27f90b69c3b3c6470e4cd180ca33427cac60d09593e0e23d879b0f8d3d5e115825a9eab08cc25e4f41836212b279ac46107b13ca621286469e4f138c25a8f549e4b150405081b29e4703ec016450ba12a142a790c6771e050ce620483389e3b0c3c16e4f19a1921e52788d0c908b13c2e03190bc88b7116c0b64d91896a3642782cf050a2912161aa85ad09093c163f08efd9c36379a77bc4b502b13bd625985109dd309b475d4ee789ea19cc39545158a2a12042894ee189a20eea76fcbff01ee2e4276dc06f102d3b5e66784669d930c348464ec78de61d3a75ec4b50a1d3aee6f38ea39eb63972743c68d0bd21a2a72fc05f101d381623083d48e2f07bc063871702ad209e07490a7002520762828368902f13dc1b44815a0fe4382409c5031cbd203e2728eda901b016476b47ff86fe3ba2374c4e50dd11fde02c87f88e53019c39447df85d241f23eec37b21711f6e1378fcc8fb301647e247d780c642fa3e7c32b1e691f360338fd08f870c9477a47c180ce4342028c12300a11e1e34a8e04827b048c09e413b824604ea0a0c12302810cde191833686730c8c19c433f86460cfa0a9c12502a50d5e192835682af04940ab4155824a055235cc6930d711ad634986b48d471a443514359864a0d62352c6910d491ade34986b682db0e1c0b647398f0e1ce23cec7cf0f391de63e787cc8def1de437b470f8ef21c3a37ec7c30df91bce3e186f28f6b1f0c3da47978f861e5a262c7ff09891c763ff871c8087204c021479b903a1e6a377c81d0ddd1e7e413879e8f7f1fdc4074775901a1dd23b9c8170ee51c4640b87108dcb205437244c58fbe1312247c7dd091d1ef63ed848e8f771f6424747b98fae123a22fc7c108bd1e863de845e8f3f1ee422f479d8f7e117a3cdc7bb08bd0eb63d083ac8eeb1e741d647738f360eb237ec79f07590b1e3ba82c68ddf1dcc16340438dfa010a009c6ef00251bb637680128dcb1b9400946f38de6004a37bc6f7002539ee03090349cbb019c7ca4297865a0a5a726c37d204538c60958e86897b1a6472e413f897a04fa70fc6971d45379e0338e4c841301cc10445f58d3217d20d9c12f03651b1e34b86c68d971a5c36546cd8d2e1b320a7c12b029d150e34d85428d5b1a5435646ab8d2a1aaa1b4c32d06d108de098823687fb0cbc1fe46b18d2a1ac23f4c4731f9d1ede2808f408ee301ec857472d85ae0b4c148435389c60c947ab83528c870fcc21f41e7870e1cb204cc6e10c361b7a035c099021201aa0acc4e5024a190c0ac41e183c20b340f3406b9bce01aa3b7c5950bb501ae3b7806a8ea316a4285434b80c604948588ebb1d9101ae75e8ef700c60d2c03584e51e0a1d441b58f1d0ee20cb470f80988ea33c7475e834b065a02640358f051bce3bdc09284e504da3b243a887790f6e1fa470585111e1612bc1cc844707fe115c70fc41f084a0a5c7934de7813205dc77e416d807e05b26c8c4e10c863c523d1c30d20f51e663bc87508f231844720478b8a7a0f4a3b7c10f01311db623881aa86973c440358f1d06f639ec271832501321db475e842306ae1e4440a87af08ae0ffc20584091e4a3c2c26a832b0092025c1a5476d82120262396c03f1c1642540b6470d81f2191c808872c8dd30234321ce310a2112167a7850e84fb11bc22141fd84fa07f204ccd9100d63e0c04c443b881e07663e380e1903a1e8a04ccd9108763bdc02c8e7b1b223c743b680e1219e10ec77b806b09ca107c854870f0ef21edc3f4881121b614442898f250906169c04c8ebd087a3c9c32186b303b23ca204ccd911e3a433c21d8ef700d613943b78f0b21521c3c3bc87e90a223d6479083b51bce049438687c30e9e055c0f484850e12205c374803301be004c77080991c3e01d4066443b8f3203820b6c323096a3c62070c76d083e3bf46c8806b219e) (ReplayFast.packedGroup 6 0xbfc35a4fe385ce17fc3514fd184563f3e0a1825a9f8f1c7c3514fb18c6e03bc14a4f73862e3db683b86a4905720ac35a4f658ece1cca797d05b0d6d3bc611883f701c93b6e83486a29d83050c12e4eb580e600b273dc57b0ffb1ff435b4e7786161ad482e811c9c7b17ac318479d8f3a20b23d2c7a5081d38b632086b49c4b08a40be4df981de18dc1494d898e3a1cd26c3cdf91b12019c0328d869b1337e46cc80631b1137e602b805900b63b026efc05906fa13c40448e2d06ad0e761ce8eda8d5338bc1238e0e815b0104717909f1e8d021e7e88ddf1c7a021c05683cf204a3f446ef83c920720de4354471189e2055a354cfb10e2202b40bc8f6d0d52021c7e88ddf079e3d8481246a9810e02b47e886a91bbd1c4605680871fa2377c38886a980b61aa2388c0ad010e1aa47e88ddf1c7a3f446ef904d06fe138c7128710841f01cc10747119fa202246ef400980120222354c3cf2049144e01b8fc71e8d0e562728e0a827705f43a981c2815b3ad47e88ddf1cf63f8c1ca8f6d006639dc02a86a90902144c81c80d101061c2438390cb20e6055c7d881e90e2208940da80ad02763cba388d055010d02b67e88ddf1d6a00cc73b805501a2020c3848711036a073c6fc809b0159144e35484811d6a3f446ef8e7b1fc60e547b680331cee01548038fb10a260224406870903d21c448658225036a04ec8068f2e9c071dec18d413b848a04ea289cfb11d6a401c7e88ddf1cf63f8c0198e771ee6413428987090e0e061486590731e5e404412281e91c051aa675a8fd11bbe00cc73b80550d5241347b28ef101113d961ca8f6d0d5241347b290391f623ad48038fd11bbe39ec7f180331cee015438487070e22432c8398e111f9e3cbc0f48225036a40360e78df90136033c05646a99eca40e47d88eb5200e3f446ef80331cee144c3848707219641cc80681e92021144e7e88ddf00aa021c3548089019e37e481a8512a0230e547b68fd11bbe39dc02a808702ae13c42895007810e170c7d84f659d6a3f446ef83951eda00cc73b8055010e03440418ee30fce3d942d38fb10b7a413427283910a1d3d967d88fd11bbe43a473d8fe3072a3db47e88ddf1d6a00cc73b805501a2020c38390730e12432c7b2904d201a07a40a98e1b2146379c81290492162401c1cb8a1b030a0a74849500d844a06140da8e171e5d3d967e88ddf1d6a00cc1ca8f6d1cee015406880831dc61f9c27283910a2139ee7e88ddf1d6a00cc1ca8f6d1cee015473d904d09ca3ec482483931f9a1c243838ee3219641cc3f38fcf03d23d9428785a7044a06040da80511e5d3d9625b81811e5d3d8e26c90e09cf7063c7d84e798fde0a7a3d5c7ab08590e561ca8fb09adb1f9c28a44e98a8206ca1cac39502f241321cac0871cee3f446ef839509d20e441bf90390a270f0481244e99fa2377c02a816f1e5e105601a8088872b0e540b78f2e872b1c248658175201a3f8a071c4a3092618c2043c0871ada39da043c0e309d241348288f63072a3cbc25b84df010e143c2d6903920fa1052071d05109d241347b183951e5e021c25b84df0a1e16b481c8fd11bbe015402d90e4810f3d8c0718df91fa2377c3f38ee300123f446ef80e31bf23d8c3f38ee30a2639dc3f0905109d241341ca8f2f096e021c81090389adb13a482683951e5e12dc7b180e31bf2414426f8fd11bbe3d94289c03100aa43721cad0491ada1c1c70d8f6309d2413482890110a2616b481c8e79072a39dc73d90248a2735b477187e71ec64144274904d09be144a73ccd6d0e0e386c274904d20a216b473c9038a02335b477187e71ec613a482690511fa2377c02d90250a2a16b41ca90389adb3d8c0718df91fa2377c20a80098012022a20acf631fa2377c0718df9006202221cacd6d200e0e5420a4d6d9dc61f9c82884e9209a137c705441589d241348288ee30fce3d8c26f84d9009e3d2428884e9209a35b42599053082a4042870c04f1e9141f638390219c3639e67b1905109d2413426f83c306aa4092043c03109be034c2d68e79010d40461df84669ee73f447788dde9ec73f446ef84e91de24132071c4e9209a3f446ef80e31de30e4c8244e3ba0fa0502071cfb11fa2377c07180551cee027c02c8f6d00a64082071c4e9209a038c79784b71ec6414426f8fd11ee6377a071cf631fa2377c0718e7700aa02240718e7720223ec2071c04b1c764094196812b00ea027c01680dd1d6a3d8c7e88ddf1ada0f0c7d881cf076e3e3471880e304723bc402b808901d2429c38550119fa2377c02a84e9209a4144383907302de3db40f78fce9ec73f4471e8dde9c773f446ef8e3b1c7b00cc75a448589be121271dc4e9209a3f446ef805b20a2137c7b144e989d23ec2717c24721e11c5e264867d0a651aa67e880831bbd13a68288fd11bbe43ac8088df902f23db427584e90d5239dc04d80cf0e2d1aa67e88ddf21c240941e190e9207113a682881791eda13ac7e88ddf202237e401890eb09d240e43548e77078643ba354c4eb0062033c71d44e9a0a205e47b684eb031e3f8c0c28f2f1fa2377c8088df9006243ac6b680d309d2439c7178e3d1cee409477880750d52205a878c4c1028143be7b1902489d30dac7e88ddf202237e401890eb20a2034c0438709214643b42749006a1db130c19d44e9872e40942748e2f8062)) (q (ReplayFast.packedGroup 6 0x221444484aca1733c0c7c590ed008242e290ec99f134612b290dc22f0c220e7a90cc6a5242f4744411521583b609823b6c6510ed947a631091e8a42708b40165211814e04528f7c66123dd1c063808782a41f0ac45b4520d85da08ac90544338d2e06ac23385010bde10cc335520b86221a5c330865d1e8342247a082dca40b0bec90252098daa2f82903c5f70d41481617c8af4a40708bc16e520181ee045a8ffc0c31661125624a84910cd547f615a8be0a3f717bc25651f986820eda8fbc54d159547d6236854d0d4947ce17591c2a3e3167c2564b69a2322da45ba51ef8cba12b28f3c15b012e06725b4cb7716a2479c8f78ae50a8a2d441718b690fa547be2a28b7705c61fa43298b4905f20c6c5b4c77d20d22da28f3d1e70a561b541f685910bad47b682f91e0a3d71b5475051e796a2479c57287d30efa41a48ed91eaa3cf2d4417191db23ce47ae5b98a830a9a2d441718b68a3d31a343438525204d479e411870306360be45a491e58ca61fa28f1c2f90e3d4786061811ca3bf0bf408e4b698d4a1a8423685f7239e2da28eec3e71915476e05d91d987ce0eea3ddc7bf0f75475e17880bb03c547562cc8542a3a70bc48e15119a2322de28e8c7030635446688c8c4ca38b029c8dd517d81ee046a131d17d04c5470e05d8114a233313c8e282b50a562f944db89b32386025c17691a507da4464116811502220ea405a80790059136e1a184daa39f0d0420e51c5989e1b7c15a91c4a39b08ac8d251cb895a46e40b48290a393052425651c5a38a471e298868ca38b2f948e1c2e3236247064118703237f0bf418d51bd87e645fa8d8c5f70c4646c435151bb826607028dcc64d0cae12b28dbc3dd00fa036a8dac75b0ef546ce2c3858d095946c62368c22a35f0bb408a51ad8286067a8d5c1a903bd46a61ad8444a34f16242c784ac9cf70c2473d42898d260a22076c03d01d912161bb8484a29b13948a64f7385c63dca89ac37d2269116e1c3845a9def0e1c77b4f2786e23c9a42cc62310b11d4626f8750896712cc89b51598982456284fc30f213d43de1fd90f6a34b0bb412f4ec185d63b027e6c3931f991dd619387748ee70c9c3b943ad864e0eb237ec3270df938b61828e2ca2f711cc8bd50ed808243b2388c0670e213f8e2368fe29f370e247cd47c380ca1f0a8d1c71f1c2945862699160903b01ec40e4e31809e38c28d0c69505ea1ac42b6855b08ce0fe4256519f8616417c82d919da332046c31b80ef088521661158858a337208c38187d2a3330c2c35a519785de18a412f519582b639fa8c9c64d0cae448a8c8c2e10629463e82f905b023609c435a518d8a0210cc1b44ee19dc20ee28c5c22d1d69462687991878dc63a826c4c11d1b1203628c2c0bd0239460e23d82070d6910c62258430a30311848bfc623083545f616b82cb0286077a75ac213042e027c75a517b8b3a193c363517985a60b24111856b03c545de1ee80d6a2eb1944343471981ae1c6482f811ca2e701cc7355167a2ce0f628b2c2c908e6459408a51718ae242928b7c2c9022945b62cb84aca2d71c1408e516987d20eea8b2c2f706222bf450d80c3177e047439a871d22ca286c18883dd07ca2f042c8910122cf39bc03a83d2a2cb029c06b8a1aa2c715142ee50278c9e409a134c2f903460c54163826903e1458602581db029d457e01b84b50ffd457601a84b70ffd03b6205824b01d91d462588750a2b70e7423784cb1ca6111a8acc24b028112160338484a2af0f9c1ea515584da05628a9c61b0d5945460388106a29f04242214e578042395a86dc4c321b5428685086a49c7713041258e3a9c6b130c0208e351c2d4536258850ea297418418c47578eae1e028a4c651087d1ca61be8728a28f108c6ef5145865a0f4a8a1c1030cb20a4a8a0c595042544fe3db8110a16742cc2b948598552097a428c85908962142004c031001144f602d8356a27714f4720513986560cb41d3513789c2144289ac05b011144ce37c848ea26310846ef512f865a0f6a896c2fd06311e1e17787868f2b10843ca8f90a257056c155819ca2530ac4088512788a228ca892c2b70221448e2ab856309594486197832d08813dce2358f72a23f1b5c812511d8dae0bd487e90a50c1a444a3bfc7670efd446e311841ca2330fb41a283aaa22f0fcc20c5115835e085a889c5610aaa12b2888c6150c4e12b2887c49d092218c2886c3b7221713547a4910981720452883c11d038b1cbc23d41c1838a0af40e050ff844243fa882d05b20be0c2c849811d0aea02f41ed510388de0f6a755c3f308de0d6c75384410c6e03bc755510187d20f6287fc15b042943f617a86aca06b0b8481a50fb899e15cc2518632a1f3135c0a7421988de0d941ed421584320b4c10a50f788de03f422150f58daa194470f50f38ca21fa2878c0a7077143be0ad8294a1d717ac1fe509f8cc6427a874c62f1f69439e0ad872d0425439618886cca1c30c5c86ec31d0d6943061fd80e4a0ab0c2c3209054a16315ec849509f82060a4a849c30b0d6d41f605381bc8277068c09d50778bde0ff282ac0f70d72417408f5053817a4302828c17d0ea606fa826c61d04b941260fa87370ec140e626b84d30d6140d60d181c2a04b0bd485250218daa164c74e501186ce0f5a806c1671cfd159637987bc8ab315942ac84aca00f) (q (ReplayFast.packedGroup 6 0x2da417f831b0ef61df482f905b20d248bc8d285f72126466408e86a30d42046c2ba8637017a11b42a280ef22020fa458d829508de0f5c1db8341103948be171922d85fe3e4e7c9831a96d30b8c59a8acf0fa6068c3be875505da2da290dc69b24350726902854105c60c6c3bd905f20b6072459a8af51c5a2c94849811d0aea02f4915c46f2201072606181c88e031c0406c520f9032208c3c2d18f0f09482617186c2a37714ac3444541a3e646ec2a051e58ca648b28ddc22b061e1a5c17182fd06361dec3be905f0eaa0bb416e825b034204cc08a80a7037a41e608e80c314dd150690291f30a820b8c18d877d0eaa41a484282ed20f2030c53791778a9a1a8408a85f7014e44668dd8260a10b0b8c83341f78ebe07da83cc0c3165d15062c8907905fa0bb4171831b0f02045438e80a722ee150283ec4730d993a7636a8e9ca0f302f42399100a0cb17dc8d24b6984b604cc83e81148a53421439a41fba0c2046a0e4d20505c641920a5c1c916d207ec88c920f0a52052c5518bdf0a9a41e458191b5a3ca461a83cc1a3201e1cc43624529970214a42d18b810a521fa45c0852906222f7c0a58aa30a9a1a5c31b8303230e1db45ea80f702361cc4399900f0ece0684162827b05da054416e821b045a025c8a881108a532c0c180814b15462f7c2a68b030346403c3ae85290aea030c0fa500f85d21d540e180a7235d14a6176811508e60f9c8b3414b9fa214a42d185290fd21a5c188854903522e04181891f124618dc8c48ea117aa1b8c33880f70296046c39987670f22086c0a8827b044e41e23c8c0cb201d152611690788a530bac49184730a92165c2ce852902861e4437191b50d951e4604b85310d12066c31087908a5314a48fbce651f9f025c088454988e60bac2a48fcf0d9d15265c08b0308e6030c17585490d9a3f3e1688fce8a9318dc18186e30ca219dc5ea80f7023a1cd4399875f0ece3b040a885489d8307c4162827a8a53247c49180970286066c29484ad045e17a4760414b829609828a2cf671dd609b47ea4549812e050c0cd41fb8392483c5b4911903f645142a4822b061e2a8c48f89230d2e2c0c0d180c3060e047439a875f03e20544176828f05ba096c08a80ff01f602840a3802ca28b07249079119228a48247505145a28a2f828f4c7310eaa1bbc0de82270266096a362c0c3060e04720fdc1c9123e248c88c83eb0b222f8429586d51c3e45ec2eb86490ab107265b49119039207ec36251e781862bd28a2c59108e60fac8a2852b0daa175c70f917b07a619243b88097033604ac89151b585a2096a897c06f022142e61a0911683970bac0e5825a8d8b0fac2c8854188e60bb48b3811483f7072488c81fb0a82164c1f5843388e610cc1e94541a232483c5b484730a821fa2361d06106351526297822123cd1506115869705da469412d84d7051741fc90541c985c6483c5b49119225e0a2c37181c905fa11cc18d86cd0efa0b441649069188a15047e782248a830b8c8d2825b0bee1a842a2814323ed124e077811083930724171920506361dec82f80970222074e077811a8393124c36186c50dc61a5c32e8c45039208948fb836b212212bc26983432171072611582eb21120b740d6854103a607248ec454189f60b8c1b58ec10a82208c38187d3166115062fb87cf0d42152483f84ad029a42e2249c6e308e61b2c1688c45245608948fb9091099e4692145d12f241e2da488c84930a820a2c33b91b5044a025c0ce8e65022146d6145867102860982145c2e323d20a2c902831b0efa41a423986cf05a248ac16491b4a4570bac7e7428b861e0a2a8f4cb2f23b70bec3e98f938186418a2a0c2e31d3a481418d877b0efa417c83484730d9a1b1c16882c90ca215047c991b5a446097a7c9cf930ce646927c9d1db0d1915065978ba91862030c9004493a25e483c5b4911909261aec2a086c18a4a18843444541a2322da4907912f09261b0435d8697245615047c9853105c6481418d877d20d2488c3444f9385c648148f4831a8a8315d4115829102a204b427f8531236a1a2417186112446208c38187d3116e12b42a08f92a36b2b2459782fb03461f4c8da81f2a4571aec7e8853105c6481418d877d20d21a248edc5f70d4215148ed4fd185d63f4290dc1ad05b947a63be906923d214c434451e98bee188c351846d183d124e90d84970932124c8f4521b8aea0b8c348922b044a424490d8f811f6615341768a6f1f5a0bec3e980c30ef61e0408a8e4720be1d6c38e80a7079e045c0fb80d50e523e5a90dc57515922cbc17e80c3034607d43ae87610ebe165c2ce86ef0e6e1e0490e81172322486c135830f175148ae298868d0c221a2c36286c3245548b623986caa45713ec1758697211248862cb907f095944be88c81fb230d43c6549917d157d07ee910911916d2483c1718ea10fd21af433b82fd06361e0438e81fb06860f9c1d583d900fa02f487880d483f73a84324864f0cee19c435e83110d2e48b491581fb225e489a915cea10ce219dc916809722720984188812b028e05bc10d80cb245548b6324864f06221a5c04b9139033e0674913812b028e057410b922b819200b4914c22d2349489e16b82cd1e81489616b82cd04bd488e2fb8623244547de8fb8fb28beb08bc2fa52238d421a8c2a6846d156948862d19118a43f) (ReplayFast.packedGroup 6 0x484e05b9212a49705ac5f1523f8c6e1ae20fbc0c323c215ec0fb8734a0bb06a4108908f017a15d482e811ca473488c623521385d602cc909825aa46f067c0cb923580da39aa911c57b23c2417682e9092a437486c25691b902c60a428f6c5450b6d470e237830f0cc60af288cc0bb0775418e17186a29113198c36742bd8b221b3a0e9c61d03931b5c87e416b85620af48e181c905de04540b582ff03a60c6c1708889110a418c30e91a504c20b4416b822d0096446439b882d2332424c31b8575231606143445119910a222408d879101de04440c181710421074e15e91c303920bbc08a816b0ef61df482d875503a618748d2826121fa1ac409882d105ae08b402591191112424c3c885752227086c0b7821683a71dec82f82bd02d60bfc889822b03a64652889c1c902d61acc8e182bd23da18543be87550ef6416c82f82ef022a029c17f8acb05c2444c37090250a8a07040e181330342096c168811d2126046c05e857501de086c10b81770221444e3bd905b20be0bbc17f811d212602f42ba89ab134e2eac7168c3322060d8c8899258a3db0bbc87e90798d62159c37042bd82d60bfc15e829b056a47b215ed1c303920bbc0b582ff2446187487e86b10dae48d418d82bd05c229bc83c8ac9018641262bd9048a46b1dec3be905f0eaa446483c5223a38605ac17f923705fe418a8e1c1c905de470a8f6d223236f1dec15c49b18aea48e20e4c16b05fe07244d689b105da47cc56682e12422312c15a91b70456469412d86210c2204cc8f68b33061a472c34d849b1e8147b60d191ed0ea606f28dbc1c902d647cc56682ed2422312c15a82e1175a0bfc18d877b0f02417c82d871d1c5a30d408e9093023602f42ba90f181de11bc08891b707b13f46237881c902b188c13041db819e36ba0b5c16b056a43c47e8861d05de47340ed8acf05c243f4358911905fa20520edcfd105de05ac30e82b504c204540ed86b0a39b1b447504fd1a1e207247e881c9189e43c475081c921e2313c0b586d5056a48d2878c16b056a0724878822b239a481630e91a4a39b313c599830f0ca60bec148815101861b1439a905f0ebe1dec0f882bd063543c60b582b5240a0bb4878861d21fa098408a86b10da2029c0ed8545166a493c56750f1a40a072459991f324a62b32808c621029209820e5c6110d1105ae0e4924505da05ac11582a704b604ac0e5830d05ba06bc08a804b232a03fc07d89ab00593f4611582ed061a0a9c12d91a509ae313c4d8920b02b60a42792d03505c220563aa91cc839707240b58fd1248a313411582a7234a0bb408a9197061e427c16e81cb1e4a11cc8b3881507ce0a3c40e820907b53f461538fd1159a0b84921416b82d631322a4c5a1005a1e44808416b82d63a8492a416ba4960bf41768115014e072492a923f248a1b84188908902d6168c3f4847320fe418c3be87550a92496456582b122311526188865f0a061522831c31b05c22b2a2a4c2fd05da1dec3be905f0eaa43c41709063017a086c16b82b104b60b7409981a1037905ae1768115016e02cc188854903520bb484485a308e641fc01687911d6a086c0eb816b24b31ac492b9110a497072492a924b247f48fc7508c4ca4af06c42a1525585da481459891c31596494e1708f92a2330bb408a80a70a8a1a9c88c525181de0732927d03523da1d4a926c35b0745492e8c38c4ea493051c12d52478c52473a922c6970d2a313a83ec59120f9490e599924185f63e4a91fcc4d0da6312a91ec5672149072615881c8a47302f488052378ef6488e82f9177a3c22cc2145c3931805072617181c922ee08ac186828b05fe0c6c3bd815b20b60a4431b86b485171a748bb822b05da096c09581c9061a0a2c0ad9195028e0a4407f80fb244626dc01680b50229488e75086530dc545de17691f305160b8c34e92370d660bfc36f831b0ef61df482d875520d248e48bb8acb2332488c91dc6370d0d48e617182ff06361dec82d905f133e268c5d48e2d233204748498115186218dc05e8575017202d410c90f7005948de34e82ed23e60a2c0e482e305fa0c6c3be875520d248d46249177159d48d61888ea10b461fa48c486e30ce2469413082d70edf08b43b782170426032c0b89231820e04423b7c16f0306086c08880cb020d0a2e0e4828b0d661dbc115830d234a08840ad9195052241960818ee7021244aa3b7c28b05fe47cc0e482e3044248d4296906506361df43aa906905da0fa408a876f014e1514918506584420b8c444888515262da42ca82ed07d204543b780b90a8a462c83286a0a46b07248f982210b2a0a2c17f86b305da0b8c34e86dd15960c6c3be875520d2045405392310a8a17761f485dca4631a8491881c0a3630d6c1eb51638c224692145c2ed0392458c11591a504b604ac26b8595051626dc08a804b232a43fc07d879085171a5c239828b0fd1458e0e4869d05fa0bb41719233136626dc18d877d20d2045405c859507d208848c591a50bee46c435086dd22c5462e16882d7231548ce75086d50b260fa42195231826617dc130520f9d5246626fcd1991bf2046a8e6c77d0635414e098921296d30bfc9074541a126414c08e41c985c61a742a081c90dbe47cc1128f8123b62cd45978a6f05fe153418d877b0efa41a48c786a115ea17dc8e641c98a8207248f9822b05c6))))) (q (q (q (ReplayFast.packedGroup 6 0x463c31b8af502c60a5297bc4f709594bd62b39168a5e7186c3554241848206f2978d06122f94bbe0ad8ec89d8f019c7638710a3cb0c3c8f252ed9fc6308a105c2312329028e10580a2a5d7011c87c41f3852205440f952e9858a08ec0de52e7830a1a32730c3050c82398471647778eee208c35050b3899e42ca2a0d05f20b637e416b8540a5cb046c21286b4a5c7464c2e3868aa5c317dc34352df88de3cda2eec5950bb94b7630f868c8a830c2c2a0517d860645f27b2c4f50cdd09e607b82791eca046a840c3152102093a96dc4c90c594b460398b79258f49545b952918c3e12b2944c32f0656105a8f8c04b04b5182e5d58c4d0c8230ca303c60b0906181a38dc575211905ae2cc91f080e705ac1588073235e247c491871b25124694132826105a20b5c117822d0f220524962918b24d305bc10d524b8dae2f821d2c06907494836177825ea4070c2c08d51fd85de18a435850e58616463a832c30b0239146628c835d074910ce2d184328edf0c0c174918f0ef620649568bcb23ea2f7a0fcc595220101ce38d876f061a08ac03982a702d60bb4491891f258207e41489269241a2f920fcc22b061a3e840b481f9240612b2808c1af016a0292807c2f906293b6e0dc86a09d53133426482608edf05ac5f08ea902d6248c38d82b520220c4434b8ea121e6168c3f486710c92193c8d28261244e1dba754c2b502d62e048f9871b17ca0c1476d86df2022403c7548bd4a01f0bb45518be317be153418282b505d2247c491927908de4b148de8bcb08da1a9440c905f231e04747f280bd022a0ecc1ec4edb8e3608840394eb987c616da039d1fd00e519ae2ba80bd0429124e251849b0cd509561a0841880e705ac039414b8dba3432039c0730e36248c186822b02b60a448ca82ed234a4b1c832407380e6492a08bc6df1f0101ce80784931db60bb438d91f302d62a8c5c0807304c204cc08b85a312464a4208bcbdf0a9a0ba45f2928125a101ce8f9816b15462f7c2a682e9170208b416b82270d221c6c11c85f704aa4b6c359814b177e0f8c2d18b810606439410b821317aa02f403980f7022e041c75c87310e6a1bbc38e81b701ad4b6e5f286a125022062966c4cf0ae5403e38d82ed1db63e84348849323e605ac5518b8117be4b0412d82e9060615342b981331a0a3dec16e81a1201e4144398826b02354a4609892cc9d6b140c335449382d6124c11682d702623b6c38d859512460bb49458eb50229124e9258493252141be83786b689271c6c8f9816b17020c0c2494edb85da1c6c8f982d105ee0c440b58aa317c62e045f2825b02663b6c5ef86df0a9a3e048c792d09db705ac5f191f30e362f84249caa305d20bb412d92c1234a17dc48f89230c4618445e591a708da124c76d87308927047408d80bd092605c410a52d9835e029296bc12f025a084a88ac79122294b5640f86a0a5a70bb4901821302be12b2968c75324220702967c4d30ae54b368d282d7045a085c1328790a597057c10a52c98456188430891ca9f431a6c7d052c78456056c14892c124154b162cd85a109594a0682d92810d260c0c82f905b023a09cc05e817d0342085a88ac215222a059c0164273860a4664139811aa4071a6490144e980960982051c0a309d14a8630e86d121f94a2e17691088e370ac438d527f87f6119a924c2ed24910c7618e92bc8e371c6c93f928b0da24a42945d2a1060e4b140b5928aa58b1c6c93f86d725214af6170831aa3d30f9c40e471ba57a4a848f4816b0e362f7a95ed2bd23d14b0e095813104b94afe31191a4a4730c1c91c4df98616417c82d8df8a4ff4afc87e902524fe46bc0b58923123e11cc94183b322cd4afe0b592bea583096c26b825ea57f4afc5ef8b0324fe1c6e18380c323e62a8c5f1854d03461acc11c814b201e2efc38d873107c6045c92880d8a57f49fc95ec2ed25770454239859107d2459a93fd2bb23d205ac581927f05da48f295dc16b17c94a561f483d90b0e4a52163c2c723c147a617691f302d62f8c5818aa317ca1a4417481a30612045405391e923c147268d28261045e4722824c0c320914ae62679090a09341248f05297a52e29ba163c737058d4ade2ba85dea56b065c0cf806d216d4ace0618e76a563159c35852af82a20a42956c2ff06354aae0d181bca553425c58d52a78ca60a4a952c52b0d194a8e3498691189d4a860b58b02a53f15d474e529d8a5a175a94dc5010ccd4a661f483d6a47348e46275297959e4954564529587d20f642c684ad224613541db52938cae1a2a948c16b17c1381e2798e06a51f06a410e81dea507165c941528d86063622806c0ff20194a2e5818be524462f7a944c61d17c14a1e27f85a4a50b11cc36686cb0b2e47ba941c59d222149a6185822b052249a4907c63701de483a940c575212549fe92a8bdea4fb0d741eb527b8a2e1a2a93cc3f90c9618442fa52778ab249d62a184aca4e719f436c527182123b3a937c109088947f60b591fca1cb1db423886e321c949b62d1821aa4d720a435a505d86164172934c22b051d499e08481949c0f13d436741e39c0e39bc0f1526586b6498e23783d2a4c315d41eb41db83b637c292fc4f50ccd49761fe8466a2db11cc8bd916d0d99496e57a8b25166a49661858ea99c5a03dc7545255860e488a929c22b0ca60a42927c5310335) (ReplayFast.packedGroup 6 0x311c10e8f45159e15343508fe50bfa17ec22a81550aba1d2429a81a7214615cc3ef84d101560cfc7de445589ca13ac2d941d78d8a2cd2003c1e120ba001c0eb877f00e60bfc22a8b491506463c3bd92bc88ab0bfc14d82df053a0c6c3bd905b233218dc0fb88f111ea0bd47ca41d7800e41740eb81e11f2643f430c860d05fe115415c877b20b6417c15b85df023646640778275022205dc7a245df91ea23c484982b7204a0bd47ca851f1fc216b408a83b31fa9115610e82f505fe267c4d18ba9159246443bd878120be1c7408a80a7056e45f4832811b258a30c405e90f0800f41740f08073000e474c45b829b05fe3a7c18d877b0efa416c834918f23322eb454986370a9a4b8435040079f26078482e81d705fe01cc10e82b91d3e1dec3be905f20b641a45b98c47000e2ddc541854d0d4246642fb8637056e1a1a003c2b703d23d1400383ff08a9001e0038455a62a4c82003c5df1a463f747488fe71c5a11543d887af21b241cc0ab8001000e03aa7f3d2e5263d311e10081ff02ea05e40bb8fe71ca23f846d785ad019e16a47ea8df107663f925b9c2b90efa41a43bd905b20be01cc17f8b73188e2ea47f19311183e0fcc237919ca0bb075c0f0815b061a45e410e905ca2f301cc8bc921b85be0b84541517982b64c127d9c15b1e3f0b7c9824eb9a55a0c340ad82ad0ef6483c16b93028d73056c0398f81043a3a7c98245df89d613bc35c455d824a3c7c0aa41d783c20bfc039855d1d72177c0eb8f93856e3e022efc55d03c20bfc03982b70bbe3ae645b922315ca0a7457a48b7a60e2dca2efc2b91a461df483485df25a23e4c7f192552552496a2aec1e105fe01cc7d990fd204a1864306917903ae3ae42ae8f93116e0c6c16f922315c922de3bd9223116622dc97c84ac9f270bfc0398b73165e0b7c7c94eb9a1fa186417f80731d72486c91c92af05be0c6a91cc2f50ef6416c85888b3116e3e5290dc9a3133e43f430c82f500e63ae47ca5179855a3e040ebd02505ea08940eb81149f670ab40f082ff1f6615142ef82e3255a1dec3be905b20d21a842fb923b0d693ece0f090fb1f66474c17f80731d3e0c6c3bd905f0bbe4a5c2a691e1165d43ee8e982249d0f0b8c35245dfa4722cca0f0cbe101b207842ef464b8c960fe421f45df9d0e16542968e8704420fa42ef4e879d0e412617a923c9d0f2c0c0398b51170208a45f283050d262f8c1738e8723c21cc46c486ef154606843b74e8780e62d445f182e716062e0411483050d26088c55181a3058d206e280881a83c32f8406c8be500e60784991852d055a08840ad819d032e011c0a784d32091078606c852d123e248c581830721f6030c8f087350ebe4adc17882ad0a5a02ec2b591d703c245e416b81451d0e486a95bcb031546068c0fa83e9256d43ee06c8b0304462a8c0d18307055a247c49180c323c21cd43af81f50aea0fa4971929ca09316542ec4d8983460b94377476f8ad6475a06cc76f01b22f822d0d161022903665f2830b204a43f4267860d01b2247c491902505ea3e540af851f056e2f7c039811522c20ecc0cd85a100fa025c5df868b07c614046c480bd07ad398e15b82f51f2a398c0fbc51f0d15036615b830b17be247c4918b03018641248f081f703461cd40a88aa30e3a157406c84ad0a3e43ea993c2ad23294abe0398a83255e2b92903c65506c6111287dc19d03a2066a75cc2ad0a3e058c0ce8197008e053a3b7c07317ca2d445ef925516061dbc10e932317022f8415b8be524b22f541858be31a1a045c8c788191fc64c9a3b7c0731d722e045f0925917aa2f8c5ef8aa30a9a0c2c5a882e7056e43ec3b7918f1032481c83550fb97c62f7c551854d16a2348c7f29097179643ec2ff8fe89d732f845ef8be324aa2c0c186815b154615340398b5105ce0ab490782d726061fec40c86a10bee471c3468bbf0a123ae2907c30d02b60c2c8ca920f05214b4603992d115c94cfe83486a104871d543778243037d4abe0d19048a2e31cc439a86ef0ebe089c95781f08eff0bcc8b8427784520be4807877f04ed452e14e914aa0c34184807533d85e60b7299dc2ad05214ce626a8630a66f05140cb41eb83d605f299ac10f03314cce15b852d03394ca6012801f01994c2618784732652165c36740d980fa025c98480d8a663194479b532f8ca61b3a996c7bf0c894cae740841a9c4b0c04712532988e612b48f7859d0d9d17ce2f983fb046d4c9e84b8bcaa6272f849898baaa64b08cc1485323843a056c186905c849f08a4127508f843a056c186908ea0df0bfc8375321975a3f8c5cb531fa12e2e8297fcbab184238b497f531d86b60ea27c6c69507e63e34220508184520a74840531b8126067a78cc3e91e310b16095812d032d07ce162822703e54c661188292a62f15142da5315823609d48cc5313853a2dd2988cc491c5a30c2987c2f905fe2eba986c073260a2de2981d05f20b6419484980bd26054c2e97d9026a6130f8c5df5307853a2ea28f4c20107b647a41ec52eb832e4bac0ce530585fe419c18d80bd0ef6417c82d811b2332424c07786370aea3b22981c5750435398e32b8f94837306e473153019756308492c92ffa12e30ca97ec5e90ccd4bee2b686190d55222618788889f2b4294356855b0ada3e52824c30720914be6185905f023603bc82d829b2332)) (q (ReplayFast.packedGroup 6 0x94e177869505ba094c35850eb85de4ac42b3910c839714bc1f581cb07514366235846917a120ae182827a879b19045ec427b905609ea0e5c1cb0442172c1f583cd22ce4762131c263217f0bfc378426384c60be43784afb85fe418c95e8aba84c72ee41318afa9fb72f3c95e8ab89da73b4c7ed8f4384ea3d0a0e5c52f07d60ea429790bf0566067c0a48e6107d6176c1e6835d065a155c891881b039542fe29783eb075202841f5852f0bb60f341ad86dd0d4e405c15891a4a0bb31042258c2ca0a70bbc7f3d1110d61006600c8fe6a02f08b416c822f24b93f9e0278f57020d3ece176905304bd3e4e36e8f8d21d61ac27c6ce6d08cd3c8e095812d033539860958e6098473e9c79c8ecb1d12308c7bb4f1f889e3b7a78ec22b061e0a3a73ec22d217d27ae4f5917d13e512f6315825c802f185c25e4015802e00540664e6381c2103a730c12d03291976187865d26491cbe397811a9c8f1dc40cc41c5838a046a722c69704563c72131c2fb0de10536175814d0992098a4d2c9a517b138fe17082e3112538e623590629c431de423e4e0da24e28fa2b5c56b07d24462378c2e3242e418a06ec07100d20442042c03306d6499404281070e1203743784e0185fa45aa6bfcbcf08a22f0a623c307220d028617680a124664aea622cf3904da3b2a611c4eb0f112dce170872495931f4438182b8936f0bf408e905f236d26962258bce81430bb42c884730d2e0c3c367811520fe02842afc4730b224402050c22b05ba0284844855f054e0a3c8f880711e45268e17e9106933f1de423f48b785c20b8c4f2482794ce0ba4584460f8c1e4a423d8c3d908ce0fd496247778952125c31846a1a2f611cc350855b0bc11a867ca930b05921b2a2efc7450d5916ce3b884448abb03fc0b38294841f0ecc7d1400780e6083c35085b30aba43f481284cf000e11cc34b907f1d421ddc36385970b3a1ec472385df0bd612b23d8c5eb08a91dde26782f50bd218c41ff811522c21ddc085810f0f6247fc7008e0d1c3238fc6bf80df007a015c07590d90e1202241c483b51c711ec68b98f8d202e06623bbd23709ea14cc8fb82508b67001c75086a1041e16cc8ff8e468b671a840038473061e1b342cb86cb0cba19841338ea107920f3c22a8fa31f2e16cc75d8f3d02c239bc77045b386ea3eb22aec55d1d42001a2d0c4d70c59157610791ff0ab9157e10482868abb2f848428c4a88ab4ca422a84ac841f001c750820e84f3134c0a7420f800e1a8415b8f810aba3edc13c820f1c8e479c8bd826f04e23cf47678077216d083e7db800708e61b1c10783c9079e3cf47d18f9704de3aec1f18ba88abb16843508007056e3e0403986970ca61944327855d1c8e177c23985b30a62149c83f85410b2e17841ed855f0ee20da400e87768b67391c8f382b71f0216cc79e819d0f5f09b493845b39cca48d4088455d817a45cc2b2855d1e7a09b476745a180e6001c35090fd204a186430685a104f20adc2d980070f621a8434b851f104e177c23987ae904f001c34b8e371c8a11cc363907f0b2e44ec2568e2104de23c23d8c697265211cc8bd87afa4421b1a2d0c2f50ca6193c33a86730b424ad23bbc4730ca2192434b87770a4e19cc813916d0bc20b2423383fd083a0ed408a4777856e4bac34646b99c62053c26983b68d43001c75090fa8bbf030c45945b3856e1a2a2bcc2df20cd159601191508abb2e048428bac83b7076c7284023804600740664541a0fe47ec23344559cae009c0664279a3ca001a128c197032a025c299423d8ca645c414980ef023d082e114830304f107de1228f0283c303ec10541d78c46097a0dbc0f71cc1045e18491e081b30c342a040a985ca06dc123823b0eed001e0038c4d01b2001c03980a92626075c99180d9000e045a0ebc0732626045c0ad80732626075c54182e12619075e0398f1f2625045e62282ff24462cc2054c1170efe02a20a5c2df04a102a608b90250a8a0bd40f0800700e60ae43be875503ae08f47c0810f02162b2c74581151b4a3b3c17080a901be029c01980570386049c0a581f711a2209a0a5c2b90ef6417c0a5423d83ae0784003811700e608945ba81f785721df43aa877b20b6417c812854521fa17dc16f8fb3159602a416f82ff135226945d5908120ca424c8cc811b026a04dc06085790aee18ec07885648153069405481c283af001c6224117a3a6045a0a5c2ff22ed045e0f0800700e63a7c15c877b0efa416c83481d70296045c62282ab1d162b2c6258fad0a9a1a8420592fe83af001c0398b7503c2001c1128c45188e0ae43be90690ef6416c82f82ff03ae312c7f18bab2602466408d827519ed075e0f0822505561ae2003c1e100e6001c5bc81d7053a2ebc22a807316f2312416f92a3189e07dc17e831b0efa41a47458249047a1a8437785450a9a06848eb8ace83ef474c627807316f2312416f8acf0a9a470414d86a10bee092412392e71cf9075e0f0800703ae0bd40398b7905be26cc4db8455261e2ebc18a877b20be45f461b8f95056e19540fb4455936626dc73141d79f2601cc0038b7903ae2ebc0f08c4f18920ae43be90691fc6308c16f877b20be43ec10e8acf0a9a1a842fb917d20d630da0ebc00703c201cc5bc8c4f18920ae43be90691fc60b7c3c086ff0eaa1dec82f89b504ce0ab408b81d703d2) (ReplayFast.packedGroup 6 0xdd46e44efd9b2a3cb41be8f1a9dab09141238eb68d9b3eb43668f969d230e247d64e519fe60e2480e4df19be236f46ed83811ba137c66f8838f07123fe26f8d005070a40c23d9c0350d511e3e3c78ddb06e640123c7c36f06fa36f2366c36f1f1515067cb8d0d22b5073620d906b08c211941fa85410a860b5c169828f0d9a19ba02ac1cd0f1e19ec33b8fdd22b236bc1c7837d1faa3f241d883af078637c47838fe51ca200c402a80830e12432c09f8efc839b19ec33b81cd1b5e1ecc0848ed48f6719dc33d8d230f1e07346d7915b1f923f743398fe91d2205fc7a284f10f653c1e03e8df103b6034c1e18fd49dfb3c1c0c28f80839b19ec0e6878f0cf619dc77e8fc9072e1eda748c40b1d213bf633b867b1f7a3bf47a24fbd8cf619dc0bc8f809dfb19ec33b8efd00b63ef23c7c67b0cee1e3c7c04fbda1523a423c7c6770cf63ef47ee86731fd245e46d78f9b0f1e1c3c01b916d02f23e747a251798cee19ec8ac4e4b89e2392a8b6c67b0cee3ef47ee83891b5e45660c88f80a273182424490d09c9339240a04e8d84963a3289acf7d080e3dc2878c46d0bfe1bc286ec2ff21ba0832710ce21200d36e66d3836f1b51081e23e82072331363e6dc82471b4d36366c6836f1b1d4286035903d048e3f5280fc2df0a9a468a12fc22b054e097a80bc22f258a462a7b6c2e30a9a3db495e4f8d8c3a3e327f8c44f08fd1a8636886a0933f267c3c14fdb8ab6150a7afc56d0c4a1ac2797d19d07ad3ac615492529ce70adc8e34e658c46473a72fc035226938ae181920083c30aac0f04c478362475242cc2ed10b11d8601e91588193032496c459b8b36495a134c76104d1306e23590a0902b3cbc23d47eb89960e5c7a445bf865a04b487845579b6a0e0c6e9455185d21a8a29ac103203d128e1298949089625121e8c94911ca49644b142eb856a2052129c44f08a2259a0e3c0c3188d06b61859182829b20741eb40198032173c2ea81ac814711bc220401980320bac05180a1029a17042e5821f07ae0cb408a81c7039e094c08883cb00f2484a1e5c2eb025604c412d414d829a06b600c82b12359053600c80a3014216ec1eb832d09ee174417585c51fce16ec0a681ad22da128c82986dd0d0619f48d2401987d2006208cc46107b5006615880190222028c05081190b7616542e083cb0e4639940ce43cb8032028405181190b7245e208ccf350836188c31486dc80330ac405191c1003216e42df81190aae0ea489c835b0796405c8d28f230c224a5208cc01923820ac405085870b1a16fc2dc855707520d6c1e583d080330fa400c91c10562028c08c85cb07ae423440e819c84c71414256411980320ac42ab40858e5e11f200cd1c101460fac1d4835f06b60eac89c927d056202842d3823905da044408a80ef00320ed42ed85510dae0d0c05a916d1f66096c2fb86110ce23c8c110816f1fe212b407d8535010a1fac08c8c1b04c646da60dca1d0896287a3f5c46b08d22e7461792591835046608c87eb04c6030c57dcb2108962caa3f5c0c315fe112c58041198fd638ac18581190e62417c834877b15f6393e5e8844b17b52bee95e8afb08962b12715c7eb04c6046439890690d460ba46c0ca8d24b22a823f5c1190e62417c834877b0fd62fc456d8ac985fa4af23f5c2630d460ba4555408581de0dac5648f5f010a11ac1318a29061607122a8c3ab05da04541da83a906b60d7c08880ef227249f411c86dd0d3a3e34313861522da199405a825b1e4605bc7f8911101f614d4042905d134a0c2c82b905f0ef64af47ed844b158502161d4835f06d62b2472f8f5f00aa022c04287091d623abc3f584b10aa12b267388e2b1b02393c5648e729ebf397c0688f5e9cbf36ac6e98d9b1cbe37628e0c2b1014614bc2dd85cf07ae044403c910108de205a8b6c13122d946768468368a2db0b5c1179274a05f3cd420d41ad895a06b493b4fcb8412158e6da85631ba53e4e24883689f1b0bbc3584e219c4220b2797cf2f0f892dce17f8b729593016440743d18dba0bbc7c680291f25078e17f872483972b2423f40a387a2072c2e080a30b720bac2ca8fcb03c53f9e095916c87a3028c17581cb07a2161c2c685950b72028499482b51f1b3e3436e40a39fce028c0e585950b7202848e091789fcf028c0e583cf0b7e16ec2dc83a90aad3e367c6832f1fcd028e0e580a30b2a16e40508253856a094c36e41cb87d240bc0e5919d23ae032c06486230836098420e83f71fe1475e0e5919d205e4706311811105da21648358564a33b072c05091c1233a176c2b386dca38302840e585c522f146de5258a1924b229828cec5cb22f347f436e502f8396028415a902f0db9005e1178016a2e70e2c7fa502f8ace47f27e5c07102213d7e7af8fcb0fee40ba129c2a70626094a104c2091ff60dcc80a516d825e077a875c2091b6a158e1b88dc084130dfc1c58fec8397072c87582b50412172c2ea8557a2e60bb4886826084130fa487581cb22f217142b185570411083617192ac84130bb408a82b5022203747378e61033a44ac104916d041a4b4c1e9802b08de041a8bcc2b50bb645cc33e8260a2ef114442651739ec60eda8b6c32d0a0a207493c84aca2a303bc22250eb839602848754e7d87f639f289dc2fb257943ee17092aca1d743ac36e50f18a0a448a875c3e921d5))) (q (q (ReplayFast.packedGroup 6 0x13340aa869b0d321594256832d05b20b5414783950cf614c43898c6519c632d468a8d110e02343a389c46308ca0cb422487131962339c6758cf5084209c44764713865a0e543898cc319763f0c65c471384da23fa380c037228d19ee2318465065a112416c82d5051e1a5c472894912c6190468f8cf504da330a1cac39518de34ec1b98d2a872b0e54633837d1a4d0e561b7838918d1055634d869908c61a5c27a866f224212b2052c18302aa0e54052867b0a02159438046f98df234ac1c18d488e0334041c38cfa8cf719ec67e41879a2a0dec68840a582120e540aa8187030605c405285410cf634ec6888ce7197235142128789193902960b8818702120e540aa8183008e04ac0528cff071a340237cc387071a34a2052c36b00de118c232844306d2137419682db05b20f0c072802d014a0ec468083871a6a32dc6728d0f193610943c446cd878234a233dc37b1a01181e303837106f634aa303cd3b070e349a1e7c3af1ad50e560c1818b1a0505560c581831a06181c0c3818302e2062c0aa43379a22019c6714155a0e60b5416c8ce119f2139419b82911a1609bc0468e5d02aa017c67e8c89008e1a5c680839519f613641cc8447079e2e545c88d070af61c8c5c78f19029d0e560f38c96866f33e41ca87e32146386c34d8463025634046f38cfd065a140440d856509a6135c67d8d05066e34221cac12b0729181e0c3818302e2062c09587e11a06338467c83958c0e342c68084e51dea342434d839519f614547ac87cf1a0a13ec1d78d070b5a33fa303c4e50a2a14447ac84b51a0a33ec2b283af1a0233fc7e185ad19fa13f468345658d361a64095832b09b212b219bc4b9080e0cda2a0c4e309ca339a244cd3f075e34e21dfcd3d1a5a0dcc638439b896a0dc474c42a3880e12fc304427f89ca1442032c06508560d620e6c6731d0903b62bd828880730f94061803881630bf4392404985d2153460d403988d645aa00ac0df007a03a4390827f20e61d0c3eb8140801b01543398677001a005401c818b02fe3d347b78f6b1df212fc20380411c5e1d0c3c6833e807319dc00680af002a00e402481791ed60e246ce40af8f1e39446e440498cee0dac00680151be200e41df8e911b3a31ec855881c80733d340bc8f8a802b19dc3398055001a0dac00a90091f1606440c2878f1b7a3c3c7f980350f6e1aa41368ed8802b19dc3398055001a00541b5838906de00e43db8dc903221b3201cc6770ce6015400680150712012401c818b01d9012633b867300aa003400a83891bc606447da40398cee19cc02a800d002a101c1c48039048e02c46c581911d9d00e633b8d9503223c0a00ac36b200a412c00a878f1bb6407401b87b71dde09b474886a9030a3cb200ac1911f59003633d8677001a005401c80491ed605e47d6404980920dac1ba81cd0f6e02ba0e6cdd102fe3d72057d15b022101267b381791f4500e6006836b00aa149c33d86730cee00e46e8804903163d2405790a1207a0ffc05881091dd502be33b800d007237440c88fad001a19dc01c8dd103220dd42a040398cee19cc0068015015e00e40e68f2d030a3eb20e6c6770ce6003400a80af007207341c7806b030a3e8a0e6c01522b619dc339800d015e00e46ca80ed830a3692058c26d053e1da405890730fad02be825903d071e456c6f1403980aa19dc006801506d61edc057826d0a4e091c26080391e920ffc14f80b18ed61da44019073227102be7758eef071e456c6c54039805e1aa200ac00d06560dac02a85270cf619cc27a8677059e1a6434d8d5d1af23544256838f06ea04ac09692c318f6351c66f8cf7073a1edc1238659198a09b4462400d8656149c27a8677076200341e1801500720b54167869905b61a6c64883c1095a35d4095812d075e079466f8cf7043635bc0dd81ef10e100e6006915b06d63c1a00ac3b10cee00546f581791bd900561d8867700aa0dac00687b71bca19cc6fd815104da0054017804f0d5237a200ac7b70a4e19ec33984f50cee3d241d7906b0736007c1e081cc801b0ec433b800d032237b400681910cee3ef479e800d0316064433b801500723c0a00ac00d032219dc3398055002a3ed43d786a8802b062c0c88f20801b19dc339805507623f2400680b1006200543808748802b003433b83b1016200c4339852700aa3ef47e480150aca099c35482a2802b00c405780591f920dac7a48f631dfa03b412384c11c5e1d043a188071dc6020c067801503d2055c38884891cd2407200ac60706fa00547334607802a39d22b2c00d0cee0ec40588fbd015e0ffc01886770ce63f2402a906b01da09242b284810912182440486f90c0d1596018805921a2055c0f4873f06fa3b943898083019e1594733473f80623bbc3898083019e159473a471380621c24380d0cb0c0f38bc151cefd030a3c6a076ceb306fa3a92058cdf706fa37ca057cf6b06fa3d72006c6770ce63f2402a8fbd0762376c6be8d9d1b9236940c28efd048e130401c81410e761cfc3a090730e26429c3f788070e220a8c01c83af1bc206ec006809b016100361d78de103760f746c28039081603b4303800d0fa61c040574e099c1239727dec17f02f23ef27e4d04b1bc60df48144fbd9b4a3c6e7cb837d1f593c1e33d913e9ba33744783901d06f240c2783c37d071e404a6e8cddb1ba2) (ReplayFast.packedGroup 6 0xe4c241429f866216a42d686cd1a9a39641d8874f19063b8c0188d55019f0e4c7ce4065814a319467180651a1e159414f8d1109ee13f40ce8d171a360e0c2b284f71a2e033c3f38ee31a2a3f3464c40cf8aca13dc68b80cf0a0d0a7e1e4829f1a2d0f260328d0f0aca02946328ce300b214241bf819d07923d4c283d14d1a320e6c2e58d22879313742d3839b1a323d4c7ac406580ca344414f8d17014a457c632429f830a33e2032c69b0d3204ac19680651a2e133497b406599c604ac00180a518ca01640328d1f09de0cb4284838b033a0a7c27e8d1b0cf63af41c1c5a70b520e6c68c429f896a13bc0528c65006e0c8c02c81250d361a6434b812b095a134c26b8d191a3a0a7c2f187e30fc23efc85190730a6e384c0ab8d1b1a2607a42e185a480cb0cb434d869908c61a5c3db843d0a02206c1b5866f0cca12bc293826702b2345a001c0a500ca06140018c6519c6345c65a805909ca0e0c68f83c90a0e343c336c66d096a144233dc0590cdb1f9c771878e8a0f0294632846302560cac34d84d91036344464c8033228e34521e4c38b06fe343c68885010ac90e0e052800318ca338c02c8cb500ca061468b8f150e9e3b8c06790a919310a7e25a838b0a21033e1c98d14800701940c280a50d361a64095867b0c6e0e0c0018ced00b239643a4874f1dc60f246968323006e022404183bf070a0cb46a587f70472033c2838145053e12b2283c4ef024a43e40a78d63095e134c2f18d5f1f7e14dc1e08d60819f012c64080cf078632321e4c18519da39643a78ee30c6e1594394829f830a33b402c81cf190200c404180cf01a632346a583c30792141a001c0650cf60e0c336829f07361dac67784b10b52000c1c98cea8ed70a7c1cd857509c20e0c31b80591cb21d3c8398ee30fc21e243fb82390ed61e3c697476b873606142b285071c62073c64180310012020c1c880cf1a9a0f0c647429f89c20e0c2d38223053e14542868391071612c436687291a52175469b47298ed638c2366cce919ca0ebc677429f8fc21f943f390730fde3b8c72c8cb100ae09c414f878f047238c4672466d8cf601941c1866d0d9a33c42e08cf68d9b1b3402c880f07260e2c394476b84721fda336c6cd073619b4258876b19dd19b6270850d0fc241cc00183911cb21ebc678400389c2143400180590dd1000e3f38ee30fc219b465882710006109467546cd89c2169c1cd876b19de32c467884b10b5e015c3d785110fc21f9c70d8ee30f861e3c36647af87160dfc366c6cd19cd0e6e34d869507351dae02c808d20e61f843a78ee309c21fdc11c876b0dd202240048f59095e00bc0a781d1039e320a3b5c059011a1d3c771878f07261ca61bf84828d9b13f42b286cc890734ec6958d5709fa15921c1c185014a31c46308c5d0706120c3898c7509fa31a43e6837b18dd120e78a90730fc21d343df826f09ca029428684830c8e109463747138d361a542d385a918e60e6e0e892ce87073c5483987e109ca029434d86990256159463384b51b220e6c286838318d231ac19684ad09a631cc2d483c118e919ee0328185014a19ec3898c7118c2317463c84e51e16140483985650fc2319c7058c6e8e270cb434d846302561c4c6768cb119ea015c280881b0aca135c6728cf30f1e33ac3b587088e27016439485011aca330c785874f1dc61c4c1c98d5a8f1f0e2c78b472980b20cb434d86990256159425684af09ae1ca43c784e500b245542888cb7198232ec3b587e28f1f1ca46968d63006e02243848d530ed7428c7cd47298e5234b43b4c3891aa51ca61c9838b1a5519ee032818505b20b5414780a50cf615941ca8d870ed61ca46388c612046319a394c76b0ed21ca23b5c6990d2e32f46618cb9196e1504337841f06ae3d3c1cd476984da1da43e08f0b1a791da634c86970e9a1d3c7568ee30006022420f80370cde34d2394cced19ce457c672467b814a361c032818509ba19ec6768c611962339c1bf87690e521c1a3b4c37f011200cc64a47299c363344675467b814a361c03281850cf613ec6b28c79198635141bf8f0b0e9e3b8c389c089006632aa33dc4dd014a361c032818505b20b5414786970a0e19ec1368c5d197a32e41bf87290cd23d4c389472988c61194220467b88c6119422084dd21c641cc3f0874d0fde12440c280a50d361a5434b86690ed619ec0f4821d044215cc394876918e231d46398789896216a4286472989ba02943948c711eb231ca394c49109ba2034394829e8ed713740528d3d0ed63bd46a386711a851dae634873f872634ea33dc6970cd2137487190730fc21d3c771874d0fde12440c280a50e2619ec2d382230e7e1da4638837b02a91da6052837f053e0efc11c8e308e7f029428a8c71053e0224394c239005e053a389cc5d197a0dfc77a8cc50ce2330233dc67b06d63ba233dc6970d2a1c4c33d8c751ac20dfc1508b9321ba2e5233dc6970e522e9c33d8b948e5315ec5c7867b17451c4e5778af30cf7108c0aacd5306fe31ba032c2d905aa0a3c052846308ca04ac0ce84cd02aa19ec26e851f0a3613cc27b844900ca31e468f8cf5198635143948d5a80cb361c16a82d9051e33e467e82db05aa084c34b8065196233c4138842b15ee2e9c2bd8ba280cb02343a7879700ca32ca380cd3706e631ea33dc12b05b20b5414780a5033a)) (q (ReplayFast.packedGroup 6 0x33f40c4c69b0d320cb4131418182a60494001816f02e61a6c34c812b09ba15940c081891a7a357c19684d309590626001817302de054c26e856503021384092800302de1a6c231812b19fa342c682832d09a6206a0c0c1810b5e340a0c0ccfb090200dc19d90a30fc614546814153800605bc0528c62824b000c0b780a518c6000c0b781731a06000c0b7869b0d32138c1bf81250656136472081d11eb214540a98d05075e33fa0a9c5ad1a0d04968af80d3800605bc67d40878d321a5c281828d0cdd00c634c86970a061992001c0030302338405280310006060463140658d321a5c94d403398d60e3463740318062000c0c0803307263402027c3c11a6100ce0018181006200cc27280590cda33ea019c0310006060434d869908c61a54095832b09b200cc027881b1a1612cc68482570b4219fc686404f80b233f486f8c971f9a3402019c7e71dc601648548c968063000c0c481811a05000e052800300ca021c14f839b033a33b401980d31aca054c0278031024a328a018cd651cb21d3c7718223039e320401883311ec61a5c34480990d150cc61b58f9c82a7034c69680371aca39643a78ee300b21da404441258fb21fdc6b1823921f1034e23180d302561a6c0928d2d0656206c69e8485024a34b423180d302561a6c195881b1a7a016486a8ca2824b02941988037024a354c7ce870921460ce4651412586d61edc1df40d380b2029434c86970922135c26c8d2d006e049469e83bf09e2034c87182670cde107c6ef8d52824b34b402c869b0d321a5c3db843d06d619bc13380d321c6054c27581e91ac216942e08e7281a700dc768403387360a7c043806500061a6c34c8697025600cc2b28d2d0646034c19684ad095e134c26b81451abe358c092843d0cc90496676812505aa1a5416c82911aca13bc1378e590bc61e645db8a970a8e123a069c39b010e00cc2b28ced014a34f41df80d3099b1a6434b86650cce107c133848280670a7c043839b19da1a5c06985011a7a00cc33482671d7612161be8d528067107c6a98ddf0066328a069c087073633b4052819d053e019423182d505b20a446b2826f090a08846b385d50b82352c50b80d322ce3202242c6950d2e1b6c6b3439b853e118c16a82d908ca04ac0c284cd019e0e6c28f851b09ea14841488507087e121434b8b9118222ffc3208d7a8a0f04ac26680cf19fa0df46ae84858d2a1a5c36c439b825613340678185053e019400180a50d361a642b284ad0736349c01b83950d321a5c28384850cee351a283cce71a8a12d672c874f09633b8c7ce439b88c60b5434b82d908ca0e6c1b984b10522342c25a853112c62394320843f129112d634b84b51392118c2328641087e264a25ac2d905aa0a4447f44b187360dcc23284b10cee19cc2988417128a35742038d7889631a6434b84858cca040c33344839d46392a1cdc6990d2e3394278839b1a6a120c3328667083e099c1ca8e5d1eb644f2241c6771a6d0e6e6728e590e9e1e5c7268d2a853f021c0528c71030a318a067c69b0d320cb497b4087814a021c0678c6118ce02942728c6f03ce316a067c087014a14240ce80cf00b63c9c1bf84e303a20a7c28a41d186fe016c7a940cf810e0294284819d00ca000c09580cf19ca349c02c84e503a2396483987e109060e4469483c11a621e2469785cd0735120e272880f053f3d642d3839b1a5d074669386990d2e34d40e8843d0a021edc257866f06d6099c0ac40cf814a14240ce84b50716033c85187e30a2a144413f85a709be15041cd8cf119de0f042d78ce8819f033c1c584b5053e3b8c3f3827f09050a7e067829f090733cc7cd8cea819f0e2c25a8037019e13841e4c51107071f8c851833a819f135c1c584b50d361a64231812b019e0cb4256881b09ba14443f38ee30705033e1c584b5006e339c13f87e71dc6033c69d438399ea0a7e02c878e83a31a6c2318d351a4e022e196881a810f01940528509033a021c045837f00b6074464a803321520e0c771839b0fce169c28a41d186fe016c2b2829f1ec20dfc01981d11942327c1da8fc3194a32ac25884fb090a329a14fc29f076207421c1ccef09621ffa14fc37f20b10746018803318f9022e04380a50a1206740328c61014a1594637837b1f8631e427d8c750e263c12043c56509ba136419580a50a120674032869b08c60b5434b82d90256021c6308c69024a206c27e829118f231d4137871318f6022c1cd8bb511f231cc25885370f121f8c7df863906c62e8a045c56509ba029411185cb1c6231cc11c87891cf21f92043c0a50a12067404580871a7e0e6c2e58d46810f022c03280a50a12067414f84d906561a6c231812b1036021c0e8839b1c62172c11c8cf70fee35ea043ccef010e355402c8393101d022e03280a50a12067414f80030792159427e846309b204ac195869b103601e425884dd09060e0c2868cf119d61f843f38537072642747718009011631fc1d88ce901a2321c85d8e6e8907159426e8cf51ab60e4c7ac87e71dc63f3465543c980ca0294284819d053e339c1e487e71dc634ec7e68c9c87931cfc8a643839e12396214fc5650662169c1cd829f19ce34fc02c84b10b52350427d83831a890a7e2b284d906561a6c231812b103613f414f8d730b52021a14fc56509fa0cc414f8d6919e212c402c83838dd2) (q (ReplayFast.packedGroup 6 0x43c7e08f8f032240540848edd1d363c2c83a8e10830b0cb400281831f1d05ce7cc836d1f0d02be0578ff506e240aa057c37706da3fea002c35106560cb40028209069e0cac19680050412125c24f836b0a66143c26b85390e2e19dc0b986b3030a05e40578005065a0cac2d88f86830b02bc002832d06560dcc80d90191ea2178c72c826f09de06121b9c373200640047a584ed0bc639641378185a65a1d320b9c32b065a00141048497093e0dac299853902e60dd436f417386560cb40028209092e127c1b585330a7219dc38b850f09ae103405786df0d3a17340b98373203640642f186031e2606147c74173815e0cac196800504120d441ee8fed200640042f186031e1a05cc2b18f4b049209bc3ed88e9084e11a437381d90821180e01a8e2f0982091c3a088070c091736195832d000a082424b849f06d614cc29c86770e2e143c26b80af04ce173480086030f663c32301c32b200205cc2b182491d291736133832b065a00141048497093e0dac29985390cee1c5c28784d7015e00dc1b9901b20321aa478981731ea21f6474d45b186e63e3a2b1d0030fee3d2a287c49706560cb40028209093e0dac2d8440d892e0cac19680050412127c1b58533081a158c26bc0af000a0cb41958fc106e63eea206c0af06560cb4002820906d6127c206837309ae400c2878179030a3d2c7868e59006a1d248658e2f20021c5c39f450f815e0014206837306563e1a26bc005092e127c195832d04120dac26b440d892e0cac19680050412127c1b58533001a0cac19680050412127c1b580af081a1da480c440d865a02bc80d800506563fb401b82091f1e05e40c28f511e26143c72c40af86560cb4002820906d6127c24b840d0a6602bc00687170ea21e522d8c5330ac71a0c057440d86560cb4002835104120d3e2e780ae841308241be839307123fba002c351000a14e42e7840d069d14e6195832d015d12fe2388466881b0cb4195872906df0dbc1bd8db686eb186c944435186ea1ba21a7c32d0656158a002c36b093e0cb41958005069e43ac3b48dd2869f0cb41958005093e0dac336836f070e1da46e14005800a107c3ca800506d6127c24b832d00420cac8758dd30a6610341a78267251202bc00686830b9a3764320826f12fa366c3f490b6869f10341a7928911d10d3e24b849f06d60cac19690eb1ba614cc0068497093e0dac195832d21d6374c29982ad1b5610343368dd7097e00146e08351069e37642f185390d661914405881110061e64304808d048e366c0b98d928a73125c24f836b06560cb48758dd30a660ab43438dc1000a37646eb85e3081a19b425f834f0dd20e54944883112e225f436f8321065e1a74301846710020f1483685771ba910366eb866d081a360a002c76b1bae4a243c7800512cd1006239907e800b19b4200898508d226344198497093e0dac195832d21d6374c29984bf0dd20f746e08c6d064200343738dd90f8a1f2c27685e30f3e1bfc002853b0a7216c2002cfbf0f7a1e4c37e800506b11e3e3b5832b065a43ac6e98497093e0dac299832d065e11bc3c7476b8ed61e5694482528ed70cb4336836f1b8a0cac19784170ed51e3e006843e8ed7125c24f836b065a19b41b783871b8614cc20382b70a6a36a44748915065a0dbc1c38dc306560a740068dc70bc609bc1518d9902e63632129c253130a11344b647698e2e02ba3a8c32d065e41ea336c32b1b3e0cac6da832d1b620dec6db818f02f206146cb866d1b1916be23985ae8e7f001c42f466d8656369c1b58497093e36d41968db106f636dc29980af001a1c5c6dd8d8f0cd91ca66d88713870e370a374c32d06561ba46da8dc106da372a374c32d06561ba41bc83851fd91ba6196832b1fea0dcc805408586060212366c52b074112a633b84a88acb0cac2b2450fa0ea38ba1bac50f065a0cac1ba46bd85fa1bc233dcffb03223e1a336c26f1c110dd63368db106ea36ca336c38106de36fa287c3890a1d1736196832b1b7236aa2e5c12702521bba01cc307007116be196832f22911686196832b0a62025c1d345659a5641fa254c49f09521af4332454190be01cc46945218a8214844c64541889625c4290c3e510a1143e196832b071e0df47f5450d8d0218b2283cfab08563b2a280c36b098e13d426bc00d0a650a8e26080411c920a8a20ac057082912ce25b850e890b18a412f448185d2153423586a4887b010419e43bf8caa10fa1cdc423198901a60348e6e86731d446a043318baa05ba14fc5d50dbd0a367a390951c15098e21090990f29095e2058c9a83a3170c0a941818d321a5c28182810ccd05be34a86970dbd054e34d869704024a1a092c10d18f5034e0698c691a720e3c69d40d381a631ac1ba8c6e81a70de41be8d48814b38a4635837f1a71000e052800302e6034c14685050aca04940a9876918e1054e1c5838718dd04966338d2d072634aa069c12504c6034c0c08153000605bc0b9812b0312134c26b8d0304ae34140e88cfe84af00dc68485151a0240cc3f141d18b520f0468341cf878235c2069c0d3024a000c0b7812b039d06060a9800302de05cc095818103a20a3428281890aca12bc68185af0a1e1f8c851825719f50a360928263800605bc67e4257806e384a0e7c4d9039d0746001816f03a2134c68241d1824a000c0b7812b039f) (ReplayFast.packedGroup 6 0xd34278832d0e9e1c4486881e9198a01c464881ef1a1a35d427d85a50b860f52196c00319be050c63d808d9dc6397c6ae408399ee014c6918143011a1d3c3cb808300f20cbc6a340839a46000c66f814318f600d467b8053011a1d3c3cb8ee304de020c1978d4706ca0cb2197cc7b1c9a3572196ccc519ee014c0018cdf006a048c16d82d500ea32440688d51078235d410d81ef113a2bcc07980bf0de5050e0a18d0c86571a6434b925e83bb13ec34c8697104a19bc20f835706f600346b341439a46000c66f8143065605dc67b81911ace13946ae837b070e351c69b83c1075e35d46b781dd0f110cae196832b0322359a195c32b1a45050e69181430322359c195832d82ee33da195c00319be12dc272851103bb1f8c8658e111959060e27a84cc828735440c88d67071a3572013c3e50e4900861da93390d6100162008021004e00144ac402b854e433a013c3e7074500860a1802b0ef60cfc010818308d20cbc013888107ce0caa0c1c14300561f1419f81dd08f611f41ee832f24ca060a0a1c02b0f8a001419f832f128a11a423e84d7028500ae208802b08220cb41b9833f0042416c803863720be415c0778445000a0f44157832f128a11a40a187d10e06212c08b8027115221f410f80d888230cb41b9833f0042416c803863720be415c077844505fe1adc00285a112920f444a98425055e0cbc2bd8945115211a486788cb05be37fa1e2c61d04c1009e87d8372804300844e7802713910086252837305fa0cfc34a886f065e25f423483c5133a112c0e289a308f603dc01087d112121c0c564831b11320b7c3d188dc878b0cfc1b981dd065a11bc932841107b50dce49984ef06e60f12277c33f065e2454234840112820c2c0ee832d123a112c88380bd07ae00141f3890e83970f940e544318c6e10c2251c2ff08d6128a276c3e508fd135e0ee832d07ba498a13dc22904f50c261f280ed861203b225dc46b0aa10b1e349830b058d12a637d86a483bf0b6c0ef44a5800a258a1e2c0271275077e00181de83bb0cfc25284a9078a15d400281dd07ba0f9c4af896308d60a2417f890e89531a5c25283c520fd12962ba80050746243c17e84a50ef6243c95e887d06570cac05d83b887470cb419583a2894b416c82f8005065a0cac08e9093017a0f5423989630747025c1d144a385c637fa24fc29d05be125e830917c855b0ab4877448788d60b8c058442788d60b8c31a4351855e0d42200c69708010dc61888370882302f41ee8e00881b499c14743c78ad2447a1bbc567223d0dd68cd86a286e711bc0ee43718b26085a1b6c56923550cbe195832f08310d6617a811486a308ac18792a6869f1b84003433f800a253c2d089aa86430b8c7e3425385ce1c7c7f141dd8d2a41fa0d9c2ff230506361f2847c820f1a5c7c2406190323f8a013c005004e243c013802b124624ac42283e50092474c43d402b865a0cac0154027804e0b8c195832f020e234c23580610832050c3e390690d4a15140c688d50a9a21d405d83bc831b041c00288cb11a611ac171832d065614ac1d083dd0161041e2d0800506560cbc4a78061083211ac0838945030b1f1c0b9d0691fc5050e23d818308f9009e1718061028611ac197917f02e6009c058818389460cb419583dd0d9a1482013c2fd08d611ec0e287d101ee1c0c0134173800a16844a4414384721502083c4a308f5009e15a8107041a08ac00284a5004e16844b182ed02e6391412d814302b606ca0b9c30f1d61041e03082e306560cbc47a88ed08d6106447480af889618d2030c2e3065a16bc29a806112120bfc18d80af0ef501862d7800502e601840834173800a16844a7406185c60cb4030900f0ef6026e82f905b0135018623582e300c21a942a282f90656463c3e2847d07ba0eda030c5af000a206403081078b42258a057d05b20be0cb429a85af1212026e8038637088a03bc82b4061a0b6401c31b8750807718dc803402b8a560fac1d040218186230a002c00500420cb4195832f021210640518252804300141958185004202bc0c8817280430014010819302fe06440c28f771e7200ac39d90731cba0424622402b8656001401081911f0e062c77f81931eee436c744402180420cac0c2803b06e23ff40158e55069e00141978f8702ee3d2c23383c51ffe16a429b81ef2076121c388403b80560d3c0108185000a39c481f8fa5031a060c0bb8fd71e563da4278832b1ff6010409184bb00c20c841978467078a410429b81ef0e221d243a5874f2146432c7df87f30f2e0cfc0a08e2f0b060d641ff8239208618e43bb90470ce24112015c34f078e41fa010c3b307d20d44002832f06e6119c01083c5208206447d34021865e00141a8837308ce0db4239846f078e00846fa8e710076026c0158eed1d5e037c7d28185000a0c840c181771e563da409181ef1d8d00ae0848004804300142ba8185032205fc0c9802102120dd42548ee721f90086002819302fe062c0c880210aea06142528497005615cc178850103ba1cb408383758a0e308a1b9c4a5092e1a5416782db0006354c2b9819103b90db6002832b0cf50d460c2800506560dc42b28f87031a060c0bb8fbb1e1a3d2c1e28fff078e39540f787110e92432c7088e94869f0cb419586071aa50616002832d030a3d440bb8f8e830b0cb40c28f13000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c72b801b102e107c092841b1e9104960a18125071234cc69a87db19c904966ac8d5b0fb633aa069c29f01a5043602b810d00ca049434c869b000a398404141258d2a01440328697024a148c36c41439a2a343c1c48c64824b0014001869b0d32398425684f90329043602b806500a2000c34c82cf05aa1a5416c810904b605fc147805f021a0294091c67d25b5043623284630886000c16c82cf04b633e468082d505b20a3c6598d0b04e210945a340a5800602946658cdb0492324a052ce27048e092c64c408d898e17142b940838a3e3ee203cc00319ba0914655405f8cee0caa02bcd03000601940288079033600140018cd518e200d468b869b0d3204b402f8cbd00ae020c20a87090e0e428c8658e1b1c5e358c0468189095a34f426e8354811b000c66a84d521da34b2041cc710662352c1c78d5280bf04b40018cd518e200d468b8123059e0b6402f87b7031235942578d5301060e241c78d2d1a96135426881d104ba358c3448d5f1ac2091c71785e311b2139c29b91328107345c6a9800319aa0b3c16c80831a5a135412e8d630d12091c5b140838006335485e8ca280bf000c66a8c71006a345c34a8d3d00b6017c04487090e0e428c8658e1b1c5e358c0418d2d09863f4c0a083ff047218bc6a986711f223592041c005025a000c66a8d170d361a64167869505b2135412d8ca3095a18cc122850307fe35941318d5280bf1a5434b829f00bd01e60018cd500ca345c0848ca3197a09140bb801519d9019602882b71cd900ce01983910726352202fc0a51a9631c41bc8d3c80a301446b38065031e3432028c05f1a8e000c66f84b71aba0dec0288d7b00cf10841a9405180be351c6ae837b00ca1a5c03c818119ee133424880510cd2099c141839b0905014602f8d4700ce35d46ae837b0006337c271806508c6119420f84411c960434028803518f501e61bd84e30006337c25b86750a2235e43f190cb0ec232b2033c05f1a8e35741bd84e300ca1a64231869708ca019c67b84ff00f2204c140817b0cea19bc63d8d79083e44f47a787dc80f3001434c869b00be351c6ae806719ee390427f812d06f6142423184651af610fc2108bff0d0a183c26a8bf31a6e1024656406786f6000c66f84b700ce01e46bd91371e9e3e4203cc0670006337c1bd84e3096e09fc0ac87e104ce386c0ee40518006337c34d86950f261e5c86587e700a212cc0da85a70b5215cc6b7407789aa062202fcd5d00f235ec23182d505b2119402f8d3700ee33142218425103a33dc14c827517160e1c1c48d67073a31ea03bc05f1a6e019403b8389024901de00280791af6017c03b8d6709ee1a6c34c808d010612b2046cd3708ca13246bc8417080e149c5fc40779a6e13840f38cac80bf01e402f850509ee359c03b808d0726042463d408d80f2017c28284f700ee33dc0ab814318f501de6bd8d6719ee33142128275069632b202fc0791af6000c66f846308ca02346b384b700be44dc3f0907300ee33142218f15103a33da03bc079011a017c032814318f601dc0abc00319be35ec6b384b7226e00d425887e682870434032405f80f235ec0468d6709c201941c9838d18f635441e083af078635d46b78c910f1205ec3f08cf720e607bc02f8156811b0014032869b0d32132c72b84ad06d2006c7a48083011a1d1c1f481931aa20e3c63d408d8d0241aa041c065056e255203cc065053601e46b3805505560caa03cc06500f2043c63d407980ca35743db8cc50006337c01a839300ae022477187e7096e09fc03bccf702ea3432032c00319be348c0a18c7b00ca01dc03c8d67096e020c0468d470f6e3574662839300ae10548aa8ee319ee1f9c7358511033e137c1008d74811b000c8ae8cde810701e434580791ace01dc0a18c7b0006337c041915d1a8e023409681890ee23574267819f040208841c98d6f1aea16a4604408d8006066a041c0791ace348c0018cdf028631ec16782d91af209741238b630726357203ccd230006337c0a18c7b059e0b646ae80791af6020c6bc825d0d0e091c2f18b6311ae1fdc151837d19ee34dc6a384cb0311020e00280791af6050c63d8d5d0006337c01a869b0d32132404184ad019e13e46a3913119ed020e03c8d7b028631ec691800319be04b467b87f7048a32b203cc00500ee348c0018cdf0d361a6416782d909ea0cac2938673001a12b46bc825d048e232203bc14318f6020c6b38077025a01e46a381890006337c691803504ce1aa46bc84d51a6e0e2c40e841f05aa1a5434b82d90206331414984150cb21c2c6ae8c11181e1fbc86482a108b211ac85f408380ee04b403c8d470312348c0018cdf028631ec01a84c9099635e469b8e2f0e861e347cd8d5c80f301dc03c8d6702f2343203cc00319be050c8ae8c7a80ef099c0018cdf028631ec16a82d919ee0a4414787b7010501960018cdf028631ec16a82d900ca099c03b8cf7051e01e4041cd471cba02343a7407782c20196691814318f61a6c34c846308ca019403d80771a8e33140418d7b089209c42158b8b02ca1c041bf8e570996359a041c07b1a8e31ec0018cdf0d361a6434b85031cae199c293915d1acd01960028053003e348c34d846319ee020c6bd832d1a8e01e4032881b198a3574293868d09aa09b46b38ef71a6d0cb60418d7b19ee348c34d84630d2e) (ReplayFast.packedGroup 6 0x10fc3f190cb00a22d9c5ae814102c600f45a2864119550146002801b096e019402b80330d321a6c0968037000213542568503008201440338d11048a3272028c0791a3d0006002801b096e019402b8041006e00cc09681510a12000c34d8699059e118c34b82d908ca097400084d1095a13742818511087e1a243f08bff18222d8c70d816300b233445c88421060a09ea000c00305b20b3c032825d003612dc02b8041006614240288d191a7e35ac2718e99048e1f8c3f08b632196386c344814119a2000465f8357083e021a028c065014a000c16c82cf00ca097400d84b700ae00cc2848b630d1218dc028813d14fa432c0ef82230fc6054c74c833880a31a5c0198b67169a013e17f831d200d0106019801b00ca000c6698d15096e010469d8e990fc6432c7088ca08083006c0018cd300ca345401b803300ae04b428482cf0d1e1a5434b82d90312207426884d51aaa09746ac805b16ce2d945b1869f0d12196431b87b70ee22d1465d928f060a09ac53e81b9233100de01980570036000c01b8cd31a56010402887090fc601a43db8cbb082a013a034c00319a612dc89b8d5a80a3000c0418cd28083000c66984b7011234ea01bc03300ae006c0328051006e010425b80691a1e349c74c87e32196384464d406980d2344427181e7193101a625b869908c61a5c23280ad00d202348af8d43010601da046c4b718d2022674c87e30107428c87640778fc644dc6a28671102501a685e8177192d0106001846308ca333476b915f18be05dc66440378066015c00d8003008233346648003025a0624257817718be00dc03483830a2901a600185a702a6336426f85a9051a335c2678cda8083015c09681890066006c03280510d2a1a5c03480770106169c0a980411a6216b414f8d288083010405684af0112133c6b884df0791022604483c3076d022623186950d2e0a7c1ec4083825a062403b84af0a2a1f8c85190cb1c22326c020833a80ef12bc687804100ee02242e080828113010403b84af02a6020e68d84df0a1501de2d381531a36137c2d4828d1a32133c68e406980ca33e400d850900ca000c0cf801b00ae04b40c484af103a00cc03280510d2a1a5c0348cfb0082020c0a090cb0fc614542d38d0900ee188436d4083803600cc0328057025a06240348cfb217a20740288239195201de02084af0d2a1a5c03b862f07fe0cf485187e30a2a169c36c40778ce21194231914e80d3000c16782d908ca17dc12380ad04ba105c12b8b5a8067015c00d803300d20e4c1c38c6702ee33ea034cd2b0716013e0448c6e80670144032801b00ae01a4027812d00ee020c0c484d11aaa02240018cd3006631bc1e080351aae38bc26f90cd0f11020e69d85090112055203bc39306f601dc634817719f901de1c6839300ee020c019817719fd020e1e08c7502ee341a03bc12d031213441c9807718e605dc682407789be0e341c9800300ee00cc62f87890fc6432c09f83b118b101de0bb80cf19fd01a6034817719f1013e096804f1a2a061c68e838703121354687404f825a02341bd838d070e013c03b808301a60624244860681a713542678d2e8107353c1e78d32809f0e1c1c6837b025a020c0c4804f09aa073c6a7404f809e1be2041c0050d361a643038d431a8213547204077811a0dec00184df00ee333c64e8789219a384203bc08d071a01dc041812d0312033c6a784d50df1033e00182db02ee2074282850905aa42d495a82d505b2450c736408d80ee020c044c1771a0101de096839306fe0e2c6ac8d3b00ee34aa041c12d18de31dc1bd838718d201dc633405780361424032800300ae066a034cd150726319202bc46308ca015c0418221011201a4863408980a2015c04184630baa17041ec408380ca000c00d8509032d017e338862f1d02106202bc16f00a1006e02b810d0322006a02dcd15048e356202ccd43048e344200dc05700a20434032801b00061a64167869505b205e402c8c7704b6048a02cc00518c2000c62f8c650d361a6416782d505b217dc123825d00b231e433b84f500be2d8c46b84ad09960e5202cc0050c6e09bc14888c501062d2a00dc057021a014403281790006006c669805b01a6016466d405b8006331c66582db05aa0b641c7838906fa01ac6668ccf07860f04265805f019e321410d8cd9052233740f7826f113501660018cc700b2332c23184650a263334265805b1dae3f0c0928cdc80b7000c6638ccb05aa0b6402f80cf0522337413788e28037015c086805100ca05e401a801b01a6016c02f81570112347c0a18cf4811300d402d805f02ae0b6416a829100060b3c12e80891a2a33ac123826f1689022627b800305b20b3c12e8089011a091c3fb41579a3a33cc25a8d7680bf0b5416c87b7051e017a046ccf3048e02b44648ce50996033a044c0350ba234746718059011a1c24044408d800a130434d86990d2a428c8658f471c2e343c0da84cb011a12b468c89510a9a256a02dc03502ae016c6888ce3066e3d820abc0351a2a356469d8ceb215e38ba02dc03500b6350c67381439c5e1cf47ce405b806a016c72f87090e0e432c70d8e2f1f2233cc6bb81258cee060a069c057021a01442e886950d2e49ca00dc10d00a21a5434b80d300ae043402880650ba21a5434b86db0ba213dc38b81790d361a6423286770a4e)) (q (ReplayFast.packedGroup 6 0x24f447092591232425c846828d12220ecc2098469214a1ac40c382070dc219fc1388f428843029c250812d003e04ac3c0871d01b601f40cd82b70dc240941da83b307563cba20bc2e124811056234847c88272444228890a882304c409590d283a30d6c0e8440d85be48b2203c3dd07c649944a54401817a41c21e8c3e507a211bc4c443d187ba0f621e7c6c5018614a21e4c44b03890d76157835c863b0a9418e4373856e0dca1e1c29d07830b8c8f186a2872b0ad434343838e06083219fc12d02620c3c99d4337a0ca19ac849405580aa073c43142c788d611ea02ac2b700a909d616f82e110e5073e02a82b700aa0ac40e7425b88d61bc210ac001212d073e447805504b604b4095810f0332042c14d812f125e073c15c877b20be23ec8be86c5131e26dc45c846f017a07e410a8e5b0421073e17081cf21fa09d483583951f6909d647d8497131d073e2508499095618b4318834b05ea40941ff82f7022a15148c880a70efa48f41da87550a6607041b58da51d9e073c7c5425b855601562508499025a007c098812b004a398402a82510212025c1c18275081a0a548ca833f05920c3c066825b10c60cdc17088b9138a235c0d182c70186386411d8e3684eb218c084807d094204b4255895511f6077c33389a707c24a3406188b9062209d21d2c99f25790e0e02a892e84eb04b4097914080ab0b1402a867d0cee14c42968e6100fa04b4095810904c20a540ef88c511c221dc41f838305ca09d4368890505fe0c6c3c0871d01b60e6617a921084eb21dc2538499025615cc1cc8faf1e02091c7bd4055858a14c4730810900a909b67c0812d02563b3c79e8f031d16018c1368245007a1fe43548fb70ce63ed202ac12d00aa19cc7c08ecf1f5a3cf47db8e8b084a431202ac12b04c21a1c0958055001a232476a8f0283bf0e940f381df1d89079e13a81e71e650e967bf81e71d990e8e174854d07be306a1cec3ed23f10e6e35b85ab08f90e66480854d11ed0e564e088d70bfe25ca1c1c8e307c223c21bfc57105e63f9a1bdc29d05710de621288ae86e714b4162436d812e493a1aec10321590d5e30d906a86ab11c49984353843e0db21a5c69505ea422219fc4a1025a12ac098828f052a0c3c33243318d2a0bd41989088867b04b40958195033614bc112433b848a383c70843398dc2429219bc637025a04c484f8103112e39fc959887086630c34112420b853a082a166c555214a0b342a1407f819e01fa197c65f04910cb62c986ce865718a4835431d82b6096216cc36f1b610b56001869b0d32065c162815f00a10a36237835b22ad0a06348846d0f3506c60d88fda84ff2ea45c182fd142a0a045d982e308d6121c378831b0c6a0f842fb877b171e473c5cc844b176209fc5d142818502474c54a42818d2a28545c182fd17524af43c187790502425c1468ba3171e0b3e22782a387c211fa150c65f0cb6014214fc2e324310a6617a9108851b0f9c1a083b70ab6322c05a81890d2a0bd47af88f7051a118420c428d87ce322c1a0846707ea0fdc028802d02460d748b3915709e60e92140cb9905060a0454a428385ea15c484380bb23b2442c1de428188d20b8431a88f7089611445d18bb1171e05e41f39265176a15d417f831d0d6d09fe82f905701de11445c7835b013611143288bb484f7194430681ef0491076622583f108f20764209426f8a8a1aba135d065212602f438d426381de417c82b425787e63a9a124c4710d8d07be2ce859700a1079e138826d1e75077e766826f1d7d0776003885a812b0254048802c83a33814753408789360aa4115849d0922021a02bc4fb214a14f402b41cf89861054719843c83730b8c8df419388d211ea0c4c34501720ee20c3c72f08f100160029016830700147d94181800a414a0bdc0050bbd05e600286a082df00143d8416b800a183a0b2c0052611058e0028f9482c3001488a4159800a4b220abc00525890556002816a82a700149414143800a4a520a0c005239104fe00291b2827b00149424125800a1e42091c0050a9104360028f4081a7001491340cf800a47ba056c005241502960029026811b00148c94089800a1562043c0052395020e00291a080f300148d34077800a46e2034c0052239019e002912280cb0014888405b800a390202cc0050e89015e002857e80a30014256402d800a00b2020c5330ba6065201bc4710ca21b1a019c06f07320da484b8446803711ac2544001806e019402b812d0002062426a80330036000c16c82cf04ba14240208689014a2d8a020c065006e015c09680010312135400182d9059e0974268881d0066118c34a869708ca18dc0208b6516c62d9c32c8771251e29f48cf8e7705d2206405e834703f22d6c8fa8b60808304b40c484d50149000602080370066015c096801b0a120194001869b08c611940008ed709c6016411c80510a061f3c052405188ca000c2318ed700a21a6434a843f17fe1a2426a863307fe387422b405980ae010400084650006118c76b805100ca00cc16782d900b218dc21f825b16b90166002805700820004232800308c63b5c028801b006604b434d869919ba140c25684af06a50146001841f0842108c66e8087195d000600280650036015c01b8033025a000c34d8699059e118c34b82d908ca12dc00084d5095a096c26e85030a22) (ReplayFast.packedGroup 6 0x466405e80ef0c6e07e41eb908d1fa23b2476f417b85a2422a0bcc7830ef21dec82d82ff08d60e6c189416f85c6078a0b5d1ed090905962f18f2882c713d433b8532803f007c2114159803e104a03fc01f00fd025600f809482af007c0f74155803e0a8202bc01f00ad054e00f827a810f007c0434005803e00120a1c01f0301050600f817a827f007c0bc413d803e05ba098c01f02d5022e00f808a825f007c0b2412d803e058a095c01f02b1049600f81568243007c0aa40cf803e054a05dc01f0285029600f8140811b007c09f4089803e04f2041c01f024901e600f80ce80ef007c0524069803e0232033c01f0111019600f808280c7007c03c4059803e01da02ac01f00d1014600f8066809f007c032403d803e1f3a016c01f00b1009600f8050804300b400fc01f095604ac0908025025e042c1588021067e3ed47458f031d9e3eb4205803d0949008609782b7021e042c0128121003e01542508499025a04ac01080bb0a660dac7458f031e7a3b3c7d68da5007a018c8a3804f0e8e3e5a097c12d0256007c0ca8109004a0484136801f00aa0f2c01281b511ad048600f812d02564cd41624025803e0154178801f00aa04bc09881212112081434b8e6d004a1b7a090c01f025601547f3812d05ee048408782b7033217141bf86e28243151400f84a1093204b40958197032a171408482510cee0a540ef88f1107e008409041b5803e04ac7c081f71d15048647083131201013e00f8055036a04ac6d28f031c6a3e2a012c373003f007c110801f009e077401288671376087449b88931c7e0f9483380b1159202f4234877b0f0625dc82f905b0ef2415c23f812113960cc48cc8425132d0486096812f062249b2012c0251082009449381dd003e087421f8878804b077400f81e9009e129c2508499095604c409086970622043401281130ae6121c1ee83ba865b0f94243412185c611ac17e833d05c60c6c3bd905b08d60a7c37884b90242078c35b90070a6e16ac27385e3106a1f520eec1dd0942013c36f8697093212ac00f831110b601cc46789ad123e0b8c37184a7243a009490f832d11e20a7417c8253203e25a42fb906b0296260219ec86b004e26f212ec0c30af1007e8e9801e804b0bc4844401f8956126425384a108aa013c012801f04ba24dc43c88a1060e030c23581a30d8a1cd482f875f0f8a07d423e857507ba0cf415b892e84bb013c012801f1c7e097492088bc84bb0094235804f1c7e089400f84ab0932129c250845504ba0bf424386350abe0c6c1f088c10ef6229c82f905b051a415c1bc919884bb013c01291db003f12ac24c84a70942115400f8867108211ac24382fd0de20f7412e85f7109a106c83591cf08c20da41ea402590b608942558499094e128422a88b300e6157c012433d8942007c79780970679079682d905f03ca046a21fc3e500910d2e2ba926484bb0b8c18d877d20d204c4095846d1fc61bc441e88630bee0acc176825c862711ac14f404f809e10fa0f5d05f20b6480c0f2cfb12331013e010834b10820adc0f2883d05be216c17b812d06361dec82f905b20ae047407780bd062620fc0a5829d10aa07ac10e8311106e21ac027828d0c6e0f4442391771da50c4e0968295065a18dc803886a83d7008441d884103ca20f416f82f7025a20fc18982290da234840f58f44887f008443143bf87e611bc1b183be85ab0adc110852d07e611bc21f849705aa119a21fc43f0ce241aa21fc3f308de10fc34d8466887f10fc1108372887f0fcc237843f06c614b40b582b70d1106762968221008f06740238196895f08c486044ada12e2072254c7ed1009129606f8e3a84671934119829289370fd423344978a4e4b72244c4711ca50036343800d0d19121617a86b081f309c407c448385fa118e0fd92bc88b30ad490244238daa3a7415786530b0a162c0b5868684ef0b7c13b437d85be108a0b0c30d02c10566154815886df0df41b7433f899214320f2c2ef03c90cb6329833e859b1b4c16642c186220cb2121c2ef0909073626481cc81a70b4c06941bb85ca090a054c1bb015109a63c1826883e70b040f9445786023b0221ec41f1e3d09de14e827688470be48404161a5ae05820acc30d02b1108617d8f2485b707fc8f442bb85764ba2091c4a10245075e15a81d6827b0c3c09e40d385b6034a209c471035606c4150441188de07e2206c6d122a5101e369923c87a3186c17a86af083a0d4e1da835886633aac10a427583521dba05dc2f30175081634a933c84070c4416e41e5826204ac82641cf845206da0a5c2fd229645f2066c29d0452052a05dc5691fcd00a61798352804b233c48f840d1365008601082f3025e04ac2b880bb03c9008601481cf004a0d64089923d0696007c2e0802104060332010c56707d20edc91e86d70942126400f84ab1e5e0f5c1ce84470042006600c807280530d641a58113003e00a40e78331044a0814101831104ea06440c783d10766423491843d1a14a1ac433e86e084eb0d2c1128311040a0cc417b80a7094e128424c84ab04ea221448f921d13660d3c47892bd056e49643c08f2313021c7403e840701b509d61a582250622080c102833105ee09d4493888d04fe26f495e925907a2108213ac34b044a0c44101820506620bdc1f2842108260c6c15c827505361042209c695025a))) (q (q (ReplayFast.packedGroup 6 0x215c225884e8497246c225891281f311ac34880d906520c9c20f837301f207fc489845106160dfc48689310f360cfc07787311cfa0ad408886c520ca025445180bd202107fe23582c481f311ac348801100160ca4193884f10860c2c1bf824b05c607fc3cd88111052435c07c900686e70fcc23786b308d61a44194832706161e6c41487310d6a18dc22180ef06e50cfe235869106520c9c3cf88191fc60b1446341ff86520c9c3cd833e81c3192c1d08343011903661bc80e103fe0364349891b094211a4198891286f307fc07080d905fe0e941bc885712ca474c44182e106361e0c3bc847f09da0f741f0898b03ba251a1bcc331109e474c43f82e106f10e9634984b286f30bfc18d877b0f06416c3bc86b708fe15d41ee83e124ca250a0ffc0e101b2260c1bc81ff05360e944d486d700aa195493d43a59342217403988d103fe0a6c3598921069e0a7492a88f3116a040c32c90ee86f31acc4d783790749103e0fb88d086f3248417182ff06f202f4361906486f30b8c17f898306f2380a1e5c7f50c8d0de617f905b0d6e15d491541ff924207fc4d7837905c61dec837905f0aea419405e922b0d660e96253885c83ff07fc197c695212d07fe490896b049607fc4d7424b86520c9c1bc82810ef907fe490885d0646092c7dd81ff06b1092e42e807311a22484191835903fe3a5419791611e1a092c80086a72092001a197d025090a19fc4d441ff80e6234416f82f5076a12141d8910b069641ba0e5c3b50909038607081cb135107de039885c839703840fb81ff1386271c49881cb12ea0cbc4dc86d3204a15542b08412865f0bf423484a1057e009c43241cba0d624c419789b908e218a4309862511b2055c44488fd053a072c432432f8da6409487e8555005a0af62c5832e85431a5424441ff81b203844c841f7879626a20a9c6cb0d9e164437140e181b203840a981f712720f2c49041f783fe266432889af03ee25e423484a1057e18d20ffc1ff079621720ffc3cb130601cc46886970542425c4b5415381b203844e683cb1369038607086d10dae0af44cd89bf0d2a054c84b897a82a726d417e846909420afc013886c81c30bd41918329204a43f48a985f702a626d44bd84690ace103c4df80e10f8e26d4276886c82a743f42fb82f522a60c8c194815303fe260c4b28469081e1dfc3d38383110507fe87e81ff2049054e87e9025099e054c48d42bd8da224fa0ffc4cf02a505362c5803681b30e940a683cb0846474c0a688691272225417082bd1206036434b8473092e119c1fb81fe892f1a5c49c84730936490445f87e9236a1984100c05122d107fe49c80b903fe490445f41ff88e6168c04191012369036615e890323a6225449c82e105fa2734920831b138622fc3bd8783055e0c3406c877903ca37e423f81ff0402059c11883dd20223cd424b4423829a0f2c4bc8869057a240c23484a50c6e108c34989cd0ca6270a252c46909661a4c4e6847b0f8a417c36287e9117d0f2e19383290d2211ac3cd87c7058d053642e89af029a25ac15084a4829b26bc20f8329064a474c490888705c60bf492092bd00e622d43bd88d120be1ea424f811b023a10b447980ef017a18dc3f484a707d216540ee814d1d910a86348832306520c9c23685ff05410e961d2885d12420f2c4da82ff13520f44141888705c249649208ac911e622d423bc77b08770abc217c15b03c90f2e42e82f5080e001c36889a8874b0e9442183cb12260f4449843cb88d20f2c49f8931085e0ddc494442f87ca11dc24c87c4879711a417a83230652101c49483e508ee1f1c070840f0bee43f43688930874b0e9421784b508760bd4191832912de26fc234819309621f1c36880e1079643f225ac693087612cc4b7443b85ea0c8c194904925621b5c2fb897508d210ec23d442f874a474c1e8842f05fe219444889b905c24af4920877b0f060fa445d877903ba0a8c0c0442f874a0bd41e884b0874b0bd41948325074a0f4408a80a710ca0f940e5847f05361f143e587a90e3a10bc92880da874b0e9417e8323065212d44368865109e1b44234819321fa1f1c2fb8e62896b0ca4192832707ca072c23f87c50fa21ea4381842d085e0c6c0778271057e0b7c3cf846912ea239c4bd835111990e9617f83a507ca21941e88283109e20e423482e11bfd0e9617f83a505060bfc349847f0fa21c0c95e887f096711a425043a5a3a60f441d288908963271c20389b889571f4c45a44a78dbe001a252c07311a1111e0378f93088d128619483271f05126619483270d261e7a211c329064a108a24bc0210692106222fc37f08ab10948cc442383de1eaa209c1551c3d0f2e2fb840e87371a942a291f887071c0c564437f86520c9c22f873902350de6171912c86e7480c08d82fd127d0da63288ea686cf109486e433f85fa123424588290e621df48cc811b218644b219ec66308890b163488329064e0e0c22f42bd86520c9407b842f0f5a1ce48be42a18f4a1e8213dc473057909b62fb855084a301cc529421d85ea3d7c14c869508ce126c09281b107ee0094041901107b60d9c01042158ad21b4c81241f787e63a9c10a41ef864e0ca43cd41df861a439a0eec34108320e741dc83f707ea014405a80950a3106d629583ed075506665ba8c210bfe312a0c0d05b20be16541f490652406) (ReplayFast.packedGroup 6 0xc7e5ed8b2b1886490418f82e10ad62b12192d05b233218dc82f920301de0a540b38df904620e92191c039087e29b218fcb2b24aa30ea16ac2ff063e42c2063d1d3018d0afe2ff825a818f0afc52580c705aa1b4452442d5818e0b5475089f285ab0afc52590250a8a287c4ee839908410afe52289dd143e0bf4063846b1eda291c15f86d514910afe15f89f31d42031a15fca1f05fa27742358f6d148e0bf406387d302cb1dec82f91850abd031e8e98a4d018e27cc4ee81a3143e0b841858693257a1dec0be82a520be480c82d86b70d6a139c2f3857d2162291c0b28a4b06ee29220b2c00b257a1df48348853148a12ec251831302ca153c3dd42a586161a4c82f905b04e605f20d2c22b054a483a063ca45149a0afc50f82d514960c8c19286e123a6002c1858a01143e0b7c18d877b20b61e0435a905f240603bc83280bd0d6e15d416a8a4b06460c94523857709ce18dc02e81e90d26214c4ee92ef142208a4078863b02fa0f440d28a39018e11a438a81e31f7e10d42d585ad0c0204dc19a84c4864b1b5c52443238616280416f831b0ef6416c35b857520be419405e87830ef2291417a82df1492454c0968a3908d2064c22881e3145a0f7493e42d59402287c0f48853148a05e6005830b05be0c6c3bd905b0d6e1ad4273825b062605e42fd85fd1d850afe52282bf23e6277215fca4d057e292c50f830b257a1df43aa8a4905da0ad47c68545078a471408a42bf857e291c50f82cd82f2083215fc00b08d607a418588530b4e287c14f86f1041a12e43bd905b0d6a1adc2f18f3e80230c3c33180108507132c0ab428181a6086a125c61d05de097a0ffc02d0d5507de15a86230a5a1a320f7c5f704bd06d61fc85f482a7161416640d98ade1ac2066c35b07ce498a01dc6e3000d00462398152801700ec4d4803b01b206d44b5800b135e1a442368011130603340ff89b4819b033401d81b512d60364008898312420c9c194800b135e11b4348879f103211344a68323064a3f8c83188d10bee102c15a868d1d2e0e5c75240cd807606d44b58921064e0ca400589af08da1a443cf88190daa3a1c4d0854d23a6221a008c03b036a25ac00589af08da00444da849910323f8c2074011802200ec0da896b001626bc36a8921019a23447f188230e06462425540cd807607da008c03b002226d487a800710b9004601d81b512d6002c4d7846d06520c9c24c8281103220a449082e31fc61a8c8cc88d10bee18dc1ca400b80760ddc0da896b01b21234008800b0916217400386d1136a248418580730506234444392bd0ef61df482f905b09321d8c9019199080a100c21280cd0e1906d601d885d00e6234449082fd07a226bc0dc877b20be046c08e86c501de02f445a81b511e6127c4c190f305aa129a0dad011055e0444049c09303c2023c01040f987ce47e2038c341036900ee06c80f9049601c401d82bf0d2607bc1b9837f08d2112c24b83e506ee262a1bfc37306ee25bc4b2891305fe496492a88e711560a0c157887f06974af4217877a83df036407c824b00e20afc0f784690d2a244c17f846f0506119c43f83fb257a1dec211809a83df01c434981ef10521cc43e3909320ca11f4162c575017a0f7484642bf92f211a4228844b12ba270c4cc82bf07ba1a4c24b42bf8d260ca4193835b0a6a240c182879d013f0d2c35b403b9086092c06c803b058a213c228835b109100ee038824b01b20b1417f8693109e11a41bf81ef01de20a401d844480e3092c07c80d9013e01c44bd8451089625844e3899b06b614d4483897b08d224fc43682f9094a0ddc4df802708fa0afc24444a587ca0ddc4df407181b203e41258071013d1286368803709fa0bd4368812c892f11f4244c1ef0f8d072e17a910b03960d6223ac10108250de6048841280e30bd434a8473027e0dcc23383f907f6117c1bc83e700e2499402b844486f311cc09f837308be1a5423383fb05ea24c417e8359014e02e41d28e0d0202111432f805700ca0f4c08c910b07ba020c1bc83cf08d222aa22fc69508ce0fec211c36508270d641d2c0b5017200821bcc32306520c941938d250f361cc408e80bd0232015c8a8837e80af1aec02b433f82aa0e9c198c4c9098e121204fc9cd12f21144225895d13860da44cc407187ce0a340c4926500e200840ab809f1dc1092e07c80d904960cc41e889cd0d2e0cfc84b8998867f24e419f886923a62254170844f12ba399446d9241093e22fc8da8902867f43d40ee8999089e2572198c24b01f203641e886b30d260c8c1988999089e25740ff8475068207741f386df1ff1092e07c89c301b203e4197824b0d661a4c1918991089e255c0ff847503ba0d048e783e701323fe2125c24b13862644432844f12ae0d6405382f504aa12c423083e5079e087445d424b93860a844e340f981f211ac34880d906520c9c125879f0f8a0de423e884307c20f9419f43798d2211ac19383290f3e1dec0dc424b88d61a4419483270f3e1dec1bc81b904950de6348846b064e0ca43cf877b06f206e442143798d2211ac0f78731064e0ca43cf877b0d8a06e449f88a321e624c21b4c65106d20d6c1f3926507f21114084924d0686055a1b9c991089625d219fc90d125207761f681dc81f3036407c846b0d2207fe19483270f3620a4185845e81f303e40ff891a858b)) (q (ReplayFast.packedGroup 6 0xb7c3e287d11502417c381861d02360ae412f827115210a5e5ee8aa117b2245c1f283d1179211a423e87c50f8e417c82d87550ec60c2c103811b023a424c02e80bd017e15d42bb9011036209bc5a78359014e0a5c1398b7f061a0abc1924273a0b6424c273863b01e209cc24480e709310a5e2a58137038109ce172905b2126139c82f863b21ca09cc078824d026b04d409b839c84df4a2c30e82b51f1a0d648d29229030615b41d9822f0246395a0b5c5090cfa05aa076c61d056a3e3490a83588133069c00c80c70132474c112829701320f9407686e1204a3e8c1d9835881db0f9417a826f01da0f4423482e124822c62137c323004e11f416f87c50fa2417c38182b905361b145968ae321ca48141158af283d30b6c10d41a78032031c0d383e5027e30e20d3c26f0b461fa423980c7034e006417a869505fa0874233848d003a045405381e903b7076c1ec42a582b63c72137d1d3034e006409f826e852f2b0420b8b2684df0064063826f050f0b849208b2884df29b41cc83ce83d302f438c41a78032031c0d38bd883b70f6c1f3918c834f0bd4368840d179211a423e87c520be1b147508b0082eb055c8b340ed958e03b453684691cf609bc559416587ee095204ccbd717ba0f9458083091cf611a42a28bc9204a0264242413982ba023c9994067850e17c475a40358a5a1b548bd8e1f0b22192403385d8803300d48e98ac5018e2f6c0b2817518860c7c61f82ff257a1dec82f9065017a416c35b857507d20f5c0fc80bf20ae017407781e90efa401c27387550b4e0b844ca8177174a03c431d82a50032069c2c087f1091610d405581390382151419a4177861a0abc0f28233064a16fc1dd401985fe4af43bd905f20ca02f482d86b70aea0fa41eb80bf20ae01743be900709ce1d542d382e1132a03c431d82a5034e16043f8848b086a02ac09c81c10a8a12e41db837d16de00648c08097088d05d601a91d306fe2b120b2c03523a62b145ed82e1186a031c61d83e502ca310c36f82ff05aa4af4595877b20be415c0778c3f006a2f6c8e98ac505fe4af43c0871d052e00d48e98ac517b60b8417f92bd0ef6031c08a82c902ea0dcc5d24175a0be419405e90e5054a0684940930302ee05d40ed4297818e0a0605380db00fa44920b2cac517b6105c59582e11592419c3bd80bd20be415c2d187e91d4211cc1ed80ef07b21b8c1f38679052e0442089c469016101361a4841c806b031c0b28035009a0bf40398b6d0226129c61b820d0ef61df482f905b20d2419435b8fe3017a15d460a83e907ae077413bc81d04420cda089c07316da0bf4171831b0efa41a47f18c15022647ac61941138fd218dc75085a3062201cc5b686e3236a192432786711742106c20e827707ee0d241a3815101060a02026c46b02ca07a4063803505c6100c17e87250626096c18d83dd07c21dec3be90690982087c82d85f70a8a0b8c23582fd004e07a48b48113009a099c12f8397200e1adc2f1853709ce0f2c2c04397980247e4261404d8b2a07a402686dd066b08842ee404da2d202d41db804d20be17dc171846b05fa009c25b811d017a3cd420d833509860e5c09382a511d5130e5b885ff1839130617e83130a8a0b8c235872507ba009c61e8987072e446456044238daa4a92201c03502ca0bf4171831b0ef6417c24383dd023a02f4194c5a308050c9e2918221012644aa0b2c03502ca2c948ed80c686470bfc2114165806a031c17183230b4e0bf418d877b20be15ac0b282e30d8a0c9c19488ad072d12de15a8261234a060c26c822f011e14b404680190bad059617182fd02ca0c6a191c035018e0b8c8e9832324822c9a25ac81f0fbd123634b87e908e641dc23344778dfa12321cec47709190cd65598fe3150100d65ec8bd5006a031c19a821f03d2245c2d38aa108d647ac5ee82890b2a0f845de83dd05d212d45a78189073a206482f9065240602f4077901107ae3cd41af802101ca0b4416b8221042d12d655082e908d60ad425a85f70d462064410905f0ef211f41f08bbd23d62f7490180ef1f9d12d61768115016a4a2c91491a503060b4416b83e90b2a020c1eb821b06be207219acbd5018e2f5c21f91d3154100d60638b0117aa1b1482f87c50e6a1d7c38e873120d21d5406183070d220cd455082e9034607d40f886ef09d60ba423589170d461a9423e84b90bca15142a383dd07c212241dd870f014e06f406a80351f390cd62b583348967088c99b44b18e0a1b1219ac0c7066a2f52255c3e30b6912a62c087f3091d129634c8dfc87fb00741fe400b80161bb2009c00b0025126600586f6892f002c372400f8016003a247c00b0f71123600587bc8917002c7df44898016123a23bc00b0de510d60058434889b17bc01183fc862b3cd41fb8082837741a434881bb1c4509d617182fb062a1df4348854d034606ec80f421f843e09d2211c2fb16590e763528fe30a8a0e745e4430997ba2c041848bd6881f14b439140ed958e29b40768ac0880711cc1ec4397801611ac17e820d053e1bc43bd84b90a8e416c80390930bc6139c3ea43958aa612a4304428980160ba4185846b08fa0a243e287c720b641a48cc85510d4a178c27384b90a8e1f521bfc2fd02ca4af21b9cbdb05fa2b1423b92bc866b2c0401c8bd686532cb49208bdc864f2b1c536922f1541) (q (ReplayFast.packedGroup 6 0x142659e8b370656474c5838b1f13ee29cc234850787ca0b840584505959229ca281c3e101c22b7a280cb09159229d20cbc19715d913fe07b808489e727ec53b8b3b087e2d02272c46b08d22c82266c2e104f311a431a419795922992023c197008e09e2260c6d30f0d12f60a484bc89732f642278bc288f30f8423c4435a12e42e4000441987d2425c0288434811b0bbc20c40518b1a126c0468051068e0eda254c45109c9122e17092aa8133026495844198c5241e43c3440d95721144557439585fe11ac251844b072905be23586f1062608340b785f709721dec1f0905b0d6e401c29b863709ce178c2c091bb0fe2229424541d7856a188c0eb825f0d1a1a1c1178f64872b0b8c18d86f106261dec82d84b921ba1adc31c839488070b8c26643c189fa15d4749439f85f20b8c2358f73201e0f0483784b90ef614dc82d90070bc618fc254438186ca0e92054c2e5060e02a2127c0f70c8220aa11fc229060236243b2423b84520b943be823b0ec6093a11dc6910ef61df40be90691db506fe1738691267d04ee07d93188153068c2a68691037e08ec054813a837f1a44828823f25aa06fa169c2d306730ce4201838886730e041c6838f1b6d0b4e2ab8dca85934cac20c428f83323fa20ffc2d305ae0aac147400b8eea002a0a9c5670da6054c20381ff0592162c36484f50bad09660ab83d8836b06c429e859a82d30bbc7c68338809f0a9c115920d05de0c44313804e80f31b4497d840d0c364bcc16582c9073e156c03b80250d9213cc342404f8c2a01e40908259036205a4027407980ae06c403c40898d5a4294267808882b30c4423884c10d9e167c2cc8143009e15b40da815889830bd432d865f00ae05640d8856d0285012e17a903900950af636982bd098113f6187932e89f706648744129a5e22b22093c127025205f227cc4f9094104be329812e89c71a4c271919e8417190410544b7817a49821c4cff720560e246e641e383520c340f142d99f96082416c44919b423e241c48fa484070bc4101407f8da6054c25b84910b1601fa136d06904d905862ca816089a306bc26844f185c20b7c54544ef8bee38e215dc2bb1b110f361e68b8489d714b434544e587be11fa271c3ef0f3d138617082df13a50efe1df813089bb08842c792ca89af056c0cd44d1861a390a266c2e115b5132e416809e898f0d6c111c46f220900b62c3802c83b711840ed41e78c6e079a09cc221027100d61118034898b112c0c941f78daa07da23ac0fd08e9126e34c849a878b0ad41e24015848a00520a6c6d502990c76186831c810f0c3404340a98d2202a2134c2e104d1076623481d889870b8431a44c18da6054c25b44bf90521cc4135444986161122016c58d005911261ad846f20be416c08e811b017a03bc8d88e050aea48fc22444b785de013c356402d805a16e424244b38e0644ea009d0a7002505be235816e829f49e431080248097053c0258358808b01141ac432f88de0cbc71e44899c0e1282223c447091105c60b88110895f1a6c84b44a1866214ca123c2471d190e76237839c89131a5c25f446588e22222082c105095d111e23285f305b910d69328000881f148c259440387260e1c6d943cb88a2304a1d4c6c516110e9e3628b04873b49fc04142b38566103a1ccc4f708890e5e046916686ff16440664159824205621bec3e907a503861f4846f06b614ac07080cc86e7417c82d8349a0ca26c484942f387a63b840ab40d985e6186406c43378c320092101c6970352080a048c09122510a0e1ad9265249a0a0c1d440b785e202da19acb5517da17fc5e74325854e199a191c2ff0f8a1e143e8431f812a0442184c6890d0e14ac36f42db943a289c7f189fc8573281c7f18a3e852f445c740906a850f466c7f1428188d611a452042738a3a1494012427187ca0f3a051c119014509be1b2844484833f8c0dcc8230e0606e211ac3f91d4d08c687282b8834f04040d3420785c6009a05bc115016702cc05b41e3846208120d3c0fd0041057e1ad83a6826f1944250844481cb0954230821c817708840af82b7032d02662f580ba8033006404c813723a6069c0f18567090a0fa41db84d522d2166c1bb859507d20bfc56192bd0ef6417c82d906520ae02f407783d704ee0f5c79a927d06be00941d285ed01c9078e17a840706ee31020d3c0c7026e474c04c801906ee0a1c5614137813200641bb8bd8822709046c4409981322f54063807316da0b7c618897f0032044c1a78c3705fe0c6c3bd905f20b6069c83292032126466405e80bf018203bc2ba85770c6e474c55f83d1182a04dc9778ba0826f0b7c17f831b0ef6416c8cc905f24061df43b182730c0204dc1be40b7816e00820d3cc37018e30c492a8b248227006404c80c7000e1b446194099822630e408981a7187a2f5c17f91d315824af43c1877901321dec82f8019023a02f4808811b01de416c35b857503620f441378c1708d2064c5b9845107ba2ff40c483d71e6a49f435c835f06b20e940728235004a0cc430c856d09b5044e06391d3013200640d383e5052e044c370902518822b0c5b98469183208741ac8461076a1062089c0c70032069c04c91d3052e0f9417e83d10226078c2348ab3257a1dec3c0905f0e3a046c077828106b1044e5638c1d05c2044a0f1c2fd05ea2dcc0f1820708fa) (ReplayFast.packedGroup 6 0xad493c86510eda167c2cc8121029e3aa4344409f94b628c41f3830b013d125e6bf84c717dd123e0708bc6865b49e4328876d0d82048218ec22b063a0cb48ca447788ee2b0a23cc1dd097111de2258ab888830c5412a4437850218d2218cad7083304a45db440b884e2a620d6cb7d171211a41e681ac87ab11a461543cb88d611a417d43b1a0ba112c92c8b9a873f02848c3437184420dc21cbce2d142d0dbe35685c90d610d8e106839f21ca1dea04ec47b0f8a417c3e3830b102a460c83292030b9614dc27386390852123c7c1809d0ee90cb60778430810b03dc1f0808485b30f941ef8a3484230f7426542099f960b64104836f0e2504ae308810c814b3e84095405b89ba0bb41958211042e162402d862b01490cae16b84bd01a5050e17785672562189c30a80630362176c28d814285f730bc92c8b9c83f70bec89d836703f50c9683484be857b0f2c61742358cb608d2100c3e908de0df48b383630401069e0d184b509010246381913b13c500fe00c803f057a00fc050809081bb30b42288c10812339f41f4846f05da4a2c08a80b5074a459c0d383650b1a0f54220809101ba0fe419242bd81c200041f4846f05da49fc15a8091022a10e41d280dd07a900de36a803684df11bc20c403f803200fc06fc2ed1cfa0ad406f820f822a0a3406e83a481d311ac2348c2681bf0ad473e800108de0bb40488467022a10dc1d280cf811e0442048ce7d05da4a2c08a80b5074a069c137405387ca12c201fc24323a6089417680191cfa4a2c08a80b5074a069c06784350dc63b3c745805323a600fc15e8a25050222dc31a80911c1900fe06f80a7060e0f3c7d18281076245ac7c580c5007e03a43908861092d033e1768115014e474c195820f057a289419689db147a0b8421083df05aa15145158a43019a033c242432d860e474c23483971bfe0b844f083df06590e5e94582ed022a02d40d38e7d224e0de4894432da3a637fc4d182e1017a0a344ec42bd8d8a0f9482f877b17ce2b24568420f86560bb408a80a7060e474c1e7820f057a0cb42348a3e865b1c9417089e2857b11c41958e7d05da04541d28307143a11a48b5845f017a08641ea80cf07661212107c6e1041e05a2121d1d300fe2b7403f8a63057a2bac03f82fd08d63db4573824315c606cc570807f03ba27a456f83e1090d090e03f82fd08d63db4573824313d201fc2818486857b01fc531824313d20b8403f82fd06ee0f44573850b15c1090e03f8ae8832f114423c416f87ca13fa03fd1d300fd053615e89f080ff065c03f816f056a11ac0a6832d05fa188c121911b05d613648c091af09360fa41cb42438d3a1b7c8e3800d14d23db458841b385c611ac057416f80fe065c0a68243065a0bf4171846b056a06cc0b780af003106ce591847713e105be12185a7065a0bf415a840b036605bc4e844778b4e05ba0d9c41f00ba114415a85a705fa05bc07089ee80bb0bf4171846b058e268c0e2801b036620543e3832300ba153c834800f0bf238e2205c51108a2038458b4243865a0bf423582430d3a1b7c17e84f3044a128c12d840b1d150cb634e8a671616209c44f89ed087e2c1414483e115fa038400c81e71cca2bfa0f3c46b06161a4422583f10036460c8838f830a9e151c31c863d017e11da0a6c14d03ce4604175862302920bf4171848706360f743bd905f083604741fa80bd04b10a7e36a865309d5090e5358f6d1639079e0a6846b056a079c36a80370032090c225844f161a06e427792a484870bf40e280ef01ee0d4426641e7829a0bf4171846b090e0c6c14f825b07ba1dec2a285f720be415c0778351048600644f581e7057b009c58e4243856a1944222868907760edc27487ea829b299c0a68aff03ee2c1421f89ec829b299c23589ed087e2c1436a8037003213143e287c720be41a4176917d0aa207bc5764037856a05348ba80370b0a053a0f3c44b098a07143e880f70a25065e8e9807f032e46f400c885907a22be48be905f0ef614020cbc07f032e074c5848a7505c20bf42728b211bfe114457d80e11629065e11282ed056a065c5908aff0a4227c458e861d06b24a84125877b07ca1ac41d98b2315e243947ba4197844a0ad4234819714ea299c4e88a712542092c1f28a7714ca388492c80850c6e079c00c80ef0b65065e2348225056a090c30e83c506b24a8412584850266029c2a283b503821d4c3ac87550ef21df423d8197226a0c0c87292bd1615090e58489f90a0e2ce203fc07f04862c1c15e8b1f13ee121c1f081dd16250af6213846b089611445948b130a0a0dfc59f424380fe2c1c59b832d13ed01fe284807f167a0af4594844b163e13041218b3f24b22bda15ecb07057a0cac58f8b3f08d211445898505a3a614145398b730ef602361ee844880ff142428a8b3d160e2ca403f84690a3a023458f407f85fa169c4d181c501ee2bdc03f8243167e2c7c3499183102a0fc431e8f83013a149629d85810ee61fc2290cac914d5147617784068a33130404645158a12145458491d314ea0b8431a846f0832139228ac32b160e2c7c234847b0fa21c0c282d1d30a09133653284cd15e1144653b84cd164514262848511167a0064227844b1626491c58f4511966e144458345138e06065a288c9f709da1f448f987030a09143e276850d8dd62b22285c469004d))))) (q (q (q (ReplayFast.packedGroup 6 0x244225804f084202845be404f883e130425e402b8472000c01f804f089e033c015841f00fe46bc0538143028e069c0ae91db146606b60ee8a5682bb11e426c414797da105c52e414395ae2a9c8ed89e2809f033c11c802b000600fc03f804f08d60bb48d780a70252050c1538f570266022c51383cf07c20f945e281dd17d1050e20c8bec825327945549241079e0f841f2908303ba2b4a067c02b235e029c8fe8545000601fc0678421144a0f3c92383e11785033e01591af014e000c03f89e3079e14640a34091860e071c23d81c50f8e03dc3aa8a0d206a2752015c02b0472000c01f841f00fe016c0278fc5089626948ed8c2a80b713ac86c84170501013e001807f08f6071c3e88091144900ae11c8003007e107c03f802b08ee3f1420b89a480570bbc11c8003007e01fc01582a7009e11a402d83591eae029c0998bcf011744ec3ab848a80b7132c027c00300fe11ec0e387d10e06013c89d8a24809f08e4001803f009e01fa015c02b08d22ae402d8a0f082e2df202dc129179d00ae18381c508f6071c01580f70fa212cc506404f883e11dc0e389e280570c1c20f8477002f071c0e280f713a900165ed80f7170d000e0158003056a188c1758265244a05248d792bf24520012001c08b00560ac40278003019e00640ae801700b611ac218405b85fa11ec227805b08c603bc7e7843c80b70774557401782ba0bf406780190056000c176804f04420ac404587c50f8e1f4482f90690e0645f408e80bd09ba050c1b88669002e016c16891a50bee38e45648a9882bb033c015804f011605740c1846b17d9060e23c847a82bb033c00c80030f8a417c8be8b84809f022c0158003009e05740c180cf003206b42358418835b0b8417e84c308fa113c1ee81ad1eda30240dc839a835b29740138c508307022c0278183034b11ac56b4183828e11f20aec4d902b32aa44eb8aa508d60632027c7c50fa21c0c0278ac90f8a013c04580cf00320e7c0ae404fa0be000c0458aa705fa033c00c917d04fe2a644ea846b040d000e17682b1009e000c7ab414795a20f944f141438656185c912408b805618a41588265232e098491282d1045e08b40a48087824a020c889404f85620bb411581e109a2403492480208057013c01580cf0032021c0e980a5011611ac234832d21b1022e0278087014a074c15a80cf003200ac1768221027214b404591eb01be045405a81830bee130c22586bd05f5037e0508b8716fa237c5068b8905d2079a050c30324b203dc1e48bd2810f013c050846b08d2021c61540a1809e028401580cf01be0b84162863481bf013c0678019134a11ec3e2905f0f5245f405089a5056206b40d2831d17a5022e0a3931a8057013c2d382390116037c00c8143014a00ac05082fd09d6056454c83951535056692c80f7097a0712015c04f01be022c27580a10055053e1f5926481bf037c0a1c08b154e0e7c275820f15b211ec0d28ad705c60c8c54b408b809e021e11083e90285013e02780a502b2021c0458019029e0a942358469065b04a45ce42a585fa130c225816f025209fa0b7c2e11eda009c520414f809e022c04380a502b200640a782fd09d605bc225832d1576081c55b416f85fa071407b840a829f053c1e582fd0986112c17d8f6d04fe4964614414f85fa13ac0a780d6814b0bb4115830d014a097a0a7d2590982102a06bc40313ce009c56a4087809e022c86c82ed054a053c00c80870256035c2258e4f179a10fc50e40d7a422035a095caa513ae05bc546408786221a5c15a82ed0456021c12f92c102550a96027808b21b2056400c802b21b20574262847d179a0f9450e415d8f8a1f1c82f906922fa131c0d28b87141a10fc13f402b80322aac25a830b230649640e2863700562a320acc0df009d022e15a83590c3a0f149028f8d09d248a491284d3000b08bc1688125010649a4002404f82ba0e7c045815d009e056400c844b089e2fe41f38432811705741cf808b07e20ec40ae804f0032130c2348129141e143c13f408b87e20bf41d8815d011613ac0e280ef00320ac407b82a5152d022e1f883b102ba013c26589a3017a168c23987e9092a124c04583da87e313bc1d8815d06b2029c00c804f01ae11a45e740d788f61f1482f917d0f961c743d48a0d04fe2df41f283f101ae02f42d184730fd218dc216834d07b50ec61d884ef873e05721d8c15902bb057406782c5858a00640d283b0819f0bb473e82b1022a0e9408080ce89b32f9c5f6843f1449133604b83b388ea0442162c20f01ba0ac404b811117de03bc241420f85da11dc2068e7d0562083a0aec2c502ba006426683b30986069492c84691735133600c8bef034a49640d642c582ba006456c81a524b22a5a0aec4cd02ba136416284c308d611a461744d9a1b211ec3e3906917da12045f344c797d612045f8415d899a05741d982c595921dec3c1905f20b61de48329093058a11fa1d9c4c308d2290c2878c2882bb1b840b482b106b239f45f781a5098e11a45e68a1d16fa11d41d283b307ca05748a244cd899a136455344eb88d611a455d44d9884e2b5a266cad9098e132e2348ab8898f11ec3e2846f08be088a260c44b24b22a3a25ecabd08962b1a25aca9f08962a82258cd81155500ae077802a84e709cc344432d93b6278c2258451056a031c19689d8829f) (ReplayFast.packedGroup 6 0x3c146846f181a07e458b400f85fa0c4c2a782e115921dec348812704b610fc82f811d0182415c82d9241200e1adc1b185e3001d00060128019086a009400c82fd00a62b243bd905f023a02f482d82e12482069c000846f08220d245a04001804a006417e805315921dec82f811d017a1e0c3bc81a7051a00040748c27032e302a000c02500320bf40298ac90ef6417c08e80bd051a0004237927f018202fc82b87830ef21df43b1905b05c249040d3800309da009c15e845d08d2139480386b70136049c02d8b6b202218fc31d857706ca08a414e80f1026a0084126802f002603aa012c2fd00a62b243bd905f023a02f482b87830ef21df483482e12482069c012805d08d61c9c12d842707ba0f842fb83670736107420d8001162e0d1c09e405da0be45f417e811d017a415c077905b00ba13b423f83dd07c201b40ee8c1317260abc04f406d98aa2ce421d827e80bb45f4227809118262ee45a08165055e404418f402580a62b243c18779098a1dec82f917d05fa047405e905701de0b8492081a700b610fc393842706260f741f083670a8a2fec5cf8b2318520edc2cd82af061a16541a1823324fa009202dcb21173a10ec617405380a61a5c02e84711ca6014c02e82fd0006069c02d846b1eda43d40018a05057e28f202ec2fd0006069c029805b08d63db400c81b300da017436a81dd08e6041c1f4855f0b22387c1e98075231902be82f877b06f501760018053034e016c17e846b1eda00640d9806d02920172036ca3d13fe1b5424f91e5141d016e504805b0032194487a8ac900da1dec094828080db0bf41708ac914b21dec82f80b1023a0f7416c80bd03a1016e02d8ac90ef6417c24f9057143203bc15780fb0ca60c3c0888295052601b40eb405b85c202ba029c1a705fa0b841078053086a006402d846b1eda02740ae805d94620f9c07c91cf04aa47740c484cf212211840e9405b80a610d400c820f034e0bf417080031412016c157805d07d20774701809f8002417c82d81e5023a1adc25684b680bb0bf41708ac914b21dec16a842f13f1014e10781a705c20a04131801904ca057417e82811eda00640018053147a01747f184511032416c04f426588de0a04520826501c20dcc51a87c508a211ea132c2e1159229643bd822301620d6c16c4263834e0a0410782fd05c202bc7b6815d0006014c0c28a3c815f0a040578a40841f069c17e82e114c211ac7b68a5b041e290c21a81dd003228dc2278634841f069c530800314160bf415f4185830a13120d3c2fd00061a5402582f507a204fc1078ac90ef6417c82b811d01de02f40d3801908de07bc903828d00ca49fc2ad812d039619c41de83810889069e17e8ac90ef6417c08e80bd0f061de43c086ff20b60b8492083d106ee45f426281a70122401c23f84ed0c6e0f741f08bf7163a09fc0c4901100fd069e170924107a20ddc5918b9f185240441f284ed089e2fec1f3818900fe195c0ad8097034d08b604884ec841f0f4417a8695041e006423a846f03de481c032927f0ab604b4338822ba35211140e58365074a0ef2107c3d106ee0bf41708ac90ef61e0c82f877922fa13145078a3d14860abc16a81e502b627c2011c10721ea47ac2af86d5004641dc70f42078bfe42fa0fdc595062907de21a801883df1a542378475240e119c03283f9066d079e1a9911683af0e94165811483a70c548b341c7a0d600620e2c0970a62135a0d3c2f5056e04b40b5819a82df29ec2408b5681f703ec778415d85fa18d418d877b20be416c1b99057200e11bc21280c682af15f409a409d8d26113c04e4149889e109a0a3c44f178e49645bd413d88c204f20a1c2af01fe0442094c26306a9033e82f905b01231154901407f855e1574186813b0041016e513820b1431014e4fe8a0b140a0b34504404f889e28ca01fc44f181100ae37086ad214a133c197401787ee041a001c02b0472000c01f807f009e0bb400b846b022a016c05382eb10b204a4099808b02ae289c0fb83cf07ca2fa200bc1470122005c027802b056a000c0a48239007e112c03f8307056a014c170913b02de49043bd8a3d20be0a7c8be8a0e80a7112c227841f143a393c36280530e6209b40a14091802e08e4176804f0056000c01f807f028e113c225809103460bb418382b5083e188c1758859235e4afc0eb8133014e089c36f808b056618dc0ab869105d21bbc93580ce82af2fc492c8b868123112c20f80910d8a1cc482f90690ef644ec72780df03de15420a3c01704720bb4027800300fe0c1c01f81c7038a11ec07b87c70fa241a4381913b144e28340f784ba802f051c00b8239000600fc225804f00560ad420f807f02ba0526311918105d6446c8d7917f257e48940a483f505a20ed40ab854300ee1b3a0aec4b51576476c4ed4017828e08e4001807f060e00ac01f81c501de0d4400b41478472000c01f8147089600ac20f807f02ba069c42c84b123b6279c92c89d4834f12f425a922f13b5057611c8003007e051c225844f009e00ac55d8e651561051e027800300fe071c4f389d7094627920a1cbbb08462f32067cbd3239e2f1a04ec01b0a9e0272048ca41148607ec50e4017860e005a027c02b0472000c01f807f0c3a0d6495081d3090a092c05383d10a8a013c2348091084228741388bcc8123276c1388ab6809f)) (q (ReplayFast.packedGroup 6 0x416c834805d08d60b1c71c80d7012217dc0e3405d801e008c02783d100063a7c920805d03ed014e17e805a809f013c011403f801e0f4404f40238002278c01f80010046279c007807913ca11ac163847d00a607744ec90f5089e0062029c3dd13ca0bf44f0920907be04744ec847301f202f48e792b907b1008e000800f004627941e889e28047000401f800f058e0b344f081dd13b2113c0fb400f8002003c04c80c5004603ac16f924105fa46fc3bd877d20be41a482b811d01de02f4051805300da11da011c02305fa000c09f8e9f09d602c40138ab704822b4a062c6970f8a1f4482f870305fa1b1408e80bd237e041c16f82430b461fa408c85ef03b610e41fe40a380063a7c27580270abe2a145698fe3156d0266007800101460bf4068809909d6037456c847b08fa1cdc23b821108190266001800101460344074800f05fa0bd406291bf0ef6417c08e80bd013211bc00c84c5157103ae0018a86818b000c07486e1237e409487e877b0ada0312074c2df150d0316001905f20b60314072c32f00310346000800f01460bf400180d11d3e1b0c06ec4eb08f6000c74f924105fa047405e831b0ef61df482d906901ba03a4348812701ca05e47f18abc81cb000c53f8243098a0392074cadb14ea0244072c4110031037617e80031d3e13ac013924101ae2b4c058888b02f10346000800f0146000c1bb80d120be1dec8df82df150a29fc1f2841481a30ddc000800f01460bf400186c5023a02f40688019098a031453f882f05be4742068c28d03de072c2ad83b70b360f7453486e714d503162628ab7045a2af2058c2fd00062a142858a7e8147003c027c7c50fa21c0c000804f00062a1c16f91be813f0bf43e8870300b7000c74f831a809f0004001804f06f608c4545404fa0be1b1417e8001000646fc16f84f114f210ec121400f8002276c17e804f13ce003c26281930032278c228836913b1013e4ed84690006274c270803f08f6131423e89e308a200644ec804f040e2792027c3dd0d2a0ddc4f082d5051a27440c4839c807f0bf4007c00309c21bd2000c2e105fa0004007804f159249043bd878320be1de408e80bd00b6026c2358f6d058e096c2fb906b239e00642af803e81370bf408e80bd086a157c00c917d0136113c04f8bb7236a2cf204fc473011a08741f38b12813713b423f827f07ba02348da8b3880b70bf40278ac90ef6417c08e80bd0f061de41709241001e000404d846b1eda0b1c243805b07c20064146855f1811026e17e804f15921dec82f811d017a415c07787830ef20b84920800f0002014c02d80190abe01b48c48b3c80db11c417a845f088a015c051405b8896113c5fc8b1f020e0f9c2d18f3480a713b40c9847f07ba157c1948b1c809f014c21a8053001e000417e800300321434027846b1eda01b2027c01900b6013c52e8a0702ca0de424f8359142e0e9407f82ab0221016e02d847e811b11cc24d82f506b208747af817480b70f7452e8a0705ea054c52b83df093e28cc50b91cf01f21a9c044405380021434029805b1c1a0bf4564877b20be4614146405b832628fa029c019098a28fa017c2f5080d003e00082fd0006014c2358f6d005e2b243bd848704b6109c82f83e10bee415c007906b00320d9c04f400f85fa2b243bd905f023a02f482b87830ef2109c170924100b6107c00780b080b700641b3905c805f00bc21a846b05722064410877900b60b1a017c2fd08d63db400c802f0a1a01b603682c680a70004029808d086a0004029808d05fa2b243bd905f023a02f43c1877920b60b8492080b10d6e15d404d846f211a117c1ee83d508f902c6058828d01b902c6276819318521044591408d85fa2b243bd905f023a02f482b80ef0f061de482d82e1248200648be808d005a024435b84ed08fe15d41ee83e11e6a09545898181181100b6016844f18ae2cfc0728c10805b02f4276847f07ba0f84068802d03ba059462a86e106f2376a016cc0d162e304c5ca92f5202203ec01683a4813f314c0ee8c10811b2b243c18779098a1dec82f917d05fa047405e905b05c2490404680910d6e13b458f8c25173615d487f408d898a30b2029c053086a0bf41708e030006000400c850d00a60bf4170905f20b6415c08e80ef01ea03cc05e808d0d2602441cb90070d6e049c23f8a5d140e03ec31e863907ba0d641d280a7016a00b44fb80c502ae022a046c00114bd00b614c82f50246059c04686e1005a4ac43958ec8811b0bd4812855b028101b60d6804e80a700041708003005e014c564877b20be416c0368a41148611bc17a8349005501b6234819300b711f4706808d14bd014e17e87c520be047452f80bd04460a34237845f1c1a10da017c2e11f8a09e451f400185fa0b840d38053159249043bd878320be1de408e80bd00020084243825b06260f742fb8545005e107420d834708c20fd412c402f88d6415c077802f003211c43288443088a0fec1c083ba805f0bf408e80bd098a11cc2af83d90b460532010c2fd023a02f482b80ef248200841aa801922fa11cc083849b004a2be409783470c3e1072012c4730b461fa475083db0cf244bc0ed4021a482008400c90f306d22c842728197162900868be84c5173a2c84009d0212369000617e805315921dec82f811d017a0b8492080250032000421f848707c2) (q (ReplayFast.packedGroup 6 0xc947f1401b800600040058023004e001400c82cf003607745e2846b005a060a00dc0030002002c013800500321314011801b007d00b60ee802d08fa11ec1ee83e1028e033c5e280fb10320ba425d86a50bee151420d916908c20e9402883d300de050a016cbf1178e11ac1f0847c8037000400580030046009c00284c521b22f4c06f8bd108fa11ec15783e907c22eec0c486b9019e206425d85f70612006c31b92b315fd006e29582af061201a42cd84db00b1001601185a70f8a1f1c82f905b005a1a4c36290652406466484980bd017e15d427385250036077421a8005178624b45f683e10511001682d90930aea417c90180ef20ca02f48cc830b0d260064214879b08d62c2400283e902ee0f5a00dd0d90f3610a400d402d8f8e41a43e2905f00462d645f886c508d63f8c2a88b0b17a617dc20d841d009a0fd41a3806307d20c52013c0030002002c0118027008610d4016404f88ea0bd4958856706ee10d48878bcf01c611a40cb847d17860f741ad8445007a0eda021c3770032131401fcbcf03ba2f0c25c82a2804f002c001800100461f1482f905b0d8a009c8329093017a15d4915905b212615d48cc905f20ca02f41bb83cd21fe2c1a013c001004e002a016c2f52562159c1bb83e9065e44341a183b6804f0ddc5f740239452008c513846b004e2064410906920be416c3bc847d08f60f7404884bf0031009e513846b13fa0b9416d855103ba17dc50d906b013a0062011c3771449006e91580188017000400584d900161b8400d80010006409487e802317ce15b42a283e508fe2fbc18592550ffa15d4072841f134a12e4583829907ce1102011c00b00022f9c00d80010f8a417c36287cb0dfe002c37090250ada151487e82f50006012c34a83e50b6e16d426f857517de41942bb80bf0182039482d91990c6e417c90180ef20ca02f4185841f01e60f3431c8b55125a2c1c09a8ec9085e07f478140218556135a005c01b0002000c010800b00462d4c5f48beb05ca11ac23e83dd07c22f040138019086a12fc0b98bcc804f00045f4846b098a49645e68b830736095464591cf01f22064230861f2122003c8b340238016008400d800107ca10fc23f847d17e2436492a8b09086a00642278bc507ce09540c491cf01f20c5430f90908017008400d800100061f143e3905f0ec641a436284c700162d4c4928be905120b942358fe307ba0f845e6839b1781002e82d90932332139c000905f20ca030405f92030d8a000c0b7843f0aee0b9449a8b09001e2e1c002822901e2439431d843508de04d412690d917a2138c073800a8043006c000800300960bd41e88021004e2f342348197098a2f040118018804f0f441f2847f08fa11a45e9925515fe009400c9259089e2df45dd82af038900861e8801b00021f1482f86c500422c145e68beb001e11a45c180a1004a0062010c7c520b6417c00d80010042006401390652332424c05e86370aea43dc10c8412804f1f1482f86c5161600960da81ee8043006c00087c520be1b1482d87c70006107c8be80210d260c2c9019199012203cc31c84290856009401382e50b95009e3e2905f0d8a009482d90930aee46642738637240603bc83280c1017e1a4c1f287c907a2000c0258001026a01ac01382af001e0a5411283e7103a3bea013cb7d08d20f9c7c18b7b075a126405580e70666020402140258002000c121800f168500863e2905f22fa0f9436287cb0dfe1f1c3aa83d117a62d645858b8908960b941578025058600842fb81d906b2029c05c80b5037a01fc12286711fb900963e2905f0d8a2c2c8be8b89061a0abc1e88bd3089611a41f28187023a03bc05e82332022009430c812503620d6402c80b900fd00963e586ff00430abc87e848502d615b42ad80590d11006e0008a2900360084512401b800627f41728a23144e01241d184810a9a0f7450d88190036112482f905b01220062010c00114460bd41e88a1d00421f1426284a90032286c011c46f08ea481c8d4812d0ce20192010c0011452288c1e88a1d08d20c2c82d86b7216215d44f681b1001e283405081ef0031003e185843a800300040078023005a0084012802703ba00bc04f40278002008c016802105fa000c0138e9f0dc6490402e8ea114e9009e000800f004600b4010802505fa000c34e8a8705be490418d877b20be026a012c2fd00061f143e8905f0e061b14239831b05be3a7c10e8242804300b4011800f0002000c03c8e9f248200fc01281dd003e02640108a89015e2a62012c03f0006003c01680791d3e008c92082fd0002016c3bd877d20be41a482b811d004203bc05e846b1c72009c2fb8a71004a106a016c023001e00040278053005a01b40ee809f955e0f840d2847c80db000c74f82fd15ae0176235802715a100b6000800f0046013c02982fd005a077407582df248246fc3bd905f023a02f45398aaf08220f847f88018805b1a74000800f0046013c02982fd00061b8481281e7003203a4920831b0ef6417c82d9057023a45f4077802d012213b45684053809e008c007800100060f4474f924100a6077404c805d0ef601b204cc46b037238e423e85f707ba0f8420d804d03f629a2036c00f07a2008c0008003151229d4558837b07c22a6423f815b089e0d7400c40538002003c02783d105fa014c3bd877d20be) (ReplayFast.packedGroup 6 0xd401582e700d64904000805314aa107c24f8a13055e00e44ef913b0ef600b41f4802280a7000400f805280d700041739241149e01ac16a8a5480d711cc00082e724820bf4348849f0fa6284c3bd877d055e0c3c32984fd0eb615d40f98d8923a6277a034c001005600d40348241163501a601a806900560b9c9204069800200d40158a3b050e27d2033c02b006a013c00082e724822cc202ec69d0dc601660038a5080a30004305404f8002294201ac04f0056016c0008b031442030c01a8be523a62a8c02e8b81055e068c18382e70d221b1439887350e3a1d7c1f48e9303e215d40a8805122d201a48b7917080a31d540d182e70d2208e405380b900b2070c02880d50d721514741807d253a17440cd405d860e0b9c34880f70452190471590550e621cd439986ef0ebe1d9c0f6845680730bc408a80fb007202ca01ac00116060c1c06182e70d2200d455181a300ba1bbc113822917020abc187823c80bb000418387310eba38ac0fa929f1701016e0008be080b3068c17386910eaa044a027c00116060004024800700561a74061830717be1b8c25391d31546068c2a681bf0e621d742398e2b009d015e00082e70d3a1a445ef84a717962a8c7f181a30a9a06fc40c8e250eba11cc027c3c1170101260008a208057000402b804f00922ccc59881c9223e1b5c02a84cf0aaa127c0158af480af000402482df00ae012412e8001009e012402c8a550d2629440e4911f0dae01541e386190aaa277c0158a1301ee190414e823e80b31b4c17a8001093e0224509404f8002013c5998049009e0b7c0008057a482294a027c049009e000416f89f505fa0c6c833877b018202fc82f905b023603cc02b8b35019e401c31e863900022cbc59a905b212615dc8e98001116208e4112804b14de04d477f4057800227d400386d11661013e024804f00020b7c92082d5149d013e024800105be49040278053893e284a027c2df2482000417a8a55011200043688a508093013c02440518eaa0aea027c00117c6288458181170e6e20b402790490002492a027c00121622f7a026c001000e2882024c00117c62f9409f8be08087091c0354001a3a6000201fc1a905e20c340f184a5040a02dc0928167019605ea01cc08f0285003e3f485a3001d00c62d1908e801f003c0bd402b8a3e00aa017c2ab02b6465414892eb02063b9a016c52b07da01c41a08165074201bc1d28c8a80570abc02c868a804f15b42ad8154804b0abc011c30b20be416c0f5811d2126207425b401d88e60abc32984fd0b2e16740988f5504e5003e018800e802f090c572400f85ae019a005c237021900168048e311e61000e15786d700aa145c94940018002001400580030032003c87a8aa6801f000c00c800b0002003c55489d7000a2a9401c918914cd000e0058001001e2aa423589d7000629ec0028185153e2a9c00b81dd003e2a740428a8c802f0004005800f15522a9c23589d7000a2a9409580390ca61fa4533400f8002002c002813f154d002e002800f003a0014007802f0016000400c801703ba008c1678bc522ca11ac83e86d50305008e5138a1b08d6113c23d40178032131450e803f08e6041c2af85910daa47ac22686c6801f003c21a8001000a003c00b802308e2002c34b810707f2009493f835b07ce0a0c17980b50129009686c8025032e00aa011ca23144e0e8c51283691435005e002800f08e2002c00082f5054211d409b8a2508be2f9c1f2847f1afe111402b80cc801f002c002800100060064262800f00460b3c0128473002e00ac8e780f9004e42ca015cbc1087e2f12013d1dd239e03e41f383a50c3e42441af83d2804b43640c68bcc8047288c5138a1d08e6005c02483a307ba286c8ee91cf01f20e94966835f0f15003e0058019098a0014000800f027e008c04683dd07ce12e423f4023979a2694276400f898a28741e88a2480170014005800f003b041c2c891c307f248cc100401b88e21a5c729400f80161f143d4905f000a000400c8473020e157c2c8837d07de02f41a68075023a0bdc83e827b0daa18dc8c6842d03ba2692005c7c720d21f1482f80050002003c005801b23120e9c24083a88037002c007800500021f1482f86c508e211d409b845f067a1f1482f8b07170a168c18191852205003e3e2905f000a000400c800b001e1b148be801b087e0e9c8da8b8280372c248da8b86801f002c3e2905f000a00043628473027e003c10e8b06801f04fc5f3813f0f8a417c36287cb0e3a0f9458381070fd2168c246801d06b210040ed400b8f8e41a4002800114461204513813f144900160008003000a29ec0078819003600640058aa91fc6008a005c01b0032003c3e2800b000200144eb8003009d008e21a8a9e8037003c3e2800b000200144eb84c5059e2a7c0ee8a9c801f002c000800515560c2c4eb905f20b61b1408e92032126299c05e80ef0aea0fa420883d7096205dc553400b8002001455589d700062a941f2925514ce003c0ac847f001612d41e88aa6801f001400089d715562a9492a8a67000629ec3e287c720d2003c21a800b153e3f8c554400f800a00044eb8aab154a495453384b1001e2a9a005c2f5004a00aa002c01b086a006c00180010016008c013800521b211f423d83dd07c200b424b833517da206425d402d891e03845dd8bc5169a)))) (q (q (ReplayFast.packedGroup 6 0x643708471005208940c883110912381c18882f50d2a0444081800a8053000c00c802323a6012c26683310942058c27b926f0051002e07e82350015008e0008003003200ec1ac80232626041404783a48047011c34a80030032008c84b81ca8047008c01d83590006010c2e085d500060064110808f1cde4232011c0470006006437080230542072a011c6e10076474c01182250006006423880450d2a168c22f839d07b5010e7bb8f791ee20e1c0214047812e00ea021c0011eee3de47b88e8302da102484d403fa626040c088403b80060ecc00c40358002486a018c1991ef900b60008c028053065427c819e804b00046028bbf161e48bc603402380023de47418f7108b63dda010c46d0641007e00084fa801b0d6c19f84448007000400180730019007615a822f22c500360008003003a00340528a1301ee28848e9848313bd003e000803a801b00ac001400788da3db2001c001000600740068007001e2d2492c91eb16f1003e000841f20422de45a8821f15062b24012877a801b0004001801d000e00345a48b5100020be492c917d16f2417c8e6877b03aa2dda006c00100062d440038a03003a0abc0068b79094e00a400f8a82801b47348da400780022dd4001c001003a000c0078007001a0084011821f05ce107c0a58a9315921dec3be905f20b641a48ef8fe3017a2e5c2ca923307d200b45d7827707ad008e000869d003a129c17e91d300020c44173814b0fd2041c2d18ba915262b24842854d0efa02f40dd81db0232068403d821a8043003400780030002284c173814a801b007400380210002001c00e800f00061a740118001055e007434e8a4f23a6277c01885f70bfe28ec8e7841d083628bc1a3846107ea003436f812109f900c62a68e230706208a017d0f11475008e8da84a680270b9c11d8316800f0004003800f00060b9c011400780020074009821f001e000c34e80070bee06645658ac90ef6417c8ef80bd0b2a0fa481740078026000c34e801d00620c34110815b0556001c36e8fb525d600bc2f685230c5900c600e830d00260bc40d484a5211e056c155840f00c5004e000805d0005003e009801d00b6474c0078001170208a42ca923307d22f940db824f05360544110852d008e176a012c2af061a0c2c82d86b50c6e04ec2ae83a507d203241dc807f068a0092009c01d00b60084007c00123a62a8c02d8a2100060b9c34e8691003a129c5ef804d0a9a003c5c08229002620647f18e15179617dc8e7841b083a2efc23083f51c620d1c1f18121035619e403b8c47075e010a009c3030622107c82f817d1c56068405e85a308e607a410b400f80022884001869d094e46d400e40078b260c44110815b0556077c32e82130cc206bc19380d28007000400e800f00261acc001800714a6129c010820b17590086157822103c2056c0ce8160800f000c009800f003a00848e9804b000e015428b80ba800f000401882df029623bc5498ba91592419c3bd877d0f02030405f905f20b6033c3aa86ff2406466484980ef01e618f431c8577026a00d40008ba9000e2e341f1816b06b2029c0e085a91e5500d615b8fce806300041058a128043004c00182df001e3ae400e401f85fe0d2a001c00100062e0492c8012800700045f18013001e0074014804b000600740008a21055e0c2c21787fb00022f7c00382af03c2056c1b68bbf07c605ac01080450126020c80840138002003c00e801f0062313c00082df0026052c5d64031800200748e682df05fa00c40a58bae806300a402580030002473452a82df00522b3c0038c4920ce2b2405e877b0f02417c37f811b01de0004157815b264e0ab41b6817b0ce2301c2ba848507c64c5a014c0d9007d007e0008be3239a2f92007c001001e00a400f9313039e2eaa00fc001003e012c359801d00b60bf4027834f159600c414d822103c2056c0ca804502c100c62ca91910ef6417c8ef80bd21fd007e00086b3083e007c989805100620b7c17e90e0806300040e78b8080530004625401f80020bc400e830d03521294359801f069e294200fc029211e0514031400f8002491400f8c4d001e016c00082df0047052c5d5400f8002312c025805b003a1fa416f82f50622107c83380bd001e02b416e8331035e0aac04984d6803f0004626801f003a0004989820305e2107c00780bd136e016a00fc031003b000400e805300020074011801f006a01cc000801d0046007c01a8a1301ee47cc00089df0906288201ac00114062d245a8830101ee030c08f8737210a000450180c316ee019c5bc8693006a09a41e38a8280cf000409f8b76803f0004011801d003e0bb442c825f049617dc03380730002288451d82e308da0dd2033c00104a1007e0008a0316a21b1482f877b0fa600045018b77003e2de41bb803580024b1a00fc00116ee2d44368801f0069014e00b807313e900e60008072806b000454184171405008e00e8023005700040398a50804700045ba401f8002280c5bb8215000d0076000801d004601a401a82fd00ce00ac20f801f166a496457a82af041a1dec82f905b03d600b408e9093103a02f42ba9298803f000400f849f15e90076000802300d200d417e806700560b9c34e89f5165e129c0a5831b15ea1e048e9830f0ca6007437f847314de1b3c587854d0aea12aa011c06700d2) (ReplayFast.packedGroup 5 0xaac006800f0022004c6ee838d1b9d004e1c9838f206d00466eb9043072240b2007c001177e2ab45af8c05171a0bf4009400d87d21b8a005c00300320024371837f0db900260018019001241ac312832e8013002437080050216000c00c800b0662171401484848017000400486e1000a0d6417a810f001612141b783b500220eac601400b80121b840028359014e474c087829b0016072c02d803505fa0c643c0871d005a00441ee85d5009e124406d839307163e1a005c0e3221e001408780030032003401e815e8013000c00c82a10da6001408580030032003c00483310942058c1cc4009800a002424286d3000600648e9804b021e042c155802700150046169833900220e241c28ffa80230e448b9400f800a0d640048485076a0bd408780030032057c19882ab001a1afc0aa853f088d003600280030032042c8d44009a21e1b4c002810b021e39b400484a10396000c00c91d300960aac005843900020824601400b888a1fa41128e468013038c88780030032002401e800c8013000c8d48018800b00048e980030032002c00481090022006c989804f04ce003c04b802d04de000431781991d6e412c7798005209e062c0bf8f31002a3dba002c33b070e001200dc0110012042400580030032348c00d906b222e1354740862d088a1274019401b80020112008c0010016000c00c86dd00360044989401b80161b74001801900360004005819900022f846258c2105fa0082004c0010006006401f80010016000c00c800900620004004800b23a6008c00180190086011c01d8fdd0c5e4b6c2649117093a044471881010206294401282211f0100966d78025216e0e3c0208fd4807700040018019007641ac0cc8f7d0b7a171c29182490bc20552023c0010006006400580090046010c018862f039a095a021c00100863f746d7828b1fc100ee23886970075010e00085a71fba010c022c62f051d010e0008fe106d60ffc22987b51ad900c6835828e801300040058003003239b437186dd00121744021906b0061002600480030032002c36e8e6d00860004088810320d606647ec8dad1fbe3a3c1c98bbf16be2fd46028b8d080a0f0a021c471007718bc14291168013002c3718003003200242dd814e8013000c8e9800b0dc61b740888019000203f4081810106d600ec31781991b5a00241d28dee807711c488b82971c62190c160819b06c242da004c0011fb20024788870a8047000402c400b8016412400080590017008c19886950006006400586d30b8a16ec242803b021205fc014911722b6111427a92fd007a07fc2a140298c620fe42f4827c8017008c19891d30006)) (q (ReplayFast.packedGroup 4 0x4e0008a4e8023000451d400f8002277a006c00114a5002e0008a54801300040018019001e002451084350002294c17e802f140500260028003003200340008009001e2f8c5a891d3000a000c00c800b21ea43cc58183070186015a005c00108de2f2c5f184a717ca0dcc0304009800a000c00c800d23a6003c74f80050006006400590f521e60bf418d877d20d20044000800880230c6c3be90690022004c8ed8016802700047f18b1b183e02a413a40118002490a005c00105fa003c25380030032474c1f48e9f00160c6a007c0030032001417a8475240e04b423a83570d2a11bc903927f00ca19c4353822a801b41ac25783be80171dec3be905f20b641a4135800116f24bb4627400995062b347f18ab4800b000c00c800500120034005800f00060064002810b001a002c31781cd25bd003e835818f003d00360008009000a043c14d800b001a003c3178199209e378c825839300b62d7c5fa8c0505fa094a007c00b000a042c001801907e60b2413e400d800a043c0018019263a00241f580228017002487e9025099e000c072400980020014087810b0536474c001801900121b8c36e8471001600443178199001a173c2dd85d108ca003c6d18fa9071e3e7a008d06b07e6017c79b400d8002002c0048005021e0a6c8e9862f0332) (q (ReplayFast.packedGroup 3 0x2400082a905da000c00b8f568003000c0278009000e00dc0098005001a46f4008846d0092000400d91d31eda003a003c04f23a6003c005800700260014006804905c6000400480031cfa0ad48de801116d211b435185f704c246bc09980a7074a022c09c8014800f474c0248001060a0014006804f0012000c00791bd000e0042002c0090032169c002804902d2000c8d78e7d014e013c15a801d078a1874076845909d2489409984d3001e0b4404580870029001600492a10009000e00180c680370be4024401980260ddc0274013801200e400940058056001200bc2b5020605c41ae40018002284a00ac00113e9) (ReplayFast.packedGroup 0 0x48039009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33576 : (runProg 6 (evenMask 217) (s33576,get4 s33576 0) p33576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h47 h60 h64 h74 h76 h78 h80 h84 h102 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s33576 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3842,(R Z7751 u108 108),(R u1 Z3 1)⟩,⟨Z1181,(R Z4832 u72 72),Z1181,Z1181⟩,⟨Z2144,Z5778,Z2144,Z2144⟩,⟨Z2966,(R (R Z7041 u24 24) u74 74),Z2966,Z2966⟩⟩,⟨⟨Z154,Z4344,Z154,Z154⟩,⟨Z1395,Z5437,Z1395,Z1395⟩,⟨(R u49 Z2490 49),Z6080,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3093,(R Z7219 u74 74),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z547 76),Z4506,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1564 29),(R Z5536 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2615 113),(R (R Z6468 u24 24) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3337,(R Z7507 u24 24),Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4674 u112 112),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1829,(R (R Z5658 u96 96) u112 112),Z1829,Z1829⟩,⟨(R Z2810 u39 39),(R Z6741 u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3617,(R (R Z7642 u24 24) u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,Z7785,(R u65 Z27 65)⟩,⟨(R u84 Z1234 84),(R (R (R Z4854 u72 72) u96 96) u112 112),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2197,(R (R Z5844 u60 60) u112 112),Z2197,Z2197⟩,⟨Z2987,(R Z7095 u24 24),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z226 65),(R Z4378 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z5458 u96 96),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u113 Z2514 113),(R (R Z6208 u74 74) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3180 u64 64),(R Z7262 u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z830,(R (R Z4535 u96 96) u112 112),Z830,Z830⟩,⟨Z1659,Z5570,Z1659,Z1659⟩,⟨(R u84 Z2664 84),(R Z6531 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3412,Z7541,Z3412,Z3412⟩⟩,⟨⟨Z1042,(R Z4695 u112 112),Z1042,Z1042⟩,⟨(R Z1865 u108 108),(R Z5693 u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u103 Z2832 103),(R Z6823 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3670,(R Z7665 u24 24),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4006 u72 72) u96 96),(R Z7819 u108 108),(R u1 Z45 1)⟩,⟨Z1315,(R Z4887 u72 72),Z1315,Z1315⟩,⟨(R Z2237 u108 108),(R Z5861 u60 60),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3018,(R Z7112 u24 24),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z305 15),Z4418,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u29 Z1473 29),Z5495,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2531 49),Z6284,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3246,Z7323,Z3246,Z3246⟩⟩,⟨⟨(R Z907 u20 20),(R Z4552 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u102 Z1749 102),Z5586,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2720 113),Z6588,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3493,Z7580,Z3493,Z3493⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4722 u60 60),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2009 103),(R Z5713 u96 96),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2875,(R Z6849 u108 108),Z2875,Z2875⟩,⟨Z3741,(R Z7698 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4037 u60 60) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1357 u74 74),(R Z4903 u72 72),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u109 Z2318 109),Z5980,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3043,Z7140,Z3043,Z3043⟩⟩,⟨⟨(R u65 Z446 65),(R Z4470 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1502 29),Z5514,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2577 49),(R Z6404 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R (R Z3315 u96 96) u112 112),Z7365,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨(R u84 Z970 84),Z4587,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1799,Z5613,Z1799,Z1799⟩,⟨Z2771,Z6660,Z2771,Z2771⟩,⟨Z3542,Z7606,Z3542,Z3542⟩⟩,⟨⟨Z1144,(R Z4809 u72 72),Z1144,Z1144⟩,⟨Z2048,(R (R (R Z5744 u60 60) u96 96) u112 112),Z2048,Z2048⟩,⟨Z2893,(R Z6877 u64 64),Z2893,Z2893⟩,⟨Z3793,(R Z7722 u64 64),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3849,(R Z7767 u64 64),(R u1 Z10 1)⟩,⟨Z1186,(R Z4836 u72 72),Z1186,Z1186⟩,⟨Z2151,(R Z5783 u60 60),Z2151,Z2151⟩,⟨(R Z2970 u60 60),Z7054,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4352 u112 112),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1403,Z5441,Z1403,Z1403⟩,⟨(R u49 Z2496 49),(R Z6124 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3102 u108 108),(R (R (R Z7231 u24 24) u74 74) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4512,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1568 29),(R Z5540 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2628,(R Z6484 u24 24),Z2628,Z2628⟩,⟨Z3352,Z7522,Z3352,Z3352⟩⟩,⟨⟨(R u84 Z1030 84),Z4678,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1833,(R Z5662 u96 96),Z1833,Z1833⟩,⟨Z2817,Z6770,Z2817,Z2817⟩,⟨Z3633,(R Z7646 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R Z7795 u64 64),(R u65 Z31 65)⟩,⟨(R u29 Z1255 29),(R (R Z4858 u72 72) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2205,Z5849,Z2205,Z2205⟩,⟨Z2991,Z7099,Z2991,Z2991⟩⟩,⟨⟨Z250,Z4384,Z250,Z250⟩,⟨Z1443,(R Z5462 u96 96),Z1443,Z1443⟩,⟨(R u113 Z2518 113),(R Z6224 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3202,(R Z7267 u74 74),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4539 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5574 u60 60),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2670 84),Z6540,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3422,(R Z7545 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4699 u60 60) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1869 u108 108),(R Z5698 u112 112),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2841,Z6830,Z2841,Z2841⟩,⟨Z3716,(R (R Z7670 u24 24) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4011 u72 72),(R Z7825 u108 108),(R u65 Z65 65)⟩,⟨Z1323,(R (R Z4891 u60 60) u72 72),Z1323,Z1323⟩,⟨Z2241,(R Z5865 u112 112),Z2241,Z2241⟩,⟨Z3026,Z7118,Z3026,Z3026⟩⟩,⟨⟨(R u103 Z342 103),Z4430,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1484 93),(R Z5499 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2550 113),(R Z6356 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3259,(R Z7335 u24 24),Z3259,Z3259⟩⟩,⟨⟨(R u84 Z924 84),Z4568,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u102 Z1756 102),(R Z5593 u112 112),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2745,(R Z6604 u108 108),Z2745,Z2745⟩,⟨Z3500,Z7589,Z3500,Z3500⟩⟩,⟨⟨Z1125,(R Z4728 u60 60),Z1125,Z1125⟩,⟨(R u103 Z2013 103),(R Z5732 u96 96),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2880,(R Z6855 u64 64),Z2880,Z2880⟩,⟨Z3760,(R Z7704 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4043 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1362,Z5421,Z1362,Z1362⟩,⟨(R u45 Z2330 45),Z5996,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3048,(R Z7145 u108 108),Z3048,Z3048⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4488,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1509 29),(R Z5518 u60 60),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2587 49),Z6420,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3319,Z7373,Z3319,Z3319⟩⟩,⟨⟨Z980,(R Z4654 u112 112),Z980,Z980⟩,⟨Z1815,(R Z5633 u112 112),Z1815,Z1815⟩,⟨Z2775,Z6676,Z2775,Z2775⟩,⟨Z3581,(R Z7612 u108 108),Z3581,Z3581⟩⟩,⟨⟨Z1148,(R Z4813 u72 72),Z1148,Z1148⟩,⟨(R u103 (R u102 Z2059 102) 103),(R Z5748 u96 96),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u113 Z2921 113),(R Z6958 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3800,(R Z7731 u64 64),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3857,Z7774,(R u1 Z16 1)⟩,⟨Z1195,(R Z4843 u72 72),Z1195,Z1195⟩,⟨Z2158,(R Z5787 u60 60),Z2158,Z2158⟩,⟨Z2976,Z7059,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z176 76),(R Z4359 u60 60),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1408,Z5448,Z1408,Z1408⟩,⟨(R u113 Z2506 113),(R Z6168 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7247 u64 64) u74 74),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z4526 u96 96),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u93 Z1594 93),Z5547,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6500,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3373,Z7531,Z3373,Z3373⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4683 u60 60),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1837,(R Z5669 u60 60),Z1837,Z1837⟩,⟨(R u103 Z2821 103),Z6798,(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3642,(R Z7654 u24 24),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3946,(R (R Z7802 u64 64) u108 108),(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),(R Z4864 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2212 u47 47),(R Z5853 u112 112),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2996,Z7103,Z2996,Z2996⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z4401 u112 112),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5471,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u49 Z2523 49),Z6244,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3209 u110 110),(R (R Z7273 u74 74) u108 108),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4543 u60 60) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R (R Z5578 u60 60) u112 112),Z1712,Z1712⟩,⟨(R u84 Z2674 84),Z6556,(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3462,(R Z7565 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4704 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1963 102),(R Z5702 u60 60),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2861 u64 64),Z6839,(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3726,(R Z7680 u24 24),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4024 u72 72),Z7844,(R Z87 u74 74)⟩,⟨Z1330,(R (R (R Z4895 u60 60) u72 72) u112 112),Z1330,Z1330⟩,⟨Z2253,(R Z5869 u60 60),Z2253,Z2253⟩,⟨Z3031,(R Z7127 u64 64),Z3031,Z3031⟩⟩,⟨⟨Z360,(R Z4451 u112 112),Z360,Z360⟩,⟨(R u93 Z1489 93),(R Z5503 u60 60),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2554 113),Z6372,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3291,Z7345,Z3291,Z3291⟩⟩,⟨⟨Z936,Z4574,Z936,Z936⟩,⟨Z1774,(R (R Z5603 u96 96) u112 112),Z1774,Z1774⟩,⟨(R Z2755 u38 38),(R Z6628 u64 64),(R Z2755 u38 38),(R Z2755 u38 38)⟩,⟨Z3506,(R Z7598 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z1134,(R Z4799 u72 72),Z1134,Z1134⟩,⟨(R u103 Z2023 103),(R Z5736 u96 96),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2884,(R Z6862 u64 64),Z2884,Z2884⟩,⟨Z3764,Z7708,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4314,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1370,Z5427,Z1370,Z1370⟩,⟨(R u109 Z2420 109),Z6008,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3079,(R Z7152 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z524 15),(R Z4494 u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5525,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2591 49),Z6436,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3324,Z7390,Z3324,Z3324⟩⟩,⟨⟨(R u84 Z1018 84),Z4660,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1821,Z5642,Z1821,Z1821⟩,⟨(R u102 Z2780 102),Z6692,(R u102 Z2780 102),(R u102 Z2780 102)⟩,⟨Z3589,(R Z7633 u24 24),Z3589,Z3589⟩⟩,⟨⟨(R Z1169 u24 24),(R Z4819 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2084 45),(R Z5752 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2934 113),(R Z6991 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3820,Z7737,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R Z7779 u108 108),(R u65 Z21 65)⟩,⟨Z1199,(R Z4847 u72 72),Z1199,Z1199⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),(R Z5840 u60 60),(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,⟨Z2983,(R Z7083 u24 24),Z2983,Z2983⟩⟩,⟨⟨Z194,Z4368,Z194,Z194⟩,⟨Z1412,Z5452,Z1412,Z1412⟩,⟨(R u113 Z2510 113),(R Z6192 u74 74),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7257 u74 74),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R Z4530 u96 96),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5566,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2660,Z6516,Z2660,Z2660⟩,⟨Z3392,Z7537,Z3392,Z3392⟩⟩,⟨⟨(R u84 Z1038 84),Z4687,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1848,Z5689,Z1848,Z1848⟩,⟨Z2828,Z6809,Z2828,Z2828⟩,⟨Z3651,(R (R Z7660 u24 24) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3991 u72 72),Z7810,(R u1 Z41 1)⟩,⟨Z1307,(R Z4883 u72 72),Z1307,Z1307⟩,⟨Z2232,(R Z5857 u60 60),Z2232,Z2232⟩,⟨Z3011,(R Z7108 u24 24),Z3011,Z3011⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4410 u60 60),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u29 Z1468 29),(R Z5491 u60 60),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2527 49),Z6260,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3237 u47 47),(R Z7308 u24 24),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z902,(R Z4547 u96 96),Z902,Z902⟩,⟨(R Z1734 u38 38),Z5582,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2687 49),Z6572,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3467,(R (R Z7571 u24 24) u108 108),Z3467,Z3467⟩⟩,⟨⟨Z1102,(R Z4711 u60 60),Z1102,Z1102⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z5707,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨Z2868,Z6845,Z2868,Z2868⟩,⟨Z3733,Z7688,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4028 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1351,(R Z4899 u72 72),Z1351,Z1351⟩,⟨(R (R Z2267 u12 12) u60 60),Z5956,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3035,Z7133,Z3035,Z3035⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4459 u60 60),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1495 93),(R Z5507 u60 60),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2558 113),Z6388,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3311 u112 112),(R Z7361 u64 64),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4580 u60 60),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1791 u39 39),(R Z5607 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2764,(R Z6644 u108 108),Z2764,Z2764⟩,⟨Z3533,Z7602,Z3533,Z3533⟩⟩,⟨⟨Z1139,(R Z4803 u72 72),Z1139,Z1139⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z5740 u60 60) u96 96),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2888,(R Z6867 u108 108),Z2888,Z2888⟩,⟨Z3771,(R Z7715 u108 108),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4326 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1383,Z5431,Z1383,Z1383⟩,⟨(R (R Z2457 u16 16) u47 47),Z6024,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3085,(R Z7180 u74 74),Z3085,Z3085⟩⟩,⟨⟨(R Z536 u12 12),Z4499,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1554 29),Z5530,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2605 113),(R Z6452 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3328,(R Z7500 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u84 Z1022 84),Z4667,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1825,(R Z5646 u112 112),Z1825,Z1825⟩,⟨Z2792,(R Z6708 u64 64),Z2792,Z2792⟩,⟨Z3613,(R Z7637 u24 24),Z3613,Z3613⟩⟩,⟨⟨Z1175,(R Z4824 u72 72),Z1175,Z1175⟩,⟨(R u109 Z2121 109),(R Z5771 u60 60),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2952,Z7029,Z2952,Z2952⟩,⟨Z3825,(R Z7747 u64 64),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3843,(R Z7752 u108 108),(R u1 Z5 1)⟩,⟨Z1182,(R (R Z4833 u72 72) u112 112),Z1182,Z1182⟩,⟨Z2148,(R (R Z5780 u60 60) u112 112),Z2148,Z2148⟩,⟨(R Z2967 u60 60),(R Z7043 u74 74),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z4347,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1396,(R Z5438 u112 112),Z1396,Z1396⟩,⟨(R u49 Z2492 49),Z6084,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3096,(R (R Z7227 u24 24) u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z548 76),Z4507,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5537 u96 96) u112 112),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2616 113),(R Z6472 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3339,(R (R Z7511 u24 24) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4675 u112 112),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1830,(R Z5659 u96 96),Z1830,Z1830⟩,⟨(R Z2813 u39 39),(R (R Z6757 u74 74) u108 108),(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3618,(R Z7643 u24 24),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R Z7786 u64 64),(R u65 Z28 65)⟩,⟨(R u84 Z1240 84),(R (R Z4855 u72 72) u96 96),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2198,(R Z5846 u112 112),Z2198,Z2198⟩,⟨Z2988,Z7096,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z232 65),(R Z4379 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z5459 u96 96) u112 112),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u113 Z2515 113),(R Z6212 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3181 u64 64),(R Z7263 u74 74),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4536 u96 96) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5571,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2667 84),(R Z6532 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3413,Z7542,Z3413,Z3413⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4696 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u108 108),Z5694,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u103 Z2833 103),(R Z6826 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3708,(R (R Z7666 u24 24) u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z61,(R (R Z4007 u72 72) u96 96),(R Z7820 u108 108),Z61⟩,⟨Z1316,(R Z4888 u72 72),Z1316,Z1316⟩,⟨(R Z2238 u108 108),Z5862,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3020 u60 60),(R Z7114 u24 24),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u15 Z308 15),Z4420,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u29 Z1474 29),(R Z5496 u60 60),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2532 49),Z6288,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3254,Z7324,Z3254,Z3254⟩⟩,⟨⟨(R u84 Z920 84),Z4563,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u102 Z1750 102),(R Z5587 u96 96),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2731 u101 101),Z6592,(R Z2731 u101 101),(R Z2731 u101 101)⟩,⟨Z3495,(R Z7581 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4723 u60 60),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2010 103),(R (R Z5714 u60 60) u96 96),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2876,Z6850,Z2876,Z2876⟩,⟨Z3756,Z7699,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4038 u60 60) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1358 u74 74),Z5418,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2320 109),(R Z5984 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3044,Z7141,Z3044,Z3044⟩⟩,⟨⟨(R u65 Z447 65),Z4474,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1504 29),Z5515,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2578 49),Z6408,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R (R Z3316 u96 96) u112 112),Z7366,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u84 Z971 84),Z4588,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u103 Z1808 103),(R Z5614 u60 60),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u102 Z2772 102),Z6664,(R u102 Z2772 102),(R u102 Z2772 102)⟩,⟨Z3564,Z7608,Z3564,Z3564⟩⟩,⟨⟨Z1145,(R (R Z4810 u60 60) u72 72),Z1145,Z1145⟩,⟨Z2049,(R (R Z5745 u96 96) u112 112),Z2049,Z2049⟩,⟨(R u49 Z2895 49),(R Z6882 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3794,Z7725,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3852,(R Z7769 u108 108),(R u1 Z11 1)⟩,⟨Z1190,(R Z4837 u72 72),Z1190,Z1190⟩,⟨Z2152,Z5784,Z2152,Z2152⟩,⟨(R Z2972 u60 60),Z7055,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4353,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1404,Z5442,Z1404,Z1404⟩,⟨(R u49 Z2497 49),Z6132,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3103 u108 108),(R (R (R Z7237 u24 24) u64 64) u74 74),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4514 u96 96),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5541 u96 96),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R Z2649 u60 60),(R Z6488 u24 24),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3355,Z7523,Z3355,Z3355⟩⟩,⟨⟨(R u84 Z1031 84),Z4679,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1834,Z5666,Z1834,Z1834⟩,⟨Z2818,(R Z6778 u64 64),Z2818,Z2818⟩,⟨Z3637,(R (R Z7651 u24 24) u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R Z7797 u108 108),(R u65 Z32 65)⟩,⟨(R u93 Z1281 93),(R Z4861 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R Z5850 u60 60),Z2209,Z2209⟩,⟨Z2992,(R Z7100 u108 108),Z2992,Z2992⟩⟩,⟨⟨Z259,Z4395,Z259,Z259⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5463 u96 96),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u113 Z2519 113),(R Z6228 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3205 u110 110),(R Z7268 u74 74),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4540 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5575,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2671,(R Z6544 u108 108),Z2671,Z2671⟩,⟨Z3427,(R Z7546 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4700 u60 60) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1870 u108 108),(R (R Z5699 u60 60) u112 112),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2843,(R Z6832 u108 108),Z2843,Z2843⟩,⟨Z3718,(R (R Z7671 u24 24) u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4012 u72 72),(R (R Z7831 u64 64) u108 108),(R u65 Z67 65)⟩,⟨Z1327,(R Z4892 u72 72),Z1327,Z1327⟩,⟨Z2243,(R (R Z5866 u60 60) u112 112),Z2243,Z2243⟩,⟨Z3028,Z7119,Z3028,Z3028⟩⟩,⟨⟨(R u103 Z345 103),Z4432,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1485 93),(R (R Z5500 u60 60) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2551 113),Z6360,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3260,(R (R Z7336 u24 24) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z926,(R Z4570 u112 112),Z926,Z926⟩,⟨Z1762,(R Z5595 u60 60),Z1762,Z1762⟩,⟨Z2747,Z6608,Z2747,Z2747⟩,⟨Z3501,(R Z7590 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z1127,Z4730,Z1127,Z1127⟩,⟨(R u103 Z2020 103),(R (R Z5733 u96 96) u112 112),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2881,(R Z6856 u108 108),Z2881,Z2881⟩,⟨Z3761,(R Z7705 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4046 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1363,Z5424,Z1363,Z1363⟩,⟨(R u45 Z2332 45),Z6000,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3049,Z7146,Z3049,Z3049⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4489,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1531 93),Z5519,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2588 49),(R Z6424 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3320,(R Z7376 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z981,(R Z4655 u112 112),Z981,Z981⟩,⟨Z1818,Z5636,Z1818,Z1818⟩,⟨(R u102 Z2776 102),Z6680,(R u102 Z2776 102),(R u102 Z2776 102)⟩,⟨Z3582,(R (R Z7617 u64 64) u108 108),Z3582,Z3582⟩⟩,⟨⟨Z1160,(R Z4814 u72 72),Z1160,Z1160⟩,⟨(R u103 Z2062 103),(R Z5749 u96 96),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u113 Z2927 113),(R Z6970 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3811,Z7733,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z7775 u64 64),(R u1 Z18 1)⟩,⟨Z1196,(R (R Z4844 u72 72) u112 112),Z1196,Z1196⟩,⟨Z2159,Z5788,Z2159,Z2159⟩,⟨Z2978,Z7060,Z2978,Z2978⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4362,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1409,(R Z5449 u112 112),Z1409,Z1409⟩,⟨(R u113 Z2507 113),(R Z6180 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7248 u74 74),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4527 u96 96),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5548 u60 60),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6504,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3375,(R Z7532 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4684 u60 60),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1838,Z5670,Z1838,Z1838⟩,⟨Z2822,(R Z6799 u108 108),Z2822,Z2822⟩,⟨Z3644,(R Z7656 u24 24),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3950,Z7803,(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),(R (R Z4865 u60 60) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2229,(R (R Z5854 u60 60) u112 112),Z2229,Z2229⟩,⟨Z2997,Z7104,Z2997,Z2997⟩⟩,⟨⟨(R u78 Z281 78),(R Z4402 u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u84 Z1454 84),Z5488,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u49 Z2524 49),(R Z6248 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3211,(R (R (R Z7277 u64 64) u74 74) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z883,(R (R Z4544 u60 60) u96 96),Z883,Z883⟩,⟨Z1727,(R Z5579 u112 112),Z1727,Z1727⟩,⟨Z2675,Z6560,Z2675,Z2675⟩,⟨Z3463,(R Z7567 u24 24),Z3463,Z3463⟩⟩,⟨⟨Z1091,(R Z4706 u112 112),Z1091,Z1091⟩,⟨(R u102 Z1966 102),Z5703,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6840,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,⟨Z3729,(R (R Z7681 u24 24) u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z88,(R Z4025 u72 72),Z7846,Z88⟩,⟨Z1337,(R (R Z4896 u72 72) u112 112),Z1337,Z1337⟩,⟨(R Z2264 u12 12),(R Z5870 u60 60),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3032,Z7128,Z3032,Z3032⟩⟩,⟨⟨Z366,(R Z4452 u112 112),Z366,Z366⟩,⟨(R u93 Z1490 93),Z5504,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2555 113),(R Z6376 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3292,(R Z7346 u108 108),Z3292,Z3292⟩⟩,⟨⟨(R Z957 u20 20),Z4576,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1786 u39 39),(R Z5604 u96 96),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2757 u38 38),(R Z6632 u108 108),(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨Z3527,Z7599,Z3527,Z3527⟩⟩,⟨⟨Z1135,(R Z4800 u72 72),Z1135,Z1135⟩,⟨(R u103 (R Z2024 u101 101) 103),(R Z5737 u96 96),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2885,(R Z6863 u108 108),Z2885,Z2885⟩,⟨Z3765,Z7709,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4318,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1376,(R Z5428 u60 60),Z1376,Z1376⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6012,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3080,(R Z7156 u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z525 15),(R Z4495 u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1535 93),Z5526,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2602 113),Z6440,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3325,(R Z7396 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4662 u60 60),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1822,(R Z5643 u112 112),Z1822,Z1822⟩,⟨Z2782,Z6696,Z2782,Z2782⟩,⟨Z3591,(R Z7634 u24 24),Z3591,Z3591⟩⟩,⟨⟨(R Z1170 u24 24),(R Z4820 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2110 109),Z5768,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2939 113),(R Z7008 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3821,(R Z7740 u64 64),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R Z7780 u108 108),(R u65 Z22 65)⟩,⟨Z1200,(R (R Z4849 u72 72) u96 96),Z1200,Z1200⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),Z5841,(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨Z2984,Z7085,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z195 1),Z4374,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1413,Z5453,Z1413,Z1413⟩,⟨(R u113 Z2511 113),(R Z6196 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7258 u74 74) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R Z4531 u96 96),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5567 u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u84 Z2661 84),Z6520,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3393,(R Z7538 u64 64),Z3393,Z3393⟩⟩,⟨⟨(R u84 Z1039 84),Z4691,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1850,(R Z5690 u60 60),Z1850,Z1850⟩,⟨(R u103 Z2829 103),(R Z6811 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3663,(R Z7661 u24 24),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3994 u72 72),Z7813,(R u1 Z42 1)⟩,⟨Z1309,(R (R Z4884 u72 72) u112 112),Z1309,Z1309⟩,⟨Z2233,Z5858,Z2233,Z2233⟩,⟨Z3012,(R Z7109 u24 24),Z3012,Z3012⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4411 u60 60),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u29 Z1469 29),Z5492,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2528 49),(R Z6268 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3242,Z7311,Z3242,Z3242⟩⟩,⟨⟨(R Z904 u20 20),(R Z4548 u96 96),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1735 u38 38),Z5583,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2693 49),(R Z6576 u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3488,(R Z7576 u24 24),Z3488,Z3488⟩⟩,⟨⟨Z1114,Z4714,Z1114,Z1114⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),(R Z5710 u96 96),(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨Z2871,Z6846,Z2871,Z2871⟩,⟨Z3735,(R Z7690 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4030 u72 72) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1354 u74 74),(R Z4900 u72 72),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z5964 u74 74),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3037,Z7137,Z3037,Z3037⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4463,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1497 93),Z5508,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2574,Z6392,Z2574,Z2574⟩,⟨(R Z3312 u96 96),Z7362,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u84 Z967 84),Z4582,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u103 Z1796 103),Z5610,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u102 Z2768 102),(R Z6648 u108 108),(R u102 Z2768 102),(R u102 Z2768 102)⟩,⟨Z3536,Z7603,Z3536,Z3536⟩⟩,⟨⟨Z1140,(R Z4806 u72 72),Z1140,Z1140⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z5741 u96 96),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2889,(R (R Z6868 u64 64) u108 108),Z2889,Z2889⟩,⟨Z3773,(R Z7716 u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4328 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1386,(R Z5432 u96 96),Z1386,Z1386⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6028 u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3087,(R Z7207 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z541 76),(R Z4502 u60 60),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1555 29),Z5531,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2612 113),(R Z6456 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3331,(R Z7503 u24 24),Z3331,Z3331⟩⟩,⟨⟨(R u84 Z1023 84),Z4671,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1826,(R Z5653 u96 96),Z1826,Z1826⟩,⟨Z2796,(R Z6712 u64 64),Z2796,Z2796⟩,⟨Z3614,(R Z7638 u24 24),Z3614,Z3614⟩⟩,⟨⟨Z1177,(R Z4825 u72 72),Z1177,Z1177⟩,⟨(R u109 Z2122 109),Z5773,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2953,(R Z7035 u64 64),Z2953,Z2953⟩,⟨Z3826,(R Z7748 u108 108),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3845,(R (R Z7753 u64 64) u108 108),(R u1 Z8 1)⟩,⟨Z1183,(R Z4834 u72 72),Z1183,Z1183⟩,⟨Z2149,(R Z5781 u112 112),Z2149,Z2149⟩,⟨(R Z2968 u60 60),(R Z7044 u74 74),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z163 u12 12),(R Z4350 u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1400,Z5439,Z1400,Z1400⟩,⟨(R u49 Z2493 49),Z6116,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3099 u108 108),(R (R Z7229 u24 24) u74 74),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z554,Z4510,Z554,Z554⟩,⟨(R u29 Z1566 29),(R Z5538 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2617 113),(R Z6476 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3341,Z7514,Z3341,Z3341⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4676 u112 112),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1831,(R (R Z5660 u60 60) u96 96),Z1831,Z1831⟩,⟨Z2815,(R (R Z6763 u64 64) u74 74),Z2815,Z2815⟩,⟨Z3619,(R Z7644 u24 24),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,Z7789,(R u65 Z29 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R (R Z4856 u60 60) u72 72) u96 96),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2199,(R Z5847 u60 60),Z2199,Z2199⟩,⟨Z2989,Z7097,Z2989,Z2989⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z4381,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R u84 Z1441 84),(R Z5460 u96 96),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u113 Z2516 113),(R Z6216 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3182 u64 64),(R (R Z7264 u64 64) u74 74),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4537 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5572 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2668,Z6535,Z2668,Z2668⟩,⟨Z3417,Z7543,Z3417,Z3417⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z4697 u60 60) u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1867,Z5696,Z1867,Z1867⟩,⟨Z2835,(R (R Z6828 u24 24) u64 64),Z2835,Z2835⟩,⟨Z3710,(R (R Z7667 u24 24) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4008 u72 72) u96 96),(R Z7821 u108 108),(R u65 Z62 65)⟩,⟨Z1321,(R (R Z4889 u72 72) u112 112),Z1321,Z1321⟩,⟨(R Z2239 u108 108),(R (R Z5863 u60 60) u112 112),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3021 u60 60),(R Z7116 u24 24),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u15 Z314 15),Z4422,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u29 Z1477 29),Z5497,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2548,(R Z6292 u64 64),Z2548,Z2548⟩,⟨Z3255,(R Z7332 u24 24),Z3255,Z3255⟩⟩,⟨⟨(R u84 Z922 84),Z4564,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u102 Z1751 102),Z5588,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2734,Z6596,Z2734,Z2734⟩,⟨Z3496,(R Z7587 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4726 u60 60),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2011 103),(R Z5715 u96 96),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2877,Z6853,Z2877,Z2877⟩,⟨Z3758,Z7701,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4039 u60 60) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1359 u74 74),Z5419,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u109 Z2323 109),Z5988,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3046,Z7143,Z3046,Z3046⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z4476,(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u29 Z1505 29),(R Z5516 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2579 49),Z6412,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3317,(R Z7369 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z972 84),Z4651,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u103 Z1809 103),Z5615,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2773,Z6668,Z2773,Z2773⟩,⟨Z3574,Z7609,Z3574,Z3574⟩⟩,⟨⟨Z1146,(R Z4811 u72 72),Z1146,Z1146⟩,⟨Z2050,(R (R Z5746 u96 96) u112 112),Z2050,Z2050⟩,⟨(R u49 Z2902 49),(R Z6931 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩,⟨Z3797,(R Z7726 u64 64),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,Z7770,(R u1 Z12 1)⟩,⟨Z1191,(R (R Z4838 u72 72) u96 96),Z1191,Z1191⟩,⟨Z2156,Z5785,Z2156,Z2156⟩,⟨Z2973,(R Z7056 u24 24),Z2973,Z2973⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z4354,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1406,(R Z5443 u96 96),Z1406,Z1406⟩,⟨(R u49 Z2502 49),Z6148,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3104 u108 108),(R Z7240 u74 74),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4515 u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1590 93),Z5544,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6492 u24 24) u64 64),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3357,(R Z7524 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u84 Z1032 84),Z4680,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1835,(R Z5667 u112 112),Z1835,Z1835⟩,⟨(R u103 Z2819 103),Z6796,(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3639,(R Z7652 u24 24),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R Z7800 u108 108),(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),(R Z4862 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2210 u47 47),(R Z5851 u60 60),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2994,Z7101,Z2994,Z2994⟩⟩,⟨⟨(R Z268 u14 14),Z4397,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1448 84),(R Z5468 u112 112),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u113 Z2521 113),(R (R Z6232 u64 64) u74 74),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3207 u110 110),(R (R Z7271 u64 64) u74 74),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4541 u60 60) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5576,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2672 84),Z6548,(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3430,(R (R Z7551 u64 64) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4702 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z5700 u112 112),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2846,Z6836,Z2846,Z2846⟩,⟨Z3724,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4022 u72 72),Z7835,(R u65 Z68 65)⟩,⟨Z1328,(R Z4893 u72 72),Z1328,Z1328⟩,⟨Z2244,(R (R Z5867 u60 60) u112 112),Z2244,Z2244⟩,⟨Z3029,Z7120,Z3029,Z3029⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4443,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1486 93),(R Z5501 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2552 113),Z6364,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3261,(R Z7341 u24 24),Z3261,Z3261⟩⟩,⟨⟨Z927,(R Z4571 u112 112),Z927,Z927⟩,⟨Z1765,(R Z5598 u96 96),Z1765,Z1765⟩,⟨Z2749,Z6612,Z2749,Z2749⟩,⟨Z3503,(R Z7596 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z1132,Z4731,Z1132,Z1132⟩,⟨(R u103 Z2021 103),(R Z5734 u96 96),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2882,Z6857,Z2882,Z2882⟩,⟨Z3762,Z7706,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4047 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1368,Z5425,Z1368,Z1368⟩,⟨(R u45 Z2335 45),(R Z6003 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3050,Z7148,Z3050,Z3050⟩⟩,⟨⟨(R Z483 u12 12),Z4492,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5521 u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2589 49),Z6428,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3321,(R Z7377 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z988,(R Z4656 u112 112),Z988,Z988⟩,⟨Z1819,(R Z5638 u112 112),Z1819,Z1819⟩,⟨(R u102 Z2777 102),Z6684,(R u102 Z2777 102),(R u102 Z2777 102)⟩,⟨Z3585,Z7625,Z3585,Z3585⟩⟩,⟨⟨Z1161,(R (R Z4815 u72 72) u96 96),Z1161,Z1161⟩,⟨(R u102 Z2068 102),(R (R Z5750 u60 60) u96 96),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u113 Z2928 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3813,(R Z7734 u108 108),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R Z7776 u108 108),(R u65 Z19 65)⟩,⟨Z1197,(R Z4845 u72 72),Z1197,Z1197⟩,⟨Z2170,(R Z5838 u112 112),Z2170,Z2170⟩,⟨Z2979,Z7062,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z182 76),Z4363,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1410,Z5450,Z1410,Z1410⟩,⟨(R u113 Z2508 113),(R Z6184 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7250 u74 74) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u78 (R (R Z722 u74 74) u77 77) 78) u110 110),(R Z4528 u96 96),(R (R u78 (R (R Z722 u74 74) u77 77) 78) u110 110),(R (R u78 (R (R Z722 u74 74) u77 77) 78) u110 110)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5549,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6508 u108 108),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3384,Z7533,Z3384,Z3384⟩⟩,⟨⟨(R u84 Z1036 84),Z4685,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1845,Z5671,Z1845,Z1845⟩,⟨(R u103 Z2823 103),(R Z6805 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3647,(R Z7657 u24 24),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3959,Z7804,(R u1 Z38 1)⟩,⟨(R u93 Z1299 93),(R Z4866 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2230,(R Z5855 u112 112),Z2230,Z2230⟩,⟨Z2998,Z7105,Z2998,Z2998⟩⟩,⟨⟨(R u102 (R u78 Z282 78) 102),(R Z4403 u112 112),(R u102 (R u78 Z282 78) 102),(R u102 (R u78 Z282 78) 102)⟩,⟨(R u76 Z1455 76),(R Z5489 u112 112),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u49 Z2525 49),Z6252,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7285 u74 74),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z900,(R Z4545 u96 96),Z900,Z900⟩,⟨Z1732,(R Z5580 u112 112),Z1732,Z1732⟩,⟨Z2681,Z6564,Z2681,Z2681⟩,⟨Z3464,(R Z7569 u24 24),Z3464,Z3464⟩⟩,⟨⟨Z1095,(R Z4707 u112 112),Z1095,Z1095⟩,⟨(R u102 Z1969 102),Z5704,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6841 u108 108),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3730,(R (R Z7686 u24 24) u64 64),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4026 u72 72),(R Z7848 u64 64),(R u1 Z89 1)⟩,⟨Z1342,(R (R Z4897 u72 72) u112 112),Z1342,Z1342⟩,⟨(R (R Z2265 u12 12) u60 60),Z5871,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3033,(R Z7130 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4456,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1492 93),Z5505,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2556 113),Z6380,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3295,(R Z7352 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R Z958 u20 20),(R Z4578 u60 60),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1788 u39 39),(R (R Z5605 u60 60) u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2762,(R Z6636 u108 108),Z2762,Z2762⟩,⟨Z3528,Z7600,Z3528,Z3528⟩⟩,⟨⟨Z1136,(R Z4801 u72 72),Z1136,Z1136⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R Z5738 u96 96) u112 112),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2886,(R Z6865 u108 108),Z2886,Z2886⟩,⟨Z3767,(R Z7711 u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4320,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1380,Z5429,Z1380,Z1380⟩,⟨Z2446,Z6016,Z2446,Z2446⟩,⟨Z3082,(R (R Z7157 u64 64) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z530 15),(R Z4496 u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5527 u112 112),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2603 113),Z6444,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3326,Z7492,Z3326,Z3326⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4663 u60 60),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1823,(R (R Z5644 u60 60) u112 112),Z1823,Z1823⟩,⟨Z2787,(R Z6700 u64 64),Z2787,Z2787⟩,⟨Z3595,(R Z7635 u24 24),Z3595,Z3595⟩⟩,⟨⟨(R Z1172 u24 24),(R (R Z4821 u72 72) u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2115 109),(R Z5769 u112 112),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,(R Z7016 u108 108),Z2942,Z2942⟩,⟨Z3822,(R Z7741 u108 108),Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R (R Z7781 u64 64) u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z1228 84),(R (R Z4852 u72 72) u96 96),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),Z5842,(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨Z2985,Z7086,Z2985,Z2985⟩⟩,⟨⟨(R u1 Z207 1),Z4375,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1414,(R Z5454 u96 96),Z1414,Z1414⟩,⟨(R u113 Z2512 113),(R Z6200 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3158,(R Z7259 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R Z4532 u96 96),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5568,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2662,Z6524,Z2662,Z2662⟩,⟨Z3395,(R Z7539 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u84 Z1040 84),Z4692,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1854,Z5691,Z1854,Z1854⟩,⟨(R u103 Z2830 103),(R Z6817 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3665,(R Z7663 u24 24),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3998 u72 72),(R Z7816 u64 64),(R u1 Z43 1)⟩,⟨Z1310,(R Z4885 u72 72),Z1310,Z1310⟩,⟨Z2235,Z5859,Z2235,Z2235⟩,⟨Z3016,(R Z7110 u24 24),Z3016,Z3016⟩⟩,⟨⟨Z300,Z4414,Z300,Z300⟩,⟨(R u29 Z1470 29),Z5493,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2529 49),Z6272,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3243,Z7312,Z3243,Z3243⟩⟩,⟨⟨(R Z905 u20 20),(R Z4550 u96 96),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1736,(R Z5584 u60 60),Z1736,Z1736⟩,⟨(R u113 Z2708 113),Z6580,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3489,(R (R Z7577 u24 24) u64 64),Z3489,Z3489⟩⟩,⟨⟨(R Z1116 u24 24),Z4718,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R Z5711 u96 96),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z2873,(R Z6847 u64 64),Z2873,Z2873⟩,⟨Z3737,(R Z7696 u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4031 u72 72) u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1355,(R (R Z4901 u60 60) u72 72),Z1355,Z1355⟩,⟨(R u45 Z2300 45),Z5968,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3038,(R Z7138 u108 108),Z3038,Z3038⟩⟩,⟨⟨Z406,Z4468,Z406,Z406⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5510 u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2575,Z6396,Z2575,Z2575⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7363 u108 108),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u84 Z968 84),Z4583,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1797 103),Z5611,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2769,(R (R Z6652 u64 64) u108 108),Z2769,Z2769⟩,⟨Z3538,(R Z7604 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z1142,(R Z4807 u72 72),Z1142,Z1142⟩,⟨Z2030,(R Z5742 u96 96),Z2030,Z2030⟩,⟨Z2890,Z6871,Z2890,Z2890⟩,⟨Z3774,(R (R Z7717 u64 64) u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z141,Z4332,Z141,Z141⟩,⟨Z1388,Z5433,Z1388,Z1388⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z6036 u74 74),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3089,(R (R Z7214 u64 64) u74 74),Z3089,Z3089⟩⟩,⟨⟨(R u76 Z542 76),(R Z4503 u60 60),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5532 u96 96),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2613 113),(R Z6460 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3332,(R Z7504 u24 24),Z3332,Z3332⟩⟩,⟨⟨(R u84 Z1024 84),Z4672,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1827,(R Z5656 u96 96),Z1827,Z1827⟩,⟨Z2802,(R Z6730 u64 64),Z2802,Z2802⟩,⟨Z3615,(R Z7640 u24 24),Z3615,Z3615⟩⟩,⟨⟨Z1179,(R (R Z4827 u72 72) u96 96),Z1179,Z1179⟩,⟨Z2133,Z5775,Z2133,Z2133⟩,⟨Z2964,(R Z7037 u74 74),Z2964,Z2964⟩,⟨Z3829,(R Z7749 u108 108),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3847,Z7761,(R u1 Z9 1)⟩,⟨Z1184,(R (R Z4835 u60 60) u72 72),Z1184,Z1184⟩,⟨Z2150,(R Z5782 u112 112),Z2150,Z2150⟩,⟨(R Z2969 u60 60),(R Z7045 u74 74),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4351 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1401,(R Z5440 u60 60),Z1401,Z1401⟩,⟨(R u49 Z2494 49),Z6120,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3101 u108 108),(R (R Z7230 u24 24) u74 74),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z564 u79 79),Z4511,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5539 u60 60) u96 96),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2626,(R Z6480 u24 24),Z2626,Z2626⟩,⟨Z3351,(R Z7521 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u84 Z1029 84),Z4677,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1832,(R Z5661 u96 96),Z1832,Z1832⟩,⟨(R u103 Z2816 103),Z6766,(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3620,(R (R Z7645 u24 24) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,Z7792,(R u65 Z30 65)⟩,⟨Z1254,(R (R Z4857 u72 72) u96 96),Z1254,Z1254⟩,⟨Z2203,Z5848,Z2203,Z2203⟩,⟨Z2990,Z7098,Z2990,Z2990⟩⟩,⟨⟨Z247,Z4382,Z247,Z247⟩,⟨(R u76 Z1442 76),(R (R Z5461 u60 60) u96 96),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u113 Z2517 113),(R Z6220 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3195,(R Z7266 u74 74),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4538 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5573,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2669 84),Z6536,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3418,Z7544,Z3418,Z3418⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z4698 u60 60) u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1868 u108 108),Z5697,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2840,Z6829,Z2840,Z2840⟩,⟨Z3715,(R (R Z7669 u24 24) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4010 u72 72),(R (R Z7822 u64 64) u108 108),(R u65 Z64 65)⟩,⟨Z1322,(R Z4890 u72 72),Z1322,Z1322⟩,⟨(R Z2240 u108 108),(R Z5864 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3023 u60 60),(R (R Z7117 u24 24) u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4427 u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5498,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2549 113),Z6352,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3258,(R Z7334 u24 24),Z3258,Z3258⟩⟩,⟨⟨(R u84 Z923 84),Z4567,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u102 Z1755 102),Z5592,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2743,(R Z6600 u64 64),Z2743,Z2743⟩,⟨Z3498,Z7588,Z3498,Z3498⟩⟩,⟨⟨Z1124,(R Z4727 u60 60),Z1124,Z1124⟩,⟨(R u103 Z2012 103),(R Z5716 u96 96),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2879,Z6854,Z2879,Z2879⟩,⟨Z3759,Z7703,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4042 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1360,(R Z5420 u96 96),Z1360,Z1360⟩,⟨(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110),Z5992,(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110),(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u110 110)⟩,⟨Z3047,(R Z7144 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z479,Z4487,Z479,Z479⟩,⟨(R u29 Z1507 29),Z5517,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2586 49),Z6416,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3318,Z7371,Z3318,Z3318⟩⟩,⟨⟨Z979,Z4652,Z979,Z979⟩,⟨(R u103 Z1810 103),Z5616,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u102 Z2774 102),(R Z6672 u64 64),(R u102 Z2774 102),(R u102 Z2774 102)⟩,⟨Z3575,(R Z7611 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z1147,(R Z4812 u72 72),Z1147,Z1147⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z5747 u60 60) u96 96),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u49 Z2908 49),Z6951,(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z3799,(R Z7729 u64 64),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3855,Z7772,(R u1 Z15 1)⟩,⟨Z1193,(R Z4842 u72 72),Z1193,Z1193⟩,⟨Z2157,(R Z5786 u60 60),Z2157,Z2157⟩,⟨Z2975,Z7057,Z2975,Z2975⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R Z4358 u60 60),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1407,Z5447,Z1407,Z1407⟩,⟨(R u49 Z2505 49),Z6152,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3105,(R Z7245 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4516 u96 96),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1592 93),(R Z5546 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2651 u20 20),Z6496,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3359,(R Z7530 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4682 u60 60),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1836,Z5668,Z1836,Z1836⟩,⟨Z2820,Z6797,Z2820,Z2820⟩,⟨Z3641,(R (R Z7653 u24 24) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R Z7801 u108 108),Z35⟩,⟨(R u93 Z1287 93),(R (R Z4863 u72 72) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2211 u47 47),Z5852,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z2995,Z7102,Z2995,Z2995⟩⟩,⟨⟨(R Z270 u38 38),Z4398,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u76 Z1449 76),(R Z5470 u60 60),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2522,Z6240,Z2522,Z2522⟩,⟨(R Z3208 u110 110),(R (R Z7272 u74 74) u108 108),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4542 u60 60) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5577 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2673 84),Z6552,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3460,Z7559,Z3460,Z3460⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4703 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1962 102),(R Z5701 u112 112),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2852,(R Z6838 u64 64),Z2852,Z2852⟩,⟨Z3725,(R Z7679 u24 24),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4023 u72 72),(R Z7841 u64 64),(R u65 Z71 65)⟩,⟨Z1329,(R (R Z4894 u72 72) u112 112),Z1329,Z1329⟩,⟨Z2247,(R Z5868 u112 112),Z2247,Z2247⟩,⟨Z3030,(R Z7121 u108 108),Z3030,Z3030⟩⟩,⟨⟨Z354,(R Z4450 u112 112),Z354,Z354⟩,⟨(R u93 Z1488 93),(R Z5502 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2553 113),Z6368,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3263,(R (R Z7342 u24 24) u64 64),Z3263,Z3263⟩⟩,⟨⟨Z934,(R Z4572 u112 112),Z934,Z934⟩,⟨Z1773,(R Z5602 u96 96),Z1773,Z1773⟩,⟨Z2752,Z6620,Z2752,Z2752⟩,⟨Z3505,Z7597,Z3505,Z3505⟩⟩,⟨⟨Z1133,Z4732,Z1133,Z1133⟩,⟨(R u103 Z2022 103),(R (R Z5735 u60 60) u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2883,Z6860,Z2883,Z2883⟩,⟨Z3763,Z7707,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4048 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1369,(R Z5426 u112 112),Z1369,Z1369⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6004 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3051,Z7150,Z3051,Z3051⟩⟩,⟨⟨Z512,(R Z4493 u112 112),Z512,Z512⟩,⟨(R u93 Z1533 93),Z5522,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2590 49),Z6432,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3323,(R (R Z7382 u64 64) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u84 Z1016 84),Z4659,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1820,Z5641,Z1820,Z1820⟩,⟨Z2778,(R Z6688 u64 64),Z2778,Z2778⟩,⟨Z3586,(R Z7631 u64 64),Z3586,Z3586⟩⟩,⟨⟨Z1167,(R Z4816 u72 72),Z1167,Z1167⟩,⟨Z2083,(R (R Z5751 u60 60) u96 96),Z2083,Z2083⟩,⟨(R u113 Z2933 113),Z6989,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3818,Z7735,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R Z7778 u108 108),(R u65 Z20 65)⟩,⟨Z1198,(R (R Z4846 u60 60) u72 72),Z1198,Z1198⟩,⟨(R (R Z2183 u108 108) u110 110),Z5839,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z2982,Z7064,Z2982,Z2982⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4366,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1411,(R Z5451 u60 60),Z1411,Z1411⟩,⟨(R u113 Z2509 113),(R (R Z6188 u24 24) u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7256 u64 64) u74 74),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4529 u96 96),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5550,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2659,Z6512,Z2659,Z2659⟩,⟨Z3385,Z7535,Z3385,Z3385⟩⟩,⟨⟨(R u84 Z1037 84),Z4686,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1847,(R Z5688 u112 112),Z1847,Z1847⟩,⟨(R u103 Z2827 103),Z6808,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3649,(R (R Z7659 u24 24) u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3990 u72 72),Z7805,(R u1 Z39 1)⟩,⟨Z1304,(R Z4867 u72 72),Z1304,Z1304⟩,⟨Z2231,(R Z5856 u112 112),Z2231,Z2231⟩,⟨Z2999,(R Z7107 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z290 78),(R Z4404 u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z5490,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u49 Z2526 49),Z6256,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7291 u64 64) u74 74),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z901,(R Z4546 u96 96),Z901,Z901⟩,⟨(R Z1733 u38 38),(R Z5581 u60 60),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2682 49),(R Z6568 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3465,(R Z7570 u24 24),Z3465,Z3465⟩⟩,⟨⟨Z1101,(R Z4708 u112 112),Z1101,Z1101⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),(R Z5705 u60 60),(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6842,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3732,(R (R Z7687 u24 24) u64 64),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4027 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1348,(R (R Z4898 u60 60) u72 72),Z1348,Z1348⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z5872 u60 60),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3034,Z7131,Z3034,Z3034⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4458 u60 60),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),(R Z5506 u60 60),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2557 113),Z6384,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3301,Z7353,Z3301,Z3301⟩⟩,⟨⟨(R Z959 u20 20),(R Z4579 u60 60),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1789,(R Z5606 u96 96),Z1789,Z1789⟩,⟨(R u102 Z2763 102),(R Z6640 u108 108),(R u102 Z2763 102),(R u102 Z2763 102)⟩,⟨Z3531,Z7601,Z3531,Z3531⟩⟩,⟨⟨Z1137,(R (R Z4802 u72 72) u96 96),Z1137,Z1137⟩,⟨(R u103 (R Z2026 u101 101) 103),(R Z5739 u96 96),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2887,(R Z6866 u108 108),Z2887,Z2887⟩,⟨Z3769,(R Z7712 u108 108),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4322,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1382,Z5430,Z1382,Z1382⟩,⟨(R (R Z2456 u47 47) u64 64),Z6020,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3083,Z7165,Z3083,Z3083⟩⟩,⟨⟨(R u15 Z531 15),Z4498,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1553,(R Z5529 u60 60),Z1553,Z1553⟩,⟨(R u113 Z2604 113),(R Z6448 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3327,Z7493,Z3327,Z3327⟩⟩,⟨⟨(R u84 Z1021 84),Z4666,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1824,(R Z5645 u112 112),Z1824,Z1824⟩,⟨Z2789,Z6704,Z2789,Z2789⟩,⟨Z3596,(R (R Z7636 u24 24) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R Z1173 u24 24),(R (R Z4823 u60 60) u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2116 109),Z5770,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,(R (R Z7021 u64 64) u108 108),Z2946,Z2946⟩,⟨Z3823,Z7742,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,Z7783,(R u65 Z26 65)⟩,⟨Z1231,(R (R Z4853 u72 72) u96 96),Z1231,Z1231⟩,⟨Z2189,(R Z5843 u112 112),Z2189,Z2189⟩,⟨Z2986,Z7087,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z221 65),(R Z4377 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5457 u96 96),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u113 Z2513 113),(R Z6204 u74 74),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3176,(R Z7261 u74 74),Z3176,Z3176⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R Z4534 u96 96) u112 112),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5569 u60 60),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u84 Z2663 84),Z6528,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3397,Z7540,Z3397,Z3397⟩⟩,⟨⟨(R u84 Z1041 84),(R Z4694 u112 112),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1856,Z5692,Z1856,Z1856⟩,⟨Z2831,(R Z6819 u24 24),Z2831,Z2831⟩,⟨Z3668,(R Z7664 u24 24),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4002 u72 72),(R Z7818 u108 108),(R u1 Z44 1)⟩,⟨Z1311,(R (R Z4886 u60 60) u72 72),Z1311,Z1311⟩,⟨(R Z2236 u108 108),(R Z5860 u60 60),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3017,(R (R Z7111 u24 24) u108 108),Z3017,Z3017⟩⟩,⟨⟨(R u15 Z302 15),Z4415,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u29 Z1472 29),(R Z5494 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2530 49),Z6276,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3244,(R Z7320 u24 24),Z3244,Z3244⟩⟩,⟨⟨(R Z906 u20 20),(R Z4551 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1737 u38 38),(R Z5585 u60 60),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2714 113),Z6584,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3491,Z7579,Z3491,Z3491⟩⟩,⟨⟨(R Z1117 u24 24),Z4719,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2008 103),(R (R Z5712 u96 96) u112 112),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2874,Z6848,Z2874,Z2874⟩,⟨Z3739,Z7697,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4032 u72 72) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1356 u74 74),(R (R Z4902 u60 60) u72 72),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z5976,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3042,Z7139,Z3042,Z3042⟩⟩,⟨⟨(R u1 Z408 1),(R Z4469 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),Z5511,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2576 49),(R Z6400 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7364,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u84 Z969 84),Z4584,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u103 Z1798 103),(R Z5612 u112 112),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u102 Z2770 102),Z6656,(R u102 Z2770 102),(R u102 Z2770 102)⟩,⟨Z3540,(R Z7605 u108 108),Z3540,Z3540⟩⟩,⟨⟨Z1143,(R (R Z4808 u72 72) u112 112),Z1143,Z1143⟩,⟨Z2047,(R (R Z5743 u96 96) u112 112),Z2047,Z2047⟩,⟨Z2891,Z6876,Z2891,Z2891⟩,⟨Z3780,Z7720,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z148,Z4343,Z148,Z148⟩,⟨Z1394,Z5436,Z1394,Z1394⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6052,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3091,(R Z7218 u74 74),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z546 76),(R Z4504 u60 60),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1557 29),(R Z5535 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2614 113),(R Z6464 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3335,(R (R Z7505 u24 24) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4673 u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1828,(R Z5657 u96 96),Z1828,Z1828⟩,⟨Z2809,(R Z6736 u24 24),Z2809,Z2809⟩,⟨Z3616,(R Z7641 u24 24),Z3616,Z3616⟩⟩,⟨⟨Z1180,(R Z4831 u72 72),Z1180,Z1180⟩,⟨Z2136,(R Z5776 u60 60),Z2136,Z2136⟩,⟨Z2965,(R Z7040 u74 74),Z2965,Z2965⟩,⟨Z3830,(R Z7750 u108 108),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33576 ok33576)
