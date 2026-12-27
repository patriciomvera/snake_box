import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s37731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050849) (lf 1153049057485979662) (lf 57349)) (node (lf 125905692565637) (lf 15033172003) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292335) (lf 9372080982320913285148) (lf 12819292335) (lf 12819292335)) (node (lf 794719) (lf 698140415546802196) (lf 794719) (lf 794719))) (node (node (lf 40134926082057) (lf 3473717) (lf 7674728322658879438870) (lf 40134926082057)) (node (lf 24741897609229) (lf 864791194952532022) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 116561923440716) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 11007123492) (lf 16443547813) (lf 16443547813))) (node (node (lf 114358739894408) (lf 3490145) (lf 130852890460196) (lf 114358739894408)) (node (lf 134702591025301) (lf 85772107743256) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448841) (lf 8264961095818015064110) (lf 5436448841) (lf 5436448841)) (node (lf 8523735147) (lf 891820483057057819) (lf 8523735147) (lf 8523735147))) (node (node (lf 18143619768329) (lf 1008895936929988632) (lf 8560226100085774745656) (lf 18143619768329)) (node (lf 106115288604825) (lf 7822338305145354944536) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101255833) (lf 9371909876321398472788) (lf 15101255833) (lf 15101255833)) (node (lf 140204310323415) (lf 6789077433839769534472) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1597579) (lf 3383707) (lf 1062930883167911956) (lf 1597579)) (node (lf 127005875314855) (lf 918826693899681832) (lf 127005875314855) (lf 127005875314855)) (node (lf 1153027620231151800) (lf 105564659515436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321425) (lf 1130531059751780372) (lf 15101321425) (lf 15101321425))) (node (node (lf 11342651529) (lf 3473729) (lf 11140382752) (lf 11342651529)) (node (lf 1062952877763674252) (lf 1008911880586788928) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107132035209) (lf 7527046293573482151976) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 1130512369261789222) (lf 16577847527) (lf 16577847527))) (node (node (lf 46731190542357) (lf 3178869) (lf 8560118003799113007142) (lf 46731190542357)) (node (lf 65424633159703) (lf 109961363914776) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430150867) (lf 9371765743541136310324) (lf 14430150867) (lf 14430150867)) (node (lf 202317522337872) (lf 936857579513495579) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 10268876937) (lf 864780749122306076) (lf 1153049061109858372) (lf 10268876937)) (node (lf 1564861) (lf 116558702215196) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 1130493675550572552) (lf 761931) (lf 761931)) (node (lf 17248985273) (lf 140746615422984) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 7305793440084505690132) (lf 10000343173)) (node (lf 57727112241161) (lf 918841537910636588) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 138550143057966) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 1130534358420930582) (lf 1990885) (lf 1990885))) (node (node (lf 9887797112474035109892) (lf 3440973) (lf 1044936275599491104) (lf 9887797112474035109892)) (node (lf 8781505959233624260750) (lf 1144024264971190339) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 9298167911833444024360) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 13288824902) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235077) (lf 3506557) (lf 127556503011396) (lf 117108257235077)) (node (lf 9076653869361651826838) (lf 6715389545532692463640) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295916741) (lf 7379562420672666271798) (lf 14295916741) (lf 14295916741)) (node (lf 13724904574675183108148) (lf 1071971070926241872) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 121506572181645) (lf 1144021518205829148) (lf 1153052362329145452) (lf 121506572181645)) (node (lf 1548349) (lf 8264925057125391384604) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 1130537656016338952) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 129751499767816) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 1044917583901622294) (lf 2617368583)) (node (lf 1044936279962468516) (lf 819754092724666420) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1035937878814244998) (lf 123157516910646) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258181) (lf 107762541953056) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093893) (lf 3359063) (lf 1071986461069115424) (lf 112710479093893)) (node (lf 64324987412501) (lf 963886881576763476) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854109071898132676) (lf 9371810775139363586092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 2097307) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615582834835) (lf 878296495538143256) (lf 17181769832) (lf 100615582834835)) (node (lf 106115288719541) (lf 7527082313574408159256) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104422856248672278) (lf 7896161332227578953792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826975031351) (lf 1130538762373087342) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1400995) (lf 13087719478) (lf 1400995) (lf 1400995)) (node (lf 12685058205) (lf 8265006121918684200988) (lf 12685058205) (lf 12685058205)) (node (lf 8389369933) (lf 1044920335097200652) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902398014) (lf 9076842994153359736840) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1157564759124213952) (lf 7231799298206673846292) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 16912769148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 100066832859176) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 137998641659924) (lf 1040479) (lf 1040479))) (node (node (lf 79791760605869319544422404) (lf 3424567) (lf 8560226081394077073430) (lf 79791760605869319544422404)) (node (lf 11068532865973856059428) (lf 1008906383028650038) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035271) (lf 139651667968076) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 1130511269615927332) (lf 7449944167) (lf 7449944167))) (node (node (lf 1543675923) (lf 3195235) (lf 8560118002699601379364) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 7084252369413516525592) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 663625) (lf 9371846805035894243374) (lf 663625) (lf 663625)) (node (lf 139654017663206) (lf 936856480001851419) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 31338296188949) (lf 1143997876692082712) (lf 1153052358839484472) (lf 31338296188949)) (node (lf 7084382990303170461848) (lf 8265096191712208519192) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 15101239497) (lf 85221547401228) (lf 15101239497) (lf 15101239497)) (node (lf 17249001717) (lf 8781325793804024987656) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1089541) (lf 3326217) (lf 90169885884436) (lf 1089541)) (node (lf 127005875298439) (lf 1008898686447255592) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 117659287601196) (lf 565315) (lf 565315)) (node (lf 17248821469) (lf 140754333892628) (lf 17248821469) (lf 17248821469))) (node (node (lf 1006739467) (lf 3178821) (lf 12348489760) (lf 1006739467)) (node (lf 61026049777679) (lf 1144021520621748288) (lf 61026049777679) (lf 61026049777679)) (node (lf 630859) (lf 6715425583125804515368) (lf 630859) (lf 630859)) (node (lf 16577781927) (lf 1130533259983028262) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801187861) (lf 3252619) (lf 9003074048749571244070) (lf 46732801187861)) (node (lf 101717107957927) (lf 123155503644696) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929188018558074372242) (lf 9298023803242437673012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 1044943975603830854) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 900805692213452828) (lf 9076734941847163109446) (lf 1269787)) (node (lf 2056381) (lf 139648446742556) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 1130504670667014152) (lf 778315) (lf 778315)) (node (lf 2105577) (lf 8560027915313891016712) (lf 2105577) (lf 2105577)))) (node (node (node (lf 11074117765) (lf 3473693) (lf 7674737328758622568468) (lf 11074117765)) (node (lf 57728185999369) (lf 1008913530458210348) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 109963242962996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 1130538756467507222) (lf 1990887) (lf 1990887))) (node (node (lf 11610988683) (lf 3359055) (lf 936856480001851424) (lf 11610988683)) (node (lf 12282405043) (lf 954875284275494988) (lf 12282405043) (lf 12282405043)) (node (lf 100344827885064449117683724) (lf 7084360466799689891884) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 15570526312) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136348821) (lf 3408255) (lf 127556637229126) (lf 117110136348821)) (node (lf 31339772813353) (lf 7895981166252251250712) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832803989) (lf 8265006136212335362102) (lf 14832803989) (lf 14832803989)) (node (lf 16443662517) (lf 1107999867945271376) (lf 16443662517) (lf 16443662517))) (node (node (lf 990895282651873420) (lf 11544059948) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389140541) (lf 8264952078723155656732) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 698136016963354636) (lf 1728667) (lf 1728667)) (node (lf 14020088513050138345532) (lf 8560117987306438590472) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 9597689991) (lf 3440941) (lf 91269531746326) (lf 9597689991)) (node (lf 1044936279962452104) (lf 900827139937992756) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535120453701) (lf 112163071557696) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 138001997414432) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3490135) (lf 140753863868448) (lf 1171471)) (node (lf 64324987297813) (lf 1135023665269669972) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854107422429315212) (lf 9371864818334892130348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 891813885987192859) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782145171) (lf 819738699561877528) (lf 17181802604) (lf 118209782145171)) (node (lf 106115288719529) (lf 7084369463003828371480) (lf 106115288719529) (lf 106115288719529)) (node (lf 14967038151) (lf 9298122889031309770816) (lf 14967038151) (lf 14967038151)) (node (lf 13798700558169410289718) (lf 140754334679156) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 88253503491431971867082756) (lf 13087801408) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091037) (lf 7822320292945868685340) (lf 16980091037) (lf 16980091037)) (node (lf 15101305037) (lf 85221680873486) (lf 15101305037) (lf 15101305037)) (node (lf 141304358887615) (lf 9003083039456151584776) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 738671705165398036) (lf 1335429)) (node (lf 30239724216359) (lf 17046683715) (lf 30239724216359) (lf 30239724216359)) (node (lf 11806208975238779568160) (lf 116559507521576) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1843297) (lf 16845537300) (lf 1843297) (lf 1843297))) (node (node (lf 11342520455) (lf 3359035) (lf 747687700647411744) (lf 11342520455)) (node (lf 130303739125925) (lf 900827140743299136) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027399365) (lf 139652204838996) (lf 14027399365) (lf 14027399365)) (node (lf 7449927719) (lf 1130537657895387172) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 3211625) (lf 1153052357497307172) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 8264843990133075312664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223437) (lf 9298167915131978907694) (lf 6510223437) (lf 6510223437)) (node (lf 139654017630382) (lf 1130531062973005892) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10330428900450345582600) (lf 13087506460) (lf 9076689904751377694788) (lf 10330428900450345582600)) (node (lf 499739) (lf 92369446043676) (lf 499739) (lf 499739)) (node (lf 1745049) (lf 138005084799003) (lf 1745049) (lf 1745049)) (node (lf 17249001705) (lf 747672307484590088) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4630585349) (lf 3260685) (lf 108861583835156) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 878300894926897196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 98967723868206) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 10403102742) (lf 942181) (lf 942181))) (node (node (lf 13624254603) (lf 3293509) (lf 15570108448) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 954873085252239432) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15772246155) (lf 7527091329569755938856) (lf 15772246155) (lf 15772246155)) (node (lf 7047274569) (lf 1107976778201088038) (lf 7047274569) (lf 7047274569))) (node (node (lf 99516071190675) (lf 3449251) (lf 127555697705016) (lf 99516071190675)) (node (lf 135802505339063) (lf 6641584554839210524696) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135158293) (lf 9298077846437966217268) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 1130537660177088582) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269899) (lf 954852741669879836) (lf 1153051260267364422) (lf 1269899)) (node (lf 2056383) (lf 8264898035527627112476) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 891787497707888648) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153056760913526968) (lf 6789149491433807593480) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 8707800032884510294036) (lf 13221798021)) (node (lf 101716168335497) (lf 1144021519279570988) (lf 101716168335497) (lf 101716168335497)) (node (lf 6912811079) (lf 123157382692916) (lf 6912811079) (lf 6912811079)) (node (lf 1925315) (lf 137999715434528) (lf 1925315) (lf 1925315))) (node (node (lf 112711552835723) (lf 3490127) (lf 936857579513495584) (lf 112711552835723)) (node (lf 16308953267) (lf 1008918473160097859) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082885) (lf 8264952087519248678956) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501035) (lf 16846258284) (lf 8389501035) (lf 8389501035))) (node (node (lf 7822230218758660702340) (lf 3539327) (lf 129756331606096) (lf 7822230218758660702340)) (node (lf 31339772715033) (lf 7527055291976643887128) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704470204565) (lf 9298122883533751631926) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549813) (lf 1130534363923857512) (lf 16980549813) (lf 16980549813))) (node (node (lf 53330676293661) (lf 11677491246) (lf 53330676293661) (lf 53330676293661)) (node (lf 4094009373) (lf 7527091322972686172188) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 85221546655756) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 1153029265873731592) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134610055) (lf 3359023) (lf 130851950936086) (lf 10134610055)) (node (lf 3154468875) (lf 954862087988478004) (lf 3154468875) (lf 3154468875)) (node (lf 44535120453641) (lf 138551351017536) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 138004279394336) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745222791) (lf 3473755) (lf 8560036937906308562980) (lf 11745222791)) (node (lf 93091568025196665124454420) (lf 1144030866671910996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 7449747471) (lf 9298122878036193493036) (lf 7449747471) (lf 7449747471)) (node (lf 1135037413930401964) (lf 1044936279022436408) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 963870386017198226) (lf 900803493190197272) (lf 7305793459875714990136) (lf 963870386017198226)) (node (lf 12416639145) (lf 7822284261949826400280) (lf 12416639145) (lf 12416639145)) (node (lf 16577650839) (lf 9372081002112122585152) (lf 16577650839) (lf 16577650839)) (node (lf 16577880247) (lf 7231790284410349322248) (lf 16577880247) (lf 16577880247))) (node (node (lf 99517413531813) (lf 13691543628) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 9298077833243826683932) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 16845488142) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099197104318) (lf 90169349013516) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 882786895388737556) (lf 1335431)) (node (lf 100617059377319) (lf 810740302842593320) (lf 100617059377319) (lf 100617059377319)) (node (lf 141300197744825) (lf 139649252048936) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348640) (lf 891797948303196180) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 11342520453) (lf 3522875) (lf 1062939679260966944) (lf 11342520453)) (node (lf 130304812884109) (lf 954868679756505152) (lf 130304812884109) (lf 130304812884109)) (node (lf 13490495625) (lf 138553498501216) (lf 13490495625) (lf 13490495625)) (node (lf 16040927463) (lf 16845684774) (lf 16040927463) (lf 16040927463))) (node (node (lf 1220629) (lf 3408241) (lf 129753513033766) (lf 1220629)) (node (lf 65424767508519) (lf 95667712540696) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101206729) (lf 7822239241346715402292) (lf 15101206729) (lf 15101206729)) (node (lf 7449944145) (lf 1107993270875504708) (lf 7449944145) (lf 7449944145))) (node (node (lf 101715094462601) (lf 810737553593761820) (lf 8781587035567761784900) (lf 101715094462601)) (node (lf 516123) (lf 100066027552796) (lf 516123) (lf 516123)) (node (lf 1646745) (lf 1130484879457419272) (lf 1646745) (lf 1646745)) (node (lf 16577798329) (lf 891787497707929608) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2483200005) (lf 3293463) (lf 17181081620) (lf 2483200005)) (node (lf 22542605918217) (lf 878307491996762156) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 112161863598126) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 891797948437413910) (lf 942147) (lf 942147))) (node (node (lf 1155085) (lf 3342663) (lf 16509747232) (lf 1155085)) (node (lf 1071961176664260774) (lf 1008916278633300040) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 42336231399437) (lf 8265060171711282511912) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241449) (lf 12349300792) (lf 15638241449) (lf 15638241449))) (node (node (lf 86321931657349) (lf 3391869) (lf 135252279214136) (lf 86321931657349)) (node (lf 7010591510958326464662) (lf 8264898033328603856920) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262509879316) (lf 8265105214304626065460) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329415221) (lf 140750777180230) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 85837127537679366701088780) (lf 1008895937198424092) (lf 1153049061915164752) (lf 85837127537679366701088780)) (node (lf 1400987) (lf 8264916049926136627228) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 1044920334828765192) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 107761266884616) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 10066591766) (lf 1543577607)) (node (lf 128105521160357) (lf 1008901984982138926) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217821732469624815622) (lf 109963377180726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 1007648) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11611119757) (lf 3424597) (lf 1062963868517138464) (lf 11611119757)) (node (lf 31339638579237) (lf 1135019269370642508) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323589) (lf 9297978762848117375020) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315497005) (lf 16846323828) (lf 7315497005) (lf 7315497005))) (node (node (lf 47832447000599) (lf 10201096216) (lf 17181573200) (lf 47832447000599)) (node (lf 35737953443865) (lf 9371729699350954491928) (lf 35737953443865) (lf 35737953443865)) (node (lf 47834326425623) (lf 7822338327135587500096) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664330421) (lf 140754334580840) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 352291) (lf 12080144436) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 9371765730346996776988) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 16845471756) (lf 6510321693) (lf 6510321693)) (node (lf 9335178535360133824700) (lf 8781587002582412951560) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355901063) (lf 3522863) (lf 7674674279463350894614) (lf 13355901063)) (node (lf 11745452171) (lf 1008905283517022260) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 117661166649416) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 138005219033120) (lf 16443613413) (lf 16443613413))) (node (node (lf 14026924169) (lf 3375457) (lf 108862657576996) (lf 14026924169)) (node (lf 134702322573477) (lf 1144031966183538774) (lf 134702322573477) (lf 134702322573477)) (node (lf 12322920488879407054918) (lf 9372080991117006307372) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 909415) (lf 1130537659237564472) (lf 909415) (lf 909415))) (node (node (lf 1253401) (lf 918841536568459288) (lf 1153029269094957112) (lf 1253401)) (node (lf 12953526453) (lf 9371810764144247308312) (lf 12953526453) (lf 12953526453)) (node (lf 1761493) (lf 9371909871923351961676) (lf 1761493) (lf 1761493)) (node (lf 16577781943) (lf 8781316786604770230280) (lf 16577781943) (lf 16577781943))) (node (node (lf 125906229469349) (lf 14227767363) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341871) (lf 9298122869240100470812) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 936833944174329870) (lf 16980353181) (lf 16980353181)) (node (lf 141304359002305) (lf 9529720846) (lf 141304359002305) (lf 141304359002305)))))) (node (node (node (node (node (lf 155653) (lf 17249050817) (lf 675621310113693716) (lf 155653)) (node (lf 125906229436549) (lf 15033720928) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325175) (lf 94569274638376) (lf 17114325175) (lf 17114325175)) (node (lf 8523620447) (lf 1130485979774369812) (lf 8523620447) (lf 8523620447))) (node (node (lf 9740061028098481635332) (lf 3506485) (lf 8560172038198548529174) (lf 9740061028098481635332)) (node (lf 59926403964965) (lf 878307492667850806) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512069) (lf 117661435084876) (lf 13490512069) (lf 13490512069)) (node (lf 15369543845) (lf 16845668388) (lf 15369543845) (lf 15369543845))) (node (node (lf 13959807116) (lf 3514795) (lf 134151425392676) (lf 13959807116)) (node (lf 103915996881045) (lf 6346382606463792283672) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510223437) (lf 9371765740242601426990) (lf 6510223437) (lf 6510223437)) (node (lf 8523735087) (lf 891820488761327684) (lf 8523735087) (lf 8523735087))) (node (node (lf 31338296188951) (lf 1008913529116033048) (lf 8707800052675719594040) (lf 31338296188951)) (node (lf 12953526441) (lf 7896125281440327368728) (lf 12953526441) (lf 12953526441)) (node (lf 1761481) (lf 9298167936022699835476) (lf 1761481) (lf 1761481)) (node (lf 140204310323383) (lf 7231799291609604079624) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1335443) (lf 3178761) (lf 1071938082556870676) (lf 1335443)) (node (lf 127004935774343) (lf 954855490918711336) (lf 127004935774343) (lf 127004935774343)) (node (lf 140750441922748) (lf 109962706092076) (lf 140750441922748) (lf 140750441922748)) (node (lf 17248821471) (lf 1130537656821645332) (lf 17248821471) (lf 17248821471))) (node (node (lf 13490135177) (lf 3506497) (lf 828753594659684384) (lf 13490135177)) (node (lf 8707709974640019669132) (lf 1135012670153392192) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012041) (lf 8264916056523206393896) (lf 15638012041) (lf 15638012041)) (node (lf 16040911047) (lf 1130517866820010022) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801155093) (lf 3277173) (lf 1153022670817132582) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 112160387203096) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309199059) (lf 7527136372163099492404) (lf 16309199059) (lf 16309199059)) (node (lf 202317388120144) (lf 936857584546742342) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 12416393365) (lf 864776894858919964) (lf 1153051260133146692) (lf 12416393365)) (node (lf 1548467) (lf 117658213859356) (lf 1548467) (lf 1548467)) (node (lf 1007709) (lf 1130494775062216712) (lf 1007709) (lf 1007709)) (node (lf 2007273) (lf 6125057697579801018376) (lf 2007273) (lf 2007273)))) (node (node (node (lf 11074084997) (lf 3375389) (lf 7674728321559367811092) (lf 11074084997)) (node (lf 31338833158153) (lf 954857689941966892) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 139649654702126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 1098963531296833558) (lf 1876163) (lf 1876163))) (node (node (lf 9887797121270128132100) (lf 3457357) (lf 1071957873766367264) (lf 9887797121270128132100)) (node (lf 1466419) (lf 1144024269602144328) (lf 1466419) (lf 1466419)) (node (lf 59928551661581) (lf 9371954888128416448552) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 16845946950) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136316053) (lf 3539325) (lf 129755526299716) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 7084324427007554584600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443416787) (lf 7527136373262611120182) (lf 16443416787) (lf 16443416787)) (node (lf 13724936101521842143284) (lf 1130534362313244752) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 846763051944411276) (lf 11275624488) (lf 1153055660864077932) (lf 846763051944411276)) (node (lf 4362575925) (lf 7379508363183486566428) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 1130538755527983112) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675347548) (lf 17180983304) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 1071939182068498454) (lf 2617434119)) (node (lf 1044928033423917192) (lf 864790095440904244) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8486466154191170060422) (lf 138550679928886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 138001863180320) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 3408215) (lf 1099008059235991584) (lf 112711552835717)) (node (lf 31339638464533) (lf 1008922875703066708) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117504253868195217548) (lf 7896125292435443646508) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127590605) (lf 2097403) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118207768879251) (lf 810737553325326360) (lf 130857722298476) (lf 118207768879251)) (node (lf 101717107974313) (lf 8264952076524132401176) (lf 101717107974313) (lf 101717107974313)) (node (lf 14430134471) (lf 8265096213702441074752) (lf 14430134471) (lf 14430134471)) (node (lf 13798732086116386390102) (lf 140754334629998) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1466531) (lf 12885426211) (lf 1466531) (lf 1466531)) (node (lf 16980091061) (lf 9298023790048298139676) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1130531059214909452) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544365527102) (lf 1153049057083326472) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 7305586274501646270484) (lf 1106053)) (node (lf 8412526037914533249156) (lf 16912449603) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738222010401) (lf 105564391079976) (lf 35738222010401) (lf 35738222010401)) (node (lf 17114603743) (lf 1130493676355878932) (lf 17114603743) (lf 17114603743))) (node (node (lf 9740205152083657170950) (lf 3473719) (lf 1153049058022850582) (lf 9740205152083657170950)) (node (lf 11068532857727317475340) (lf 1135007172595253302) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912455614601) (lf 117661971955796) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986815079) (lf 891802896575283236) (lf 7986815079) (lf 7986815079))) (node (node (lf 10134659219) (lf 3309923) (lf 8707908128071660404772) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 7379400274593406222360) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794705) (lf 8265060175009817395246) (lf 794705) (lf 794705)) (node (lf 1144045712696983726) (lf 936856485035114564) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 31337759285257) (lf 1144021517937393688) (lf 7674737355146901635140) (lf 31337759285257)) (node (lf 516157) (lf 9371900836136794882072) (lf 516157) (lf 516157)) (node (lf 1843413) (lf 137998641618964) (lf 1843413) (lf 1843413)) (node (lf 16577896681) (lf 9076473698983914684424) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 872488965) (lf 3178765) (lf 9002749779680795328532) (lf 872488965)) (node (lf 6715398561535624495238) (lf 1134999476013858856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 581699) (lf 123156845821996) (lf 581699) (lf 581699)) (node (lf 141302345474257) (lf 85222217744406) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5033271307) (lf 3195205) (lf 13153894432) (lf 5033271307)) (node (lf 11142328850567594852390) (lf 918844288233209928) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 614411) (lf 7822230227550390878248) (lf 614411) (lf 614411)) (node (lf 15503777959) (lf 1071947981182058534) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840616371656237074) (lf 3277175) (lf 1153052357631524902) (lf 83418980840616371656237074)) (node (lf 135802102669491) (lf 138548666662936) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 9371810779537410097204) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 1130531063107223622) (lf 16443662547) (lf 16443662547))) (node (node (lf 237595) (lf 900827138327379996) (lf 1153035867104346182) (lf 237595)) (node (lf 1564851) (lf 6641584557038233780252) (lf 1564851) (lf 1564851)) (node (lf 778267) (lf 882780298318929928) (lf 778267) (lf 778267)) (node (lf 17248886969) (lf 8707601867903835865096) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 13221601413) (lf 3490077) (lf 8560181044298291658772) (lf 13221601413)) (node (lf 101716168335525) (lf 1135001675037114412) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172895966150788) (lf 112162266251316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 140747554906134) (lf 1892547) (lf 1892547))) (node (node (lf 13758472331) (lf 3408207) (lf 1044942872669356064) (lf 13758472331)) (node (lf 12148170899) (lf 963882481382768716) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 7527082324569524437036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 16846225512) (lf 15772246187) (lf 15772246187))) (node (node (lf 6641530511650192507012) (lf 3441023) (lf 129755660517446) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 8264916047727113371672) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443416773) (lf 7822338321638029361206) (lf 16443416773) (lf 16443416773)) (node (lf 139104664576181) (lf 1130538760359821392) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8117414155484147122316) (lf 11543273516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 9297969746852769595420) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 698139315498287116) (lf 2056395) (lf 2056395)) (node (lf 114852565098911132447113276) (lf 8781478916191355863048) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 101165136543766) (lf 10134560903)) (node (lf 1400875) (lf 918833290969448500) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 116561118134336) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 114359611818016) (lf 7852564549) (lf 7852564549))) (node (node (lf 3154239495) (lf 3359067) (lf 140753998102560) (lf 3154239495)) (node (lf 93089501971846011145191444) (lf 1135023667417153620) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898083468) (lf 7896161321232462676012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930598604) (lf 891813891691561016) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 118209782145159) (lf 864780748853870616) (lf 135255903092846) (lf 118209782145159)) (node (lf 106115288719513) (lf 8264961083723387158552) (lf 106115288719513) (lf 106115288719513)) (node (lf 14967038103) (lf 9371909865326282195008) (lf 14967038103) (lf 14967038103)) (node (lf 13798732086115580952630) (lf 5534689829625983565832) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 88255274414894044227608610) (lf 13423108168) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808193998979228) (lf 7822338307344378200092) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980386013) (lf 137998239006734) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099734106334) (lf 1153052355618258952) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 747678904554356756) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 17047249022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702560) (lf 117659019165736) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332689952801) (lf 1130504671472320532) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 13490004103) (lf 3391803) (lf 11006148640) (lf 13490004103)) (node (lf 130303739125901) (lf 918839882200670272) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 123159664394326) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798663) (lf 1130538757407031332) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161207443) (lf 3309929) (lf 101166210285606) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 9297861658262689251352) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223433) (lf 9371954891426951331886) (lf 6510223433) (lf 6510223433)) (node (lf 1144045712696983726) (lf 1130533261996294212) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84122774184073) (lf 756694358065217564) (lf 1153030369411907652) (lf 84122774184073)) (node (lf 1007677) (lf 94568469331996) (lf 1007677) (lf 1007677)) (node (lf 1843401) (lf 135250333098102) (lf 1843401) (lf 1843401)) (node (lf 2105591) (lf 9127067656) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409392645) (lf 3162383) (lf 127553281785876) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 819749701120606252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 100067235512366) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 16845553686) (lf 827459) (lf 827459))) (node (node (lf 13624270987) (lf 3342661) (lf 15838576672) (lf 13624270987)) (node (lf 131403384971431) (lf 963880282359513160) (lf 131403384971431) (lf 131403384971431)) (node (lf 1053954476615417994) (lf 7822239234749645635624) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7047028777) (lf 1130538757541249062) (lf 7047028777) (lf 7047028777))) (node (node (lf 117108257235091) (lf 3187075) (lf 129754720993336) (lf 117108257235091)) (node (lf 101717107859607) (lf 7084306412609045069848) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 7896161325630509187124) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 1107994370387132486) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286173) (lf 954870333855924252) (lf 8707908152260916215888) (lf 1286173)) (node (lf 1466539) (lf 9371702679952213475356) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 891797947497889800) (lf 1827037) (lf 1827037)) (node (lf 2056315) (lf 8560036922513145774088) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7231862348606289805445) (lf 3227941) (lf 8707908119275567382548) (lf 7231862348606289805445)) (node (lf 128105521160359) (lf 810743601377476654) (lf 128105521160359) (lf 128105521160359)) (node (lf 6912925767) (lf 138550545711156) (lf 6912925767) (lf 6912925767)) (node (lf 1925283) (lf 137999849668640) (lf 1925283) (lf 1925283))) (node (node (lf 10537246853) (lf 3539279) (lf 1044943972181000224) (lf 10537246853)) (node (lf 16308920467) (lf 1008918479804039244) (lf 16308920467) (lf 16308920467)) (node (lf 114912724082829) (lf 9297969755648862617644) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 15973179502) (lf 8389501029) (lf 8389501029))) (node (node (lf 7822230220957683957892) (lf 734172511369134104) (lf 130855843250256) (lf 7822230220957683957892)) (node (lf 35737953542185) (lf 7822203197156533583896) (lf 35737953542185) (lf 35737953542185)) (node (lf 9003002017000365523092) (lf 9371909859828724056118) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547829) (lf 1108013062084804712) (lf 16443547829) (lf 16443547829))) (node (node (lf 53330676293657) (lf 13087653934) (lf 53330676293657) (lf 53330676293657)) (node (lf 8389107757) (lf 7896026204447548293148) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 738675560435449868) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131196) (lf 7674737322161552801800) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208351879) (lf 3408175) (lf 135249997512726) (lf 11208351879)) (node (lf 11745468587) (lf 954870335466537012) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 139650862661696) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 138004547862560) (lf 16443580645) (lf 16443580645))) (node (node (lf 95667109314694) (lf 3490139) (lf 8707610890496253411364) (lf 95667109314694)) (node (lf 93091568025198314593222676) (lf 1008923977362178134) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5033746447) (lf 9371909854331165917228) (lf 5033746447) (lf 5033746447)) (node (lf 9298226494919463764140) (lf 1130533261190987832) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7896026202252887867526) (lf 900827138058944536) (lf 7674728341350577111096) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 7896071238244798824472) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 7896161338824648720460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 7305577260705321746440) (lf 17114783975) (lf 17114783975))) (node (node (lf 95119098552453) (lf 13690830915) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523358271) (lf 7896161312436369653788) (lf 8523358271) (lf 8523358271)) (node (lf 14832803997) (lf 828747553117241358) (lf 14832803997) (lf 14832803997)) (node (lf 9408965512754617893054) (lf 108861046964236) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 891794094777696276) (lf 1597575)) (node (lf 96218610196615) (lf 819747502097350696) (lf 96218610196615) (lf 96218610196615)) (node (lf 141300197728441) (lf 95669054717996) (lf 141300197728441) (lf 141300197728441)) (node (lf 12986944728738600452128) (lf 1130512368053829652) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 13490004101) (lf 3350935) (lf 1071946878649925664) (lf 13490004101)) (node (lf 846771849111306380) (lf 954870336271843392) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595131529) (lf 139653010145376) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 1130504672680280102) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465171) (lf 3457393) (lf 134151559610406) (lf 29139004465171)) (node (lf 65424767508503) (lf 98966247473176) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159329734856) (lf 7896026217641687826484) (lf 123159329734856) (lf 123159329734856)) (node (lf 7315726417) (lf 1130538759554515012) (lf 7315726417) (lf 7315726417))) (node (node (lf 10268893321) (lf 878300893853155356) (lf 9076734940747651481668) (lf 10268893321)) (node (lf 1007679) (lf 105563585773596) (lf 1007679) (lf 1007679)) (node (lf 1008923978503880856) (lf 698140414741495816) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2023609) (lf 936823494652723208) (lf 2023609) (lf 2023609)))) (node (node (node (lf 4630683653) (lf 3326231) (lf 7231952420594004721684) (lf 4630683653)) (node (lf 57727112241189) (lf 900814494413422636) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 116559910174766) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1130512368188047382) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957888523) (lf 3457353) (lf 2097184) (lf 24740957888523)) (node (lf 1071952929991475342) (lf 1135017068199903304) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928551710733) (lf 9298077839840896450600) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638012073) (lf 16845832248) (lf 15638012073) (lf 15638012073))) (node (node (lf 99516339658901) (lf 3416479) (lf 17181376568) (lf 99516339658901)) (node (lf 9076653869361651925158) (lf 9297915701458217795608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308434414017740820) (lf 9371909858729212428340) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 68727329169461) (lf 140754334302278) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 85837127663781805736280084) (lf 1134996726765027356) (lf 1153051260938453072) (lf 85837127663781805736280084)) (node (lf 2056363) (lf 9297933718055750565916) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 1130531058946473992) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 108860778528776) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 828744798566613014) (lf 2617319431)) (node (lf 128104447385737) (lf 1144009973803499566) (lf 128104447385737) (lf 128104447385737)) (node (lf 127008023044231) (lf 112162400469046) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876069) (lf 2056224) (lf 1876069) (lf 1876069))) (node (node (lf 13758603405) (lf 3473749) (lf 1071971067906097184) (lf 13758603405)) (node (lf 31339638579221) (lf 1144026468625399884) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912724033677) (lf 7822284272944942678060) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 16510050422) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832446984211) (lf 13087473688) (lf 129757942218856) (lf 47832446984211)) (node (lf 11511056563710617616424) (lf 6715425574329711493144) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 65426780905495) (lf 7896125303430559924288) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298262528114529304756) (lf 1130537662727225452) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 417827) (lf 13087703092) (lf 417827) (lf 417827)) (node (lf 12953559197) (lf 7527136358968959959068) (lf 12953559197) (lf 12953559197)) (node (lf 6241820749) (lf 882790748511567884) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 9076734907762302648328) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 8781478923887937257494) (lf 13356032135)) (node (lf 15772016811) (lf 1008905279020490804) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 123158724870216) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 17181138976) (lf 15906676933) (lf 15906676933))) (node (node (lf 14026907785) (lf 3408225) (lf 114360215797796) (lf 14026907785)) (node (lf 103916265447589) (lf 1135030262339436640) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322920488879407054862) (lf 7896017207143898185774) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1040495) (lf 1130538758749208632) (lf 1040495) (lf 1040495))) (node (node (lf 18143619768341) (lf 954852741401444376) (lf 7674737348549831868472) (lf 18143619768341)) (node (lf 101716973658265) (lf 7527172385566955733016) (lf 101716973658265) (lf 101716973658265)) (node (lf 14430150809) (lf 9298167931624653324364) (lf 14430150809) (lf 14430150809)) (node (lf 16577650871) (lf 9002677715489687502856) (lf 16577650871) (lf 16577650871))) (node (node (lf 125905424130181) (lf 14228676692) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575607) (lf 9371909845535072895004) (lf 12953575607) (lf 12953575607)) (node (lf 9298167940976408625308) (lf 1130517865209397262) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249067233) (lf 90169483231246) (lf 17249067233) (lf 17249067233)))))) (node (node (node (node (node (lf 90119) (lf 141304224555201) (lf 82473304375316) (lf 90119)) (node (lf 6641602578041397330052) (lf 15033172035) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 95668786282536) (lf 17114325167) (lf 17114325167)) (node (lf 778327) (lf 81366008160276) (lf 778327) (lf 778327))) (node (node (lf 9740205143286557491204) (lf 3522869) (lf 7674737329858134196246) (lf 9740205143286557491204)) (node (lf 59926403915789) (lf 900827140072210486) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 123158993305676) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041038983332) (lf 1130504672546062372) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13959807112) (lf 3539297) (lf 135250937036836) (lf 13959807112)) (node (lf 134702859460773) (lf 6420169582758764707864) (lf 134702859460773) (lf 134702859460773)) (node (lf 663629) (lf 7822284274044454305838) (lf 663629) (lf 663629)) (node (lf 140203773485231) (lf 891820486613844036) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 31337759301641) (lf 1134996726496591896) (lf 1153035866164822072) (lf 31337759301641)) (node (lf 12953526425) (lf 9298077831044803428376) (lf 12953526425) (lf 12953526425)) (node (lf 14430052505) (lf 9371954912317672259668) (lf 14430052505) (lf 14430052505)) (node (lf 140204310192311) (lf 7674521149379438624776) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597587) (lf 3211529) (lf 1098959680723746836) (lf 1597587)) (node (lf 100617059360903) (lf 954870334661230632) (lf 100617059360903) (lf 100617059360903)) (node (lf 140750441922744) (lf 112161729380396) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345490641) (lf 1130538756333289492) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13490266249) (lf 3522881) (lf 1044926379994693664) (lf 13490266249)) (node (lf 1062952877763625100) (lf 1135012667535679552) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8560226109437932765320) (lf 9297933724652820332584) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 1044926383417786406) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465157) (lf 3342709) (lf 7305793449980110340134) (lf 29139004465157)) (node (lf 93696104730989123407855654) (lf 116558433779736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16309215443) (lf 7896071253637961613364) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 1130517868967493702) (lf 7986913395) (lf 7986913395))) (node (node (lf 12416393353) (lf 878307490923020316) (lf 8560226107782356140102) (lf 12416393353)) (node (lf 1548459) (lf 123155772080156) (lf 1548459) (lf 1548459)) (node (lf 761883) (lf 10402988040) (lf 761883) (lf 761883)) (node (lf 16443580601) (lf 90169080578056) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13221568645) (lf 3391773) (lf 8560172037099036901396) (lf 13221568645)) (node (lf 57728185999397) (lf 963864889196724268) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 100067638165556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 1130537656955863062) (lf 1876131) (lf 1876131))) (node (node (lf 9887797121271134789636) (lf 3490125) (lf 140749836845088) (lf 9887797121271134789636)) (node (lf 3691421747) (lf 954875282128011340) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114947140) (lf 8264925065921484406828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 13959913552) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626117) (lf 3359103) (lf 17181474884) (lf 99516339626117)) (node (lf 1515577) (lf 7527046284777389129752) (lf 1515577) (lf 1515577)) (node (lf 14295916693) (lf 7822284278442500816950) (lf 14295916693) (lf 14295916693)) (node (lf 16980549875) (lf 1098992668690514000) (lf 16980549875) (lf 16980549875))) (node (node (lf 990878240020267148) (lf 13087604776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 7527082315773431414812) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 140747891343368) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347516) (lf 7231952413996934955016) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4764917767) (lf 3375405) (lf 140747554947094) (lf 4764917767)) (node (lf 8560118005452542083208) (lf 864790088998453300) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575395639430) (lf 139650191573046) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852630117) (lf 108856349032475) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552966797) (lf 3424599) (lf 140753326932000) (lf 112711552966797)) (node (lf 64325255864357) (lf 1008922871206674499) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707800064226900869260) (lf 8265060173910305767468) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590573) (lf 882806692436803640) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615582834823) (lf 878300893584719896) (lf 134156257230956) (lf 100615582834823)) (node (lf 101717107974297) (lf 9297969744653746339864) (lf 101717107974297) (lf 101717107974297)) (node (lf 16577650899) (lf 9298113881832055013440) (lf 16577650899) (lf 16577650899)) (node (lf 13798732086116386390070) (lf 1130538762775740532) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1351717) (lf 12886237248) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 9371810766343270563868) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 1107970729880502284) (lf 8389369885) (lf 8389369885)) (node (lf 115457101795695841518534718) (lf 9003074032256896827400) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 7674521155976508391444) (lf 1138821)) (node (lf 8412526040113556504708) (lf 16913031292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568160) (lf 109962437656616) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 17114587351) (lf 1130494775867523092) (lf 17114587351) (lf 17114587351))) (node (node (lf 9740205152083657170948) (lf 3178809) (lf 1153051257046138902) (lf 9740205152083657170948)) (node (lf 11068532865973856059404) (lf 1135007169977540662) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13490512009) (lf 123159530176596) (lf 13490512009) (lf 13490512009)) (node (lf 7047274567) (lf 1130512369127571492) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013707411) (lf 3342691) (lf 9003074047650059616292) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 7526974227183351070744) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 9298122879135705120814) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407344877742) (lf 1130517868833275972) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 31338296188937) (lf 10940022812) (lf 8560181070686570725444) (lf 31338296188937)) (node (lf 499763) (lf 9371909843336049639448) (lf 499763) (lf 499763)) (node (lf 15101239449) (lf 1269883) (lf 15101239449) (lf 15101239449)) (node (lf 2023669) (lf 1153003977105915912) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1409359877) (lf 3195149) (lf 91269397528596) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 810742501865848876) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 138550008840236) (lf 614467) (lf 614467)) (node (lf 17248821457) (lf 747682760361295894) (lf 17248821457) (lf 17248821457))) (node (node (lf 9597722763) (lf 3227973) (lf 13288128544) (lf 9597722763)) (node (lf 11142328842320922066958) (lf 954873083104755784) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15772262603) (lf 8264952085320225423400) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 1130534359494672422) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840616371656237060) (lf 3309943) (lf 108863999754296) (lf 83418980840616371656237060)) (node (lf 105015777091751) (lf 139648178307096) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135158341) (lf 7822320306140008218676) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 1071965573368102982) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286299) (lf 918820090991370268) (lf 9076843028238220197958) (lf 1286299)) (node (lf 1564843) (lf 7527028272577902870556) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 882790748243132424) (lf 680011) (lf 680011)) (node (lf 2105529) (lf 8781388844198808289288) (lf 2105529) (lf 2105529)))) (node (node (node (lf 11074183301) (lf 3522845) (lf 8707754996888236507156) (lf 11074183301)) (node (lf 92919941079177) (lf 1135014320024813612) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 116560312827956) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 140747891458070) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 3440975) (lf 1062957271447273504) (lf 95118293049483)) (node (lf 16308936883) (lf 963882476215304259) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939107644646129676) (lf 7822230229749414133804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 15838576667) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822122132367603810436) (lf 3473791) (lf 17181491270) (lf 7822122132367603810436)) (node (lf 35737953558569) (lf 9297933715856727310360) (lf 35737953558569) (lf 35737953558569)) (node (lf 14295802005) (lf 8265060179407863906358) (lf 14295802005) (lf 14295802005)) (node (lf 16980549861) (lf 140754334384208) (lf 16980549861) (lf 16980549861))) (node (node (lf 35736342732825) (lf 13087637548) (lf 35736342732825) (lf 35736342732825)) (node (lf 4094074909) (lf 9371756723147742019612) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 1130484879725854732) (lf 1663131) (lf 1663131)) (node (lf 141304224719085) (lf 7674728314962298044424) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208302727) (lf 3506477) (lf 127553416003606) (lf 11208302727)) (node (lf 3154485291) (lf 918833285130903604) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 117660629778496) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 138002668584992) (lf 7852564517) (lf 7852564517))) (node (node (lf 1215997189164187654) (lf 3391835) (lf 91270471270436) (lf 1215997189164187654)) (node (lf 93091568025198314593337380) (lf 1144030864524427348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449747527) (lf 8265096202707324796972) (lf 7449747527) (lf 7449747527)) (node (lf 1135037413930598572) (lf 1130512370469748792) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 819738705199775878) (lf 878307490654584856) (lf 17181818990) (lf 819738705199775878)) (node (lf 12953526455) (lf 9297978751853001097240) (lf 12953526455) (lf 12953526455)) (node (lf 16577650887) (lf 9298167925027583557696) (lf 16577650887) (lf 16577650887)) (node (lf 17114783987) (lf 666607513789169672) (lf 17114783987) (lf 17114783987))) (node (node (lf 88255274378863047984037892) (lf 13422362691) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 7896125283639350624284) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1130494775464869902) (lf 15101304989) (lf 15101304989)) (node (lf 9445881521099734106302) (lf 9395503116) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 9932374036) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 774711505823563816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047669792) (lf 123156577386536) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1585320401457348688) (lf 882790749048438804) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 92919001325703) (lf 3473723) (lf 828752495148040224) (lf 92919001325703)) (node (lf 130304812884133) (lf 918841539252813888) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 138552827412566) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 140754334023716) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161436819) (lf 3285391) (lf 114360350015526) (lf 14161436819)) (node (lf 1499191) (lf 92369177608216) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 7084369478396991160372) (lf 14027432137) (lf 14027432137)) (node (lf 7449976937) (lf 1071964473856475204) (lf 7449976937) (lf 7449976937))) (node (node (lf 101715094462613) (lf 774708756574732316) (lf 8560226106682844512324) (lf 101715094462613)) (node (lf 516147) (lf 95667980976156) (lf 516147) (lf 516147)) (node (lf 15101141145) (lf 1130481580922486792) (lf 15101141145) (lf 15101141145)) (node (lf 17249001657) (lf 828737101985218568) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 129752305074196) (lf 2483134469)) (node (lf 1384489) (lf 819749694678155308) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 105564793733166) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 828747553654112278) (lf 942183) (lf 942183))) (node (node (lf 13624500363) (lf 3162439) (lf 15972810784) (lf 13624500363)) (node (lf 131403384938639) (lf 963880277192015939) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 8264961092519480180776) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 140748629696550) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516339626131) (lf 3219847) (lf 130854232637496) (lf 99516339626131)) (node (lf 135802102669479) (lf 7379454317788934766616) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509879364) (lf 8265096207105371308084) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007157) (lf 1130538759688732742) (lf 2007157) (lf 2007157))) (node (node (lf 18143888187405) (lf 963856087936163868) (lf 8781695128555888640080) (lf 18143888187405)) (node (lf 1466523) (lf 6715389547731715719196) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 1130512367248523272) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 8707610875103090622472) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1105927) (lf 3260709) (lf 1153049057888632852) (lf 1105927)) (node (lf 128104447402121) (lf 819750800632234030) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839052807) (lf 139650057355316) (lf 5839052807) (lf 5839052807)) (node (lf 1990851) (lf 262171) (lf 1990851) (lf 1990851))) (node (node (lf 11610988677) (lf 3375445) (lf 140750776483872) (lf 11610988677)) (node (lf 8929043885775664726162) (lf 1135019267223158860) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871693) (lf 7084369473998944649260) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389501005) (lf 16846274670) (lf 8389501005) (lf 8389501005))) (node (node (lf 7822230220957885309060) (lf 878287699444989976) (lf 134154378182736) (lf 7822230220957885309060)) (node (lf 35737953542169) (lf 8264925054926368129048) (lf 35737953542169) (lf 35737953542169)) (node (lf 1761367) (lf 9298167919530025418806) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 1130538761970434152) (lf 16443416757) (lf 16443416757))) (node (node (lf 303139) (lf 12080021539) (lf 303139) (lf 303139)) (node (lf 8389107741) (lf 8264961085922410414108) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 747682759690207244) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345000124) (lf 1153030365385375752) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355835527) (lf 3457327) (lf 17181098006) (lf 13355835527)) (node (lf 11611234443) (lf 963869287243235380) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 112163608428616) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 138004682096672) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722761) (lf 3539291) (lf 101166076067876) (lf 9597722761)) (node (lf 101716973740197) (lf 1135024762163740739) (lf 101716973740197) (lf 101716973740197)) (node (lf 6375923727) (lf 9298167914032467279916) (lf 6375923727) (lf 6375923727)) (node (lf 1135037413527748780) (lf 1071957876786708536) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 963870386017198214) (lf 918823944382414872) (lf 8560172056890246201400) (lf 963870386017198214)) (node (lf 106115288703145) (lf 8265006119719660945432) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101255893) (lf 9298113888429124780108) (lf 15101255893) (lf 15101255893)) (node (lf 17114783959) (lf 7674512142180183867400) (lf 17114783959) (lf 17114783959))) (node (node (lf 125905692598437) (lf 13691805772) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309039) (lf 8265096193911231774748) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 891797947900542990) (lf 16980353229) (lf 16980353229)) (node (lf 17249067261) (lf 8560226075896518934540) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 936830091722489876) (lf 1204363)) (node (lf 127005338443943) (lf 864783498371137576) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115624304824) (lf 98967589650476) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401457250336) (lf 1130517865612050452) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 92919001325701) (lf 3375425) (lf 1098968476816801824) (lf 92919001325701)) (node (lf 1062952877763674276) (lf 963875884313002048) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638077641) (lf 139654889193596) (lf 15638077641) (lf 15638077641)) (node (lf 15638257863) (lf 1130511269750145062) (lf 15638257863) (lf 15638257863))) (node (node (lf 46731190509587) (lf 3482023) (lf 135251071254566) (lf 46731190509587)) (node (lf 30239992635415) (lf 100065759117336) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 8264961099116549947444) (lf 1728595) (lf 1728595)) (node (lf 202317522370664) (lf 140750642962500) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 12416393367) (lf 819740898585133084) (lf 1153035866970128452) (lf 12416393367)) (node (lf 417835) (lf 109961632350236) (lf 417835) (lf 417835)) (node (lf 778333) (lf 1130485978969063432) (lf 778333) (lf 778333)) (node (lf 17248985321) (lf 1044909887320227848) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 4630814725) (lf 3408153) (lf 7305739396888977145876) (lf 4630814725)) (node (lf 31338833174537) (lf 900827139401121836) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 117659421818926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 1044920335768289302) (lf 1892581) (lf 1892581))) (node (node (lf 24740957888517) (lf 3375437) (lf 882806686598234144) (lf 24740957888517)) (node (lf 1071961176664260750) (lf 1135017065582231619) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162629) (lf 8265105207707556298792) (lf 59928820162629) (lf 59928820162629)) (node (lf 1049465172316979368) (lf 13154607172) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117108525703317) (lf 3441021) (lf 108864805060676) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 6420241640352802766872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726246480931749908) (lf 9298167918430513791028) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13724936101522781798452) (lf 1044949473161969744) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 85837127663781805736280076) (lf 1134992876326379548) (lf 1153051262549065832) (lf 85837127663781805736280076)) (node (lf 2056347) (lf 7527055294175667142684) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 1130533257969762312) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 114358336749576) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 882787994900365334) (lf 4764803079)) (node (lf 128105521160329) (lf 1144021519413788718) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035945575462789314) (lf 116560447045686) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315726437) (lf 138001057775648) (lf 7315726437) (lf 7315726437))) (node (node (lf 13758734477) (lf 3490133) (lf 140751447654432) (lf 13758734477)) (node (lf 64325255864371) (lf 963886879429279828) (lf 64325255864371) (lf 64325255864371)) (node (lf 130306155323533) (lf 7896071249239915102252) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 16846340214) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10256632912558071889926) (lf 756694357796782104) (lf 130857453863016) (lf 10256632912558071889926)) (node (lf 11511025036863824265240) (lf 7084360455804573614104) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12618104422856248672326) (lf 8265060184905422045248) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023543) (lf 1130537662861443182) (lf 2023543) (lf 2023543))) (node (node (lf 1351843) (lf 12215148598) (lf 1351843) (lf 1351843)) (node (lf 16980123837) (lf 7822284264148849655836) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 891797947766325260) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902529118) (lf 1153035862943596552) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 1153022669743390742) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 1135006073083625524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101532530700077023300) (lf 138551887888456) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906676901) (lf 17181925408) (lf 15906676901) (lf 15906676901))) (node (node (lf 9530605704) (lf 3440993) (lf 127554355527716) (lf 9530605704)) (node (lf 101716973625493) (lf 1135030259721961539) (lf 101716973625493) (lf 101716973625493)) (node (lf 12322920488879407022094) (lf 8264952088618760306734) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 8523735087) (lf 140749837393976) (lf 8523735087) (lf 8523735087))) (node (node (lf 13745439023113) (lf 954870333587488792) (lf 8560181064089500958776) (lf 13745439023113)) (node (lf 12416622761) (lf 7822320290746845429784) (lf 12416622761) (lf 12416622761)) (node (lf 15101255881) (lf 9371954907919625748556) (lf 15101255881) (lf 15101255881)) (node (lf 140204310421687) (lf 1153002877594271752) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 99517413499013) (lf 14362001475) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 9298167905236374257692) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 1071941932995690510) (lf 1826911) (lf 1826911)) (node (lf 17249067201) (lf 17181032462) (lf 17249067201) (lf 17249067201)))))) (node (node (node (node (node (lf 548871) (lf 17248821441) (lf 6789077440436839301140) (lf 548871)) (node (lf 8412526040113757855906) (lf 15033983072) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1144019871287656622) (lf 98967321215016) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 8523604055) (lf 85222083526676) (lf 8523604055) (lf 8523604055))) (node (node (lf 9740205152082650513412) (lf 3359031) (lf 8560181045397803286550) (lf 9740205152082650513412)) (node (lf 11068316684945203691532) (lf 954863187500105782) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027399367) (lf 138552156323916) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 882795697320525860) (lf 1892455) (lf 1892455))) (node (node (lf 13959790728) (lf 3162467) (lf 17181212708) (lf 13959790728)) (node (lf 134702322458773) (lf 6715317487938654404632) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 8265006131814288850990) (lf 6510223433) (lf 6510223433)) (node (lf 140203773452463) (lf 1130512371275055172) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143619751945) (lf 1135014318682636312) (lf 1153049060304551992) (lf 18143619751945)) (node (lf 12416524441) (lf 9371864807339775852568) (lf 12416524441) (lf 12416524441)) (node (lf 1761433) (lf 9371954913417183887446) (lf 1761433) (lf 1761433)) (node (lf 9372058511608756486326) (lf 8559964864919107715080) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 140747420729364) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 963862690173468712) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441906360) (lf 116559775957036) (lf 140750441906360) (lf 140750441906360)) (node (lf 15101305041) (lf 140747891441684) (lf 15101305041) (lf 15101305041))) (node (node (lf 7379454317793297612932) (lf 3547567) (lf 140748628738080) (lf 7379454317793297612932)) (node (lf 1433647) (lf 1135014321366990912) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 8264925063722461151272) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 1130531060959739942) (lf 16577781959) (lf 16577781959))) (node (node (lf 46731190509573) (lf 3162487) (lf 8707908129171172032550) (lf 46731190509573)) (node (lf 93696104730989123407855638) (lf 117657945423896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 8265006135112823734324) (lf 14430134419) (lf 14430134419)) (node (lf 7852679219) (lf 1044943972181000219) (lf 7852679219) (lf 7852679219))) (node (node (lf 828746454143238280) (lf 900809546141335580) (lf 8781587036667273412678) (lf 828746454143238280)) (node (lf 1548443) (lf 138548935098396) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 16845438984) (lf 778323) (lf 778323)) (node (lf 2007225) (lf 6789140484234552836104) (lf 2007225) (lf 2007225)))) (node (node (node (lf 10000375941) (lf 3440925) (lf 8707745989688981749780) (lf 10000375941)) (node (lf 57727112224777) (lf 1008900885470511148) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 105565196386356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 1107970730551590934) (lf 1925351) (lf 1925351))) (node (node (lf 10537246859) (lf 3539277) (lf 891820483057057824) (lf 10537246859)) (node (lf 3557187603) (lf 954875276826345539) (lf 3557187603) (lf 3557187603)) (node (lf 100344237589254090412032012) (lf 9297942734051098345516) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 16846028880) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525670533) (lf 3383707) (lf 114362497499206) (lf 117108525670533)) (node (lf 35737953558581) (lf 7822194189957278826520) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443482325) (lf 7896071254737473241142) (lf 16443482325) (lf 16443482325)) (node (lf 16443662549) (lf 1130537660848177232) (lf 16443662549) (lf 16443662549))) (node (node (lf 990895282651873428) (lf 11543085091) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575901) (lf 7896017197248293535772) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 140754333794312) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675216444) (lf 7674674271766769500168) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 90170020102166) (lf 4765048839)) (node (lf 1044936279962468488) (lf 900818892459933748) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 108862053597216) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980775231620) (lf 3473751) (lf 140753461166112) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 1008922877850550356) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898132620) (lf 9298077842039919706156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 1130511270958104632) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782161559) (lf 819744752580083736) (lf 135255768875116) (lf 118209782161559)) (node (lf 12416639157) (lf 9371756720948718764056) (lf 12416639157) (lf 12416639157)) (node (lf 14430134423) (lf 9371900858127027437632) (lf 14430134423) (lf 14430134423)) (node (lf 13798732086116386258998) (lf 140753864188020) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 29140078370853) (lf 12885450816) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091053) (lf 7527172387765978988572) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 140747891376140) (lf 15101305045) (lf 15101305045)) (node (lf 141304358953199) (lf 1153051256106614792) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1153003977911222292) (lf 1204357)) (node (lf 1368103) (lf 17046986878) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 112161460944936) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 139653010940118) (lf 10403086356) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 10268778631) (lf 3211577) (lf 1153052356557783062) (lf 10268778631)) (node (lf 11068532865973856010252) (lf 1144014371850010678) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595147913) (lf 138552693194836) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 1071946878649925659) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161191059) (lf 3178857) (lf 1153051257985663012) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 7822122132363240767512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436448841) (lf 9371909855430677545006) (lf 5436448841) (lf 5436448841)) (node (lf 139654017663150) (lf 1044942876092203076) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10330428900450345598996) (lf 10469531676) (lf 8781541999571487998020) (lf 10330428900450345598996)) (node (lf 499755) (lf 9298167903037351002136) (lf 499755) (lf 499755)) (node (lf 1745097) (lf 130852286586990) (lf 1745097) (lf 1745097)) (node (lf 16577896633) (lf 738665108095631368) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2483101701) (lf 3244301) (lf 9002758786880050085908) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 810742495423397932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 139649520484396) (lf 680003) (lf 680003)) (node (lf 1153045214564942032) (lf 1130494776001740822) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476770955) (lf 3260741) (lf 13959299104) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 954873077803057219) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980235) (lf 7379517376979811090472) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 1130537658029604902) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657363) (lf 3342711) (lf 114361557975096) (lf 86321931657363)) (node (lf 105015777091735) (lf 6346436649659320827928) (lf 105015777091735) (lf 105015777091735)) (node (lf 46734814781461) (lf 7822338320538517733428) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 1130534361642156102) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269907) (lf 918841536836894748) (lf 1153049061244076102) (lf 1269907)) (node (lf 1564827) (lf 7822176177757792567324) (lf 1564827) (lf 1564827)) (node (lf 679963) (lf 1130511267736879112) (lf 679963) (lf 679963)) (node (lf 1908921) (lf 91268592222216) (lf 1908921) (lf 1908921)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 8560226080294565445652) (lf 13221666949)) (node (lf 128104447402149) (lf 1144008874291871788) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839069255) (lf 117659824472116) (lf 5839069255) (lf 5839069255)) (node (lf 1990891) (lf 140747555692566) (lf 1990891) (lf 1990891))) (node (node (lf 112710479093899) (lf 3457359) (lf 140750642249760) (lf 112710479093899)) (node (lf 12282388627) (lf 1008918477656555596) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114897932) (lf 7896017206044386557996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 15838961772) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309074) (lf 3506559) (lf 127557308317776) (lf 7822230220957885309074)) (node (lf 35737953558553) (lf 9371720692151699734552) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443416725) (lf 8265096208204882935862) (lf 16443416725) (lf 16443416725)) (node (lf 16980549845) (lf 1071984265065775208) (lf 16980549845) (lf 16980549845))) (node (node (lf 53328528777241) (lf 11678277678) (lf 53328528777241) (lf 53328528777241)) (node (lf 8389107765) (lf 7084369465202851627036) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 698140415009931276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664527069) (lf 9076680864566774104072) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13355786375) (lf 3522861) (lf 129752439291926) (lf 13355786375)) (node (lf 7181017131) (lf 918841538447507508) (lf 7181017131) (lf 7181017131)) (node (lf 57729796874311) (lf 123158187999296) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 127553751547936) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222795) (lf 3440987) (lf 6789149506826970382372) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 1144030862041055299) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436399631) (lf 8265105209906579554348) (lf 5436399631) (lf 5436399631)) (node (lf 1067481769849749676) (lf 1130517868027969592) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 963853893275631750) (lf 900809545872900120) (lf 17181884534) (lf 963853893275631750)) (node (lf 101717107875993) (lf 7527136356769936703512) (lf 101717107875993) (lf 101717107875993)) (node (lf 14430036119) (lf 9371954901322555981888) (lf 14430036119) (lf 14430036119)) (node (lf 16577880279) (lf 6789068426640514777096) (lf 16577880279) (lf 16577880279))) (node (node (lf 88255274414891845003001860) (lf 13423370312) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592311) (lf 8265060165114212745244) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 10403037198) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099733975230) (lf 1071933684510359564) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 828743699054985236) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 783718705078321192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187618913452064) (lf 138549740404776) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 12986944728738600452128) (lf 1130511268542185492) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 10268778629) (lf 3506491) (lf 1044925280483049504) (lf 10268778629)) (node (lf 130303739076749) (lf 954868685058244672) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012101) (lf 139652339056726) (lf 15638012101) (lf 15638012101)) (node (lf 6912794663) (lf 11141341222) (lf 6912794663) (lf 6912794663))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 127554489745446) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 94568200896536) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206733) (lf 7527091336166825705524) (lf 15101206733) (lf 15101206733)) (node (lf 7449976913) (lf 1130537660042870852) (lf 7449976913) (lf 7449976913))) (node (node (lf 10268893333) (lf 878296495806578716) (lf 8707800059272789360708) (lf 10268893333)) (node (lf 516139) (lf 98966515908636) (lf 516139) (lf 516139)) (node (lf 1843353) (lf 698139315229851656) (lf 1843353) (lf 1843353)) (node (lf 2023657) (lf 882780298318970888) (lf 2023657) (lf 2023657)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 130851816718356) (lf 4630618117)) (node (lf 31338833174565) (lf 864785697394393132) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728707) (lf 109962840309806) (lf 1728707) (lf 1728707)) (node (lf 843843) (lf 1130504671606538262) (lf 843843) (lf 843843))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 16375513120) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 963880284506996808) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388921869) (lf 8265006128515753967656) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257833) (lf 140754334040102) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108525670547) (lf 3375485) (lf 134152767569976) (lf 117108525670547)) (node (lf 135801968320663) (lf 7527028270378879615000) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544200348022960848916) (lf 9371900851529957670964) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329415253) (lf 140750776483867) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 85835946946058649289785356) (lf 963877533110681628) (lf 9076843033735778336848) (lf 85835946946058649289785356)) (node (lf 2056371) (lf 7895981168451274506268) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 1130517864806744072) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 101164197019656) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 1153052356423565332) (lf 1006706695)) (node (lf 101716168319113) (lf 878307492130979886) (lf 101716168319113) (lf 101716168319113)) (node (lf 56630687883271) (lf 105565330604086) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990819) (lf 1269792) (lf 1990819) (lf 1990819))) (node (node (lf 13758472325) (lf 3391829) (lf 1044949469739221024) (lf 13758472325)) (node (lf 1482805) (lf 1135019264605519939) (lf 1482805) (lf 1482805)) (node (lf 121510062301381) (lf 8264961094718503436332) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389500973) (lf 16375832692) (lf 8389500973) (lf 8389500973))) (node (node (lf 1237015) (lf 10939990040) (lf 135253889826896) (lf 1237015)) (node (lf 31339638497305) (lf 9297942723055982067736) (lf 31339638497305) (lf 31339638497305)) (node (lf 65426781003847) (lf 9371954895824997842998) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 140753058881640) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 12080930868) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 9297978754052024352796) (lf 12953559221) (lf 12953559221)) (node (lf 8389402717) (lf 10403020812) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513899808129212) (lf 8560226073697495678984) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208417415) (lf 3506479) (lf 7231952421693516349462) (lf 11208417415)) (node (lf 15772000427) (lf 963877534721294388) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 116561655005256) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 138005084799008) (lf 15638241445) (lf 15638241445))) (node (node (lf 14026924173) (lf 3318163) (lf 107763145932836) (lf 14026924173)) (node (lf 99517816152213) (lf 1135024766928781398) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449665551) (lf 9371954890327439704108) (lf 7449665551) (lf 7449665551)) (node (lf 1957999) (lf 1130534360702631992) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 918817891968114712) (lf 9076680890955053170744) (lf 963870385950048390)) (node (lf 106115288703129) (lf 9298023787849274884120) (lf 106115288703129) (lf 106115288703129)) (node (lf 14430150857) (lf 9298122895628379537484) (lf 14430150857) (lf 14430150857)) (node (lf 17114783927) (lf 8559955857719852957704) (lf 17114783927) (lf 17114783927))) (node (node (lf 99517145063557) (lf 14228414548) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341879) (lf 9298113862040845713436) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 1130512367651176462) (lf 14832738461) (lf 14832738461)) (node (lf 141304359002337) (lf 8707800028486463782924) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 1044916484389994516) (lf 1335435)) (node (lf 100616656707719) (lf 900812295390167080) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620231151800) (lf 100067101294636) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401323032608) (lf 1044920335634071572) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 110512261111941) (lf 3408193) (lf 140748494503968) (lf 110512261111941)) (node (lf 1062944631225090188) (lf 963877535526600768) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027399305) (lf 7379472340983537303592) (lf 14027399305) (lf 14027399305)) (node (lf 15638257831) (lf 891803996086911014) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004497941) (lf 3539313) (lf 17181229094) (lf 29139004497941)) (node (lf 65424633258023) (lf 105563317338136) (lf 65424633258023) (lf 65424633258023)) (node (lf 5839167571) (lf 9297978767246163886132) (lf 5839167571) (lf 5839167571)) (node (lf 202317522370640) (lf 140754334285892) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 101715094446217) (lf 878301993364799516) (lf 9076843027138708570180) (lf 101715094446217)) (node (lf 94905178124558540946620442) (lf 112160655638556) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 85221278220296) (lf 761939) (lf 761939)) (node (lf 2105589) (lf 1098953083653980168) (lf 2105589) (lf 2105589)))) (node (node (node (lf 9463472261) (lf 3424537) (lf 7674674278363839266836) (lf 9463472261)) (node (lf 57728185999399) (lf 918828892922937388) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 123156980039726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1071941933532561430) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 3391821) (lf 891813885987192864) (lf 42334217805837)) (node (lf 1071961176664227982) (lf 1135017070347386952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388872717) (lf 9371909852132142661672) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 16845930564) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190661) (lf 3473789) (lf 114362363281476) (lf 99516071190661)) (node (lf 9076626847213796245654) (lf 6641602569237720039448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308438262509764628) (lf 9371954894725486215220) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13724936101522781667380) (lf 1130531063778312272) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 85837127663780156267462668) (lf 1135014318951071772) (lf 1153052362060709992) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 7822203199355556839452) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 1130534357481406472) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 127552476479496) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543626759) (lf 3260711) (lf 891795194289324054) (lf 1543626759)) (node (lf 828755251310133384) (lf 819754099167117364) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 963880284776317062) (lf 117659958689846) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852597349) (lf 107756703186971) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 3539285) (lf 140753058463776) (lf 95118293049477)) (node (lf 64324987412517) (lf 963886874261880899) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886822541) (lf 8265006130714777223212) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 2097179) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84023517546404981246148614) (lf 774708756306296856) (lf 134155988795496) (lf 84023517546404981246148614)) (node (lf 11511056563710483300376) (lf 7379508360984463310872) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 12617996332616565440534) (lf 9298077853035035983936) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 69826975260759) (lf 1108016360619688046) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1368227) (lf 12214362166) (lf 1368227) (lf 1368227)) (node (lf 12685058221) (lf 7896071240443822080028) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 936833944040112140) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902529086) (lf 8707908112678497615880) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1122313) (lf 3424565) (lf 7305793441184017317910) (lf 1122313)) (node (lf 1417261) (lf 1144013272338382900) (lf 1417261) (lf 1417261)) (node (lf 12101532530700077006856) (lf 139651399532616) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16443547845) (lf 1130494776941264932) (lf 16443547845) (lf 16443547845))) (node (node (lf 114358739894408) (lf 3473761) (lf 129753378816036) (lf 114358739894408)) (node (lf 134702591025317) (lf 1144052856904466556) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712209) (lf 7896026214343152943150) (lf 1712209) (lf 1712209)) (node (lf 909359) (lf 140754334187576) (lf 909359) (lf 909359))) (node (node (lf 31337759301653) (lf 963859940656201752) (lf 1153030368606601272) (lf 31337759301653)) (node (lf 12416622745) (lf 9371846792941266337816) (lf 12416622745) (lf 12416622745)) (node (lf 1843415) (lf 9372081008709192351820) (lf 1843415) (lf 1843415)) (node (lf 135805995245751) (lf 675614713043927048) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125906229502117) (lf 14362894422) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 9371954881531346681884) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 1130534357884059662) (lf 6510338135) (lf 6510338135)) (node (lf 141304358772929) (lf 8560226076996030562318) (lf 141304358772929) (lf 141304358772929)))))))
set_option maxRecDepth 524288 in
private def p37731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x75495a531783ae4c5a98dc00f001605b298cc00b02dd4c5e347806304291176219845c906f075c084817f062e08540af885f122a20da98ac07508c10c4e3ba877702e10c3e18983a3061d495e03d9256a62715b422e5311a62234a41e98cc8a6230f241e183c519a505d62dc85b308061fba0b8c175002e05c2987c77725194c367b68f9f05d23e3a985c1dd0092081237ac10b02951bc637a863f0de14c261d483a10fee1fc2983c93f10d72474435486f914e21ba982c68d0d694c0e13682ae92731a0c1064331855e24e449d887286570cc419583bea603100419c52f5821605ba8fac2af0f6e47d2433d2f510cd07b60ea8035050a07b297fc10b02a14bf60a4830ca5f71bec8b652f9a2a2454c97bc715229d4bd649d8948a5e70ff493352f187061092977c95111330e7c4538898864f0c9c4a5888992622222976c5f3082d07260d681c8a5d71fa41fe870a8a47148c39952e98fce1c22973c1e104ea009a972c31904294b8e1fe841ca5c310ac03384589247245449152df85920efa96ec3a707720a6a96dc04f02994b660ef86a50cb14b5e3888822a5ab044c2b3852890a32144969c93510494b46388890e916b22d44998822a59f11ec2378db4a59b09cc15b52cb9df20b8c71152c98a6a4b1e49e88d9926223628f5c7b523d54b1621884992587011422452c18cb21ef439785cea57f0fc420748179272205c47d8618a57b0f243e252bb8bae1f0a21ec4290879401e49988b49c3f424c858823b214138060ea81ec8f8b1ed43e24db9830e06040c690068f871ed43e14d9b9cde387c0c3817b1b7201ac71e4d979c02366c0bd8d969c03061c0c08e00a5731ed41e787c48e571ef439552b78852198423a843c8e571cac2e752b585c6198c01c81ee911b0d7442dc85b12662232959c7590fa94ac6085814ca55f12a42ea84c6a54f4a9c30c52ad8f7618343c287eea50b0fc494252ab87a61b6c3e452a98c364a9e209929f9202240c45147d78f760ffc30587ff0fde1a841ee85eb0fae1b040aa44cf8c164a7a264c4c90b42133a952c5d30c294a8e3dc85f10e9e1f62950c5e10daa47aa94fc7bb0ffe4a761ff87f0884f17d43eb41558f721f543eb87290cf219620a7c14f001e0552212c42707421092408c04f0889203e0048811101d4a6e36384b2a5331eec3b687ef0b7a1cca94bc61b0fc64a568f288f8907f24c441f5293880a1fca948c677049e1af2947c66303d949ce2199272a51b100c3f6528b85a20efa944c2c906754a1e0278150a50b0f24209488fa4f2223a941c10b02e54a061e291d48fe71eec3f9445f8866117a93fc48724d949f621881dd00a2009a6fecdff1bfa173a93dc68300a2111a458c8f7116149e649a885088bf15bc243845ea4ef122493ac69d24d949ce2b7848708c5216608683be902b205442c40b7836202da938c43308bd49b62198460a3e71a8c35582b88e5b10cc93642f985f21a04396875a919f47cc467526f8d821c22922c68b248908ce3dd82330d4a1aa43f9526d8d561182935c1df046549a6085816c91930f940e341419192251c47c413382660504013526784e60af20e3c5f3038d11962198464a4cb23a430d526388661aac232524f835a493a930c1df0d5608ca494c3db084520be494882ea4bf0f74211524d835a493292ec947119120d648a8834910b17a4271481f903e221292dc7b90fad496649a88aaa4af1aac118525591f223864a388e0a4a7211447d481b9036233a928c93b10cd23a68f388fa91cb240c474481990322392920c1ad2481493e2fb924d87b60722925c5f509d149261ec921ea39f17dc8e7524790fe24c442352418bf249023f6c7bb0fd9491600380010cc210f435a9243915624d4488524187d2072291fc6c10dd925164a2871ea47b21fc498893ca47709cc15c523984e61b9c0fa829ca46f19243278708a46b18f431f8708a46720744a0523181721b3c90f522f92721b5c40b89190e4548b63908945928a251c48b522ba4161b5c49f871f1237206c48d520b87a2482a914d1e5126d1f763db86090df61f72913c3d9083948961c0841ca4470ddc8ed522183c2078c1df521f84e60a828eac7b70df6475290ec7b907ce1ba43ec51f98f6a47e28fdc3ef23f5486e9018410a433227c422c93b1089485e901840ea42b07c41ef829a90fb24ec43e5213886a10dc2e752118a3e14e2907c51f0ac147a68f48722a41b1b5c146520b8bca1b5c3e452098592481e13983df077d48160d585e50375480e8f3889ea4032e745908c4923ff0f8409d8416a3fb07240e283e102a147ee1628326a3f317943e351f78cfe1122427c84f0e2324cc42d470f8e1e191c388490792a2103c452c81f114921e640f8878901b2034483863aa3eb47c43f151f3923a25328f8c94d10eb247443a4871928e21c28f7c10b004d47b60fb8264a3d71c7c3e491e99232479e49d8938a3cb251c4a251e381720a828f0c3a3067520864a2894d1042206c49b88cf0f92477e2d084faa3bb0dd48edc3d7083947661f0830aa3af0f7c14e51d587e618243f191d3882647464a289471139473e0d680e507ca072240ec81d1095473628591cb8c02186a0e3c1ad027a071a20bc1ad038d105620b838b082947260d585d9078e07440dd51c78dfe1c8230fc4ad09c1187630f859d0c3947161a783ef0829) (ReplayFast.packedGroup 6 0x84a272c4e50b6e13aa9abc66126ae4db2915c2b50d4a49aa2a4c2b5245515162a4854482bb04240bf815ca76f1d1432c429386d61072057c2930d8a02ba9dac4b50dd54ece1fd841ea763186444988faa50f042c94353af8e3244029d6c2c906114eae13d86588aa3154422553898c8e1baa057c0af04f93fee9c48ffaa7531a649415389a1f613bc9c4848d21f14e9e20183bea74b48dc3c353a38bd61f4299ec8452391018e031933ca7430ff4210539f8d4611929cec65f0d694db601b936ca73719ac21f53998306424a9cbcc7902b231629cac54d08914e4e0e98c7aa723011433a8446a71f16fc317538d86362c729c4cffb27024e229c5c3db082d4e2687d84ef21f14e1e3d48424a51f4a3c87a53858bee07129c1c55123ed4e060379270a6ff12bc05b537d897e10f29bdc6710d794dde035816ea3c3478420f536d897e4ada9b2c67b088d4c8e34c86bd0ff648d2959c0c7004d4abe4038424a55717b41f081c8a54317b40e2528fa1fa08fc876522b8d4a08ba906c6612609482e3d49106a3fb1e7421251fb8d56118a4a3c69d08c524ee2ec861890431ed44104935a4264d92499c473264524c63da92a0925706b48fe491d8f6a48aa48ac68f26d908ce0ef8232921b0f4c906490b88624dda34ac3190d291ca62188728916f019c45b469388561a4a0eac1d5251d240e3da92aa92031ee495947d78fae133a47bc503255d06ee0d581ba8f971ed43e541eb83aa07aa0f4c1d503d107be0ea81ee837b06ac0de41bf835606fa0dbc1ab036d06e60d581b891eb0d1c8fd421783ae085a22cc42b08b1084e0eb82128fbf1edc3ef47e58f6e1f923f0c7b70fc1229e3da920a8f8f1ed43e347c98f6a1f223f1c7b70fc52136453884c912b240c44a48dd92062402468c90311b9231648188d09137240c462484192062102414c89b1051204e47b8812907323dc41c48c3923a230a45dc91d117521fe498887e912724ec449480b9276202a45fc93b117d23ae4a388ea910f251c44348f3922a24aa416c9351059002649980088c77243431d48f1921618ea2d8c8f50b6123be47785b091db23c42d848eb91d616c244ac8f30b61224e47685b0873f22541cf480b91260e7a004c80b0011204e4098008a687193c3765333835a4d0a98ac067266524e621993148cd3077449c45238f7a148a0f6c66903d94b5621b92d4a613182c984529b886a4a6a213c7b9084d4ad612292b4902310c4408537987fa489a94ec7bb2539117e03c845ea4e701e493952918d3e4a4208bc1af022d1cce3de873284fb078413e47eb8f761faa3f7c7bb0fdd1fc63dd87f0845f077c117422d83be08b2259c4350965070e0d681c2838b06b40e241cb835a072a106c1dd0419082e0ee820a840f0774103420983ba0822115c1df045511162188444889710c422546cd8f7e1b323eac7b90fa91f4e3dc87d28fa31ee43e844638866118a16ac1e305a914a621b8528840b077410247d98f721f628fcc3d523f1111e2188446888710c422152ad88064ab2930c07b24c149ee218927aa43b17d490e537789b6111a9bac3b3075a0cea968c74f10110a9603592f4842b1a3c0eb92d104290a7e14f83a505494dce03793718d4649b21a0c48d086615b41a0533b8d821baa904c67b2675225e20092089097212c1cf8903112d094603682510669218e44d8862a67b08fc99e536f895e139a194c329077d057e392855b0642057a99ac04509324c7a94bc60d252522363019296907708fc446415f82be1da499a883aa6db08fc04692d1a5a21ad29b5c79308490cd60ef8334a6271a9c989536991f6235e49d88d6a6cf486420653658e56173c0898528a4c701ec9315363821e173a21fc429087d4d860eb8214a67b075c347933ca4af077c1999256a6bf01d4232535d8a6e235c49d935b91f618529acc65f26090cd63548334a5d31b049745357a4864c129a8c19f26a14d26431863b113624322a2c5450b9d20de031883688c310cc03784608d2b08f402d869526914d5634c86bc906724cc419535383424d4602080a6915719d4455492590c61d0444d89249173182c31748ab8a9a22aa448c94711220e7a413c42b1052209c44d88f71172218422c815926654d3e327870ca69b14cc655448f88661a742478460a697077c92b5349811a1c943b4933510c54d1e3bd833ea68b064c0534449886211229a1c5f303894d0631f870ca67f0e9415b533d862e085299dc43100964cea046c1d701194cb6325864d004d22de21583210d264ccc99688b6a677137c22353398d821c2499bc76d0cb14cd644d892e921324d4484863a8463077c11852e58ed22484493c933124d1d9e3b38084811b1a54972408b8d821bba000c08b0002023219ac33504614cc62148031087d4a0e360870c832b065494152d384321c32455c43126611dae13d83be8ecf4b4c45546358ed618d43b35331809e4cc2999c1d70d2e0852998c49708914c5e48986b4911b0c5c173888d262d4cbe2a6814ca65b23dc430532b8b7e1382389c65d0d6915ae35087870c9e1c4a2b3c56b0ace173a961c433090a4b0a994c07b0e591ca6394867f0cb14c9e33f854b258947de21891f6a64b0c8498b46938d26156c22c5323a60a01744898089264323dc413531f83364c7603580a686831a9c0378462867f0cfc1d58340a56b)) (q (ReplayFast.packedGroup 6 0xfcc1e286d729961f24a888936a9971774a47c58b18ed4e4e2f687fb0c160f1431784ff0a2e31d4a65893091cb2394204948f29222c84a649392aa2f236429c5515881e544e44e9511a3ca51eaa86c2252601540e1f987e0a91f23944f7859718f60744a478b9ca9971bdc37f87f1080a30daa47d1cf07ca532406c81c30276540aa3dc6092995239663383d911ca2e74a868c7f28f631ec0e785d90c062c841498c5907ee0e149bc8425186e200c63e86fd07aa523c3f1429387f60a4aa3dd50d18fe23945ce8c6707b251ec63e88050bd652bc92d8c37290a1bf43748c750bc620142f587d50e6a1edc0d58751291215fc3a78c4918b231e463b83cd0c0e147c3b081290fca252442288d7112606fc25c853ca8f7543463f88e5173a319c1ec85e5100e5224a8794af084a108c62c8b21068a0de41d68c49058a51ec63b857502e24e5c38786fb211d523e4a491e70f921b3ca4780dd2789511628b9444aa1f0e14957550d98ce542e1ff83d92929239663383d9239e23942e885ed0bf217cc63d8c7d18ee523ca85949718fd542e8e78c750a22180ca85861511f6479ca8287c918920e2c3f183790dfa4de461b550b8c0654264a788dd2a0f140c30a5505879e1cec3e348e587b251022b0c8e50ac1540ea7d95018a36041aa7fc1f105960c22a7ec803084953ee1f280d9038604bc09c808f01424b9ca6354d58bd60f9c30587f70806496c3f787f10dbe5352a79c0d529e553e61398405057953de1a9840ea9eb07c418454f38192009aa78c1f104bd53be2df84e6a9db19ec22454eb858a536aa74c6d529cf103ca72d2030f91538e1f388010bd61f52a70c7c929bf512426254dd89521312a6dc73b28e9536636a84c4a8eb0f3ca3a87c6a9af1a9411654c987ca5322a6ac6a102a9534e8f287e2a9a308e488b54cf844a03c415b54cd909a237aa65c6fb0fc553262f69440a98f03640e182a1053604e4a6154c58536530e33e820aa9830ffc30584210f1e1fbaa5ec3ff0ffa52f2a5fd1e90f8552f61ec94bb870a1082a5cc3d50bca52de36787c8a96b04ec18654b383e252c43e6829ca96307c418554af87b2517aa56c0d9248152ae39a830ca953084419254a7895213eaa52c1430619528e0398026a9431bf44a2543b8c8250eaa4fc3850849208641087e2a93b01a4079488b90ea222aa4dc94111ba1852a4cc0dd0541525e1ff94958ffa108a4a2c9450fc54e9635093a4a9270fec1b6841ca9232e7463381cd1641523e36a8c74a91b1b5c453948ba60e0a221cfc2c504220e7c43a82aaa8c31edc3b082c528c152261fd948786da1082a42c3f9186d520e6338c7d29030f74a2f547f8d4e1172467c8cf09f151f60f2829aa8f70f3c39d812905de220c43f881d127a06fc3e580b90d9e0a82a3cc7030fc551de08f81baa8eb48f417754738fc6233c27d547187660a72a37c3ff0ffe108aa36c80728d151ae0a48416a8d30de421254678ea21f52a32c8d90a69515605f9454a8c71d3c3ea5461a5de1f92a2fc3fd084551762a185cea8b717b49c554598ec21f82a2bc2c51121515621d945328961322a29c3cb0bb602fca28c129037d513e1c08424a89b201c9785355a46a4d52469c69f045921e643c88d2a897230c42448e591ca253aa24c89b1281511e3408206a88b12cc2e75443927e230c265544181b2072241ec845107950fe14d943d84ee1baaa1dc64f0dd5476e1fd836123b550e61b68424a86f0134102543584320adaa19c677040d50c62f6924ca85f17b40e4542d80f249c2a15c3fb06d61082a14c19325e9509e33b9425808608221aed37d05ca0d729eec18b27ba214642880008383011c0a981ad0382173a8f7c07123dd508e34b8212821b043416a5421a642244c9ce522b80e648aaa0fc663005e209441192790e2207540f784eb079609b4347805b09d64d8416283f5283b202c43982aea837182c3f7541980ea4dc2a0bc049020d4e6e299939aa82b00c449948eda4b2016c0eb80310cc2203c21f843d0956176c27d881b11d915260398548a8271a3c35a40ed815203b2a08c89110ca0a32a07c1a3029d4d3e324934ea81b012410445698d0615a2a05c00b0415502603b83330461501e0268681060e082aa02c8e30ab9500e0258444a72b120c9ca54018d06014422553ff87f6488a9fec0b1253502260188088a7f7173c0878528a7f31a2435a40578056015c04353f78496495a9fac56f090647ea9f9c2ff041515a602884488ac715a42b185cea62f4c8498b53eb8cc24faa9f8c54d10214fbe341849112154fb633a849312154e0e02793829217012c48553eb887e10f42ed851f27d3132c46188eca7cf0bf4105537d85ca4df2244c69d09114f86348802b27c14df633681ee8d9b19bc9be44ad895a1b329f2c2c906790d76447835ca7c71a4402d93e185524b5e04392d7042512262448938a79701dc9e548b5916a02129efc06d014d4f7601d82e303dd4f6e2b79380a7b3236447753cd807a11ac9e681eea7af0b24200833ca7ab18f493653d387be487a9e8c0dd09c9058e0b18116a79f19dc10453cda4f22444982435f85c64ad4447835ea7971a7c33b93c9846208bc105889704114f1e341820aa78b0f6420e93c3875a0a829e0c68304114efe0218204891f01bc24753bd82764eee1f093b98bee105a275c68f0482) (q (ReplayFast.packedGroup 6 0x55862fc9560ab170e1cac2510b82760c3a879c3c529213eae7d5910b048243ca91ed23d05e55626327875aab0f1a0410655678bf2559aac2c21b04bd560e39a8538ab03101415fc7750c1a1fba15dc2bf075a0aea999c13d266550ae1f0942aaaff1abc13449038baa526c481557d8a3e23aaabdc219067d55e6200957784324dd415c55758dae532aab9c677041955c636c94caaadf1b64ab6c505299555ae30587fb2ad310143f8556782765582ab2c0db2481558e2f5860b0fee18baab0c3e9082d557e1f4924109ba109aaaec0db0389550e2f59542aab71aa411655598e760bbaaabc3852aab200c210522587fa4892a60c7ff07ba17aca6087d4a9070e14a41555387ba496aaa8c3d706ee1082aa7c0730455553613686d9017e0a32aa5c26d2a9308441555517aa2e24f2aa3c3ff0ff21082410c6fb104150ae09d81c290f314444a244fb8bca1b5ca1587c8855f0abc43c84faa9570464a55554587fa488aa95c3d128a61cec42689432a55550e402925aaa830fec20e553f8bc21f22a08c26d282154f6087872f8e5e14a2a9cc33300ee49a2a97c731021922e63ff88b8a90b22444328288a5db0de4210524f80ee08aa434c3cb058a0d240f382eb10d20a3a900d10722d2303633e820691cb1ddc3f748d187b6522240fd23d05d916be4728c230b5e31f440f8c6711a2493c1a286d707a60db41c1838518b2303459082c503ce4bb4175888110fe21ac49e9201051d4bb608c811f02462e7463b83db25d94e8626585a90c29493e1bc8c48a4031f2445380b90bae2e74a188c7a91a316bc63e88e518461b5c1e9881f18ce1094468841d07da0ff41ff8c7f240225248f387c9114e4e845ce5201986e1bf43f186032401234640f8c670b5e31f44728c2307a60f6c1eb8b9d1892229c49b91e52a5e31fc4688c0d03ce493ca4648d1aa5e31fc40f8c6711ca308c2d78c7d07b62e74453893710e247941d083a32a723164468833b0eba1f72468c20f043230dca42826d11a154ee10c82b8aa7354bc63f881f18ce239461185af18fa0f6c5ce9537914e54d649b91e52a630fdca3d552f903e319c3fe8424a9070f6c210542b84da24dc49f887110d6246c155828904761c729d0c5d10bc2072406d8c74a49f0e5ca3d5201900e31ea2d7c8e5184616bc1e88b9d079631242fc881f18ce48049d08c7b249e31d41bc83dd084a10741fe9534a7430f7440294668b5f207c63388030b5d4e4e340867d0fb1493e40f8c67039e2e743ebc0db249d16be3eb8c7b2856207c63383dd0bea1f543a794890ea231dc62c8c490ba60b14a418c7f0f6e0fdc2d79393164230dc1c293a0a9070ffca9c539391ca308c13687d718f650ac40f8c6707ba109c36785f50faa1edc30186fd0fc625249c9880b017206aca9747d7a856207c63383dd084e17d43ea86cf11ca308c4f789eb0fae31fca418c37290a09b438194890afe1d4462c8c791892181c3b094612a6e06ac4a48b9d24a2493c05c9490a9071f04a41542b903e319c1ee89ef13d631d4a1589492a6231ec3eb88050bd631fc3ea94890afe316463c86070ec254dc1fe95398f4e1082a9bcc37290a1c0c3f25531aa6231fc3db953718ee175440f8c6707ba200ca448c5907ee16bca4f8b2091a31bf415545af903e319c1ee8803291231644728c23039e2e742fc841728be1f5408c8c370e6a1d441368c49058a0d2c177887b1106224446885af0a7154c6a9b8c7711ca308ca98881f18ce0f741ff87f908420d14a44838506f20e0c62c8b211892303416281cf0246079c5ce82eb0bf2517c440925b186e21ac3679490aa6f17c44728c23103e319c1ee953328c654d661b87f918fe1b6428886fd0c0652144a2553387ba200ca2f542b91ca308ca98881f18ce22fca15880518f654b62ea86d90a225452a48c26d051950ae4728c230db2494442288e5184654c440f8c6707ba5244a1587d50bd617e42f88c7b173a31dc0e7945316420ddc624542b91ca308c40f8c6707ba4944a98949110fa1cd4a158b212a5a17ac2fc8c7b039e2e72a96c8e5184654c440f8c6707ba54b49c98c7aaa6302e405f952fa4822e729c9c73510fa494440f8c6711ca308ca48834528562c840e78b9d082e04641809393189154b639a887d24a221141ee88050db254b45ce80bf0bc606fca48942b1642047c0908c49120231daa15c34528560ddc1c08c591892303416281e705d9524621083fd29220a32a96c3dd082e046439a88d70e9e15fc63b8c790bb64842a95c6db0bc21f2aa94c3e924b5547e2f08902aa3b0fa40e3486990fe21a29c9d25110fa547a40fd39318f6074440f88e51846161c2c88c7918ee17fc28f83c52a3a31f42e986d70f92549e4a0952591ba548e2858614aa43046429b551d8ba62e740bc83c50bf20fa49209201082e02e406d811918ea1b64288861511f6241492888d7114a0a3c1468539072e0b9420755158952132aa48c26d186d4e4e2cb881f91ca1024a488b2103a631ec9c98c7d164217b41f4951d2482036c20b8c23078a207c3fb8c7f11bf0fcca8a481f98ea046405c8c230faa496c36787350afe1d443a78c79189231dc28f85db0a72236c46f886b103e547e146839d05dd54761aa8c492a372004a3355198cf2022aa65c3f30df618244a253938812524459081d318f62394611939318fe) (ReplayFast.packedGroup 6 0x199c39e80530052375c00283b9074e027c23381771b4a11e423d84731d7a3b147608051009e136414d8e811c1e110c45781ef10ae4c8442886cd8c8e1bba0bbc04500823af4707846b1d82395c0da8097035a04cc718817b160104ce0d7856f02dd027e4568ec90cce1cf40148dd70b9a06b42dd8133008a010c02080c11d7a3a047078ec509c64db425f88b3102a07bc95a8eb9034a05dc08f8bad013e2f9a0bbcb37013e2dea099c8ad1d92199c39e80291bae3694099808702ee1b3475c473d8cc2198c75e80511d011b36366879b1db51b3699089130d131a2c35a433783fa0a6a0bbd3211226209493c925902ee3af4330936d1d8a1ad4344868d1da6571c760417780a2013c74092b51c1d04ce0d7805d00b601647608e971c621aac9fa92730ade05dc19b8ebd1d8a3b6c25f924480a7199c0148011002622b47648dd7000a06c432d863d0cf619f433c8ebd1d023b5c39e8a1f1b4a014c23c86cd0a5604cc21f88b3105220549be8eb9010e016c02c88529163017402d80591d823a5c92b8e308d9b3b246d284791d0206b4366885703de4df416b940f1d711b3699088b10d9a3b14043805d00b23b049398e30943f3b5c7408ebd074e16ec1da85c90082383c2a983110a660ba404c8caa8e7b3a0475e8ed7074e16ec1da85c9048e36940208e0f0aa60c4429982e91899199e0d781b10cce009c32181b1035e199c01384331d821cf44568ec9000a4cb475e846b0182369402e86611bae00dc2dd85c9143e14ac21f88b31052021c11a8249048e288475c8e8127e6154a510c2350492091c75c93e71d01287e39e88ad1d9200149968ebd036206bc333802708663b0423580c11b4a49d46eb941f1dae287c11a8249048e090475c8e811d2e57141054a1f88663b0423580c11b4a017434680372842021a333c0050e7a4cb475e9275115a3b246eb83b9074e077414d8a1f08ce11ac76095c712723b4c3338dee943f3b240ee8e8103be3a5c11d81ad0182098c50f8a15132602fc28a8a20a83f3b249968ebd0cc2375c01b81af035a10cc760846b0f4e3ae40608da5049224cc0bc818b029a383a060c49f01814cb633d84911b1b136422348af8a9a152c70782e91dad1cf600288ad1d9206c40d7873d004e191432983a70772077414d88af1d8a49d46c6846708de1124760857908c536367628ec90e32077474081df1d2e08ec6eb80351b1a06a49968da500b6021c08080e9283d4cb624c80c0915f17342dd932c8e7b3b144568ec91bae00142e683b9074e16ec21884330c86194475e84e31d824db423a868d115e496449189110dde1bac770829b0f821f3476b873d046a4e7239ec4311d7a1984321820b05ae1cf43c987251db54cb627186eea4eb06bc0d8932c993f13dc6f7482f905e3b02429ce312a723a5a417cec509de37ba333c4f724da3b02249c2e3063232a2060c5af1cad001624980c11d7a01440228e811b4a001412382431d9207b63d78eb8800b0e9c1dc82a109263b3c6eb80c11d7a01447408285009e383c0228da5005207b44298857105e4c844568ec90cce3b14260847b0186001404346679d923a040f6885726423694248866710a23b0402e8473010d214693988508ccf3b246d2866708e63b04ae387151da5199e74082851b4a06bc3338c9f02f205f4ad3816d1c6122b63d48ee090a3570c718466790a207b2060cdd71d9e124c1d383b9054217342dd84390cce130c27495bf050a3a040268e0f0086369421c8029035a16ec2e495c924ea10f445488ad11661c4441788292b9a081c3408ed70aa614cc6978beb023e0302ae6c04d1c1e010c6d281af046a00040bc817d031638c475c931b02de092c18a856f1d2e4c54760527588ce11e423692751d9157260218da5009a0e9c1da95c908f23b243d795cb8f460c32ae4c04d1c1e010c6d28029087a22b4459882f1052572c060c085000a572406055cb809a383c0218da5030e395aadfc5bb0b9a10e42748dd71d9e0e9c1dc82a12b7d49d693a8ec0ab9306d472b55c7890e4dc2ae2c3670461570e02c817d010539be733846b1cdd5066233847b28323ca2ae0c74906190cce199931aab7f130c61255bb8d3e08baadcc56d067956d60d880f289270e9c1dc82a10b9a06bc2dd81b11d9e375cada8e81050a124cadc84e889273a0414281af036256ec26084c31d8a3af4218802703be191474b8447092a124c6d2826304722852adacdd71d9e0e9c1dc82a10b9a06bc2dd81b103ba49f4ade802709d23af411a84330986199c01b8ec12b7e2aac21e80a51166369441495b4ab7f11ac2368ec904b63692adec1af036208240ee8643004d56ee0d781b1147e290401355b98862272401355b780ba1a343309317a62e021aadac05d010d24062f883e3120156ce05f81bcab6308641b78266a897140c2ea80bf037a512c3ab55af8bae486c3e455ad8bb251daad5d241008e5582ad4c6030f6e06ac2ec8892ab4f088413155a5860e561aad1c431086a13823abc5d52a291d2e3a587570cb156862ff86031ad5567e40d88e6ab3b494c30c559ba4a6186a147c0e103950a2e147838f051556663018c729faf46547eb846d2349565e23b84751fc556568ce8fd108f64682ac9c5f310021d3cac852c78bba1cec3e592c7242156461f487d4ab1f15942e7558d8dfa458aa94c5f92a51)))) (q (q (ReplayFast.packedGroup 6 0x21c411900708b2155438883af07720adc03f807d1d9e13dc7698e970d824c5418a8e8702e23b6c046819d1d71084e330843c81db014c6fa8213054e22a4002805500ca021c41188331bde03b46eb421380a63a2c03f8053020222a496e800500aa019476786c10cce37d47648ebd010e19844129259087a1c3425a863d0115014e50f800500f637cc1d7807507720adc00580651d9e4ad402982131d2d014e240805284273b4c454800500aa084c4309321010e1a4676484791d79084e3488213055237ba6f9c3af000a01d41dc807b056e01540328ecf143e4ad40f68ed31d7a3a5c6f78ec91bae11e49f041ed890207b26e8c00100ae026a50fc3af000a01d41dc807b056e01e40328ecf1d2e37bc7648dd71c623b14015847b27c6015c76988230d821a8c38893251db61c2c3f38ee08f3349943e441ed89b249ea032cecf046a07b403292c7143e1604002807b03da01949638235143e160400280730cfa002c104827f0f32082c17f82fd00ee015400d83a70b760ed42e48df51d8237bc7078dd71c6202a427b802d02fa3b4c04286c10d4a4b64412873325d220b43ea93b50185287e76482471d0101960328da48f333b241248eb883db08d433881ed03ba1604002801b143e1a6c99c8ed300ca08d40f685811b4a1e640028dd100f63b040398c9e8f331e6450fcdf300ca08d40f685811b4a001403b807900e2374450f8e8b9da637bc27b8ec09be737cc0328da50d3e3a2c6e84df39be63a2e3d58ee09be708d433881ed0b020014005820b003601946d281dd07720ebc1da85c9067a3744039822d057a1b0432c87490e65374674b823d1d711606024858083db01946d28e81048607b22e6ce971d0208e46d2457d8f4e3a2a04dcdd10302373a049c6b30b5d019604d808f013601bc036806901263b940328def1d723b0427b8eab047e3d3a032c09b00de01a4772809300ca37cc77584f71de901962e1857d013601bc2e4823500ca12849bd869b0ae6395c2e685ae9dcb1b040328e57075e026c03483b900da0adc037857d0b8617243868e870d3215cc772849f0b5d3b9604d8065092a01bc04985cd1de23bac2358ee48b9b026c037857d1cae3b04718844f03062c9a032c3af013601a41dc806d056e01bc0058235020616040328ec5275217322c0c67d052e082204dce57075e024c1d3841d046a001401f8581014e119c2c995bd01351606002803f1b1a49d411a8f5f035e06c42c0802703be019425186bc8b03395c1d78093074e107421980a30b5e3b0422795bd0b0227fa2bece57075e024c1d3841d046a06bc0d8806b000a00fc7af95bf00ca077c013819b00d606bc0b780a70afa56f2adfc06b000a00fc11a819b0946029aadec1ad2b6b27a44c881d1140d024e0d28092a81303d40024093812650240358e30a813024c11a8005007e029c93a8f5f094608d403294091c613d7e14b8f5e8127024c93fc00b007e0012787c75106213a2e3d687d49b1b06bc0d88d8c81273a2c049806d0f5e0192049ce8b012608d4053800501ea3c3c25180649e1f06bc0d881df004e10cc41740659d92019474b4e8b812608d433e8209052e1e92743c6a10e191e96002806900de20ba049c235092a03ec002809300da01bc3d2867d04160bf478747a5846a0e9c2dd92dd1d0e19c435e87a50f56191c3ea86ec9d0f395c2d78ec91d2e3a1c2358e8a9e1f03ec002806f0126125470781ad0f5e395c2d7817b24fe06d45804e8b9e5208ec7454e879d0e08ec78755a5854e5692ad3c7af061956963888212aa7306bc0d881df00f6009aa10c239010d507e93a926ca83311c4a0c540f801603ca9fbc07301e54fd62f283d50f9137d676484731d8117366fa85cc813706bc0d885af0136028c01381ad27e74fcc4d0895303a626e29f9c9e51bfb07344ab4dad9b5a27a26fcc86b114137d627884ef1e5917362e685c30b7617246fc8dfd09da37d2997c1af035a4cba963ce9704823b2250fc01900361a6450f52b58d464a0a25cc4b911d549fe6ed8de108d637726c6c6430c8a009a24ac67b008a12546c64e6f9cde398293ec0410342127c05352579006108a922c46f08ea3c0a7afc0432b79374e05186bc9b670dcc0b3877b067936b60e6895a97cf048c9634bad8fea1f52459c3b9075e22ca5bdc37b04bd2cde3a287d494431d143994a1f8ce20ed42e486c10cb21e943cc8732916b4a7c8e648b3857256d2458c02b0062376a457c367061922a6017802b1ba5214e02695a490a31a6438448298f52371240acdb308d636b23b3c8250105199e33d86668e5b1fbc384466789b2022a19ac3350d4a1a8475843359ebe1aa4755433380ba1162128c1af035a01340a6409f8d824b62032c23b1d01014e33d8d8c800b22b47648dd70cce00140298ec10d1a027c6d2804500863af4740846b048a08ec0608eb91d2e3b140d2825126da0ccc76d88a91c62401c032855b08b1027e11a8029048e0924239824100ba3a0475c8e97009a0cd47078edb013e05e40ce8e3102ef22d4349409f80ba00a41998e310d2605f445a4053800a199c01488ad1d92375c04f8da5048e014c740804d1c1d027e0028667115a3b24021848d1d0208ec3968e9680a708d40d781b1048e09241208e811d723a5c93e93f711621aac75e8e3108f205f493f8ec50ece4db2002c8ad1d92) (ReplayFast.packedGroup 6 0x38e671c83109db7012c2254ed78422447a769cf9321423b26036822a85eb0bd41df4ec58dae42ca760c14903953af61ef85f701ca072c75cc2fd053d3ad61e48e4c9d631c1c32c4eab8efa1962752c27709593a7e1f7921a9d2f22942084e8b8e0a12b26c7c3e11b1d3a1e1ef814901ca072a726c6d52a7d391e0fc82689c870d6420a4e3f8cb238d4113833a9c7b0b246ea4e3987660a8a71ac7710ef21962716c1f104d137d61fc94a09be70f54a464def8fbe53ea446c7b7111937a61e495ae9bcf0f44a25466f8cde4f326f2c46f26ad378612793ca90671d544194ddf87f251e2344c65f0d1103b633680ec97cf0f3c5f34ddd87ba555a3abc5030ead20560e795ac82b7056c40a4ddb87c252d26ebc3cd28ed37561ef94b0907705fc41d4dd187a222a23f3c3f70fcd15661f1855889d70f542754dcf80ce508a099c0790265372e2ee95049b930f74aa3403b80764e6a6d2c06b2851364e1f294409b1f17cca354d89809e4e5264fc4332625316690b92b8838f0f6c0e343358cfa0cd20eac67f03a9287e02893c092770f74aa148ed8bf2564245bc25b284d22ce24d9390916301ec8fd466980a219a210ec4050e0e087491d48af8baa22b6288861a9153178cad948618bc6104490c95b290af051c0e5483385920524457482f87aa179442291e7037652ac8fc482d8bba04841ea81ba9053086498047e78c0e51623f0c60b08061fba3efc0d928551e9606d93328e7b1ddc19e47298bfe24ea2d5c50b0e510c7e8f287e30fbe16ac18f88908e5b0eb41d0829c8e53074c30e469387ee3162348c619252a1f82333c4012869170e1f994a08b6312a42ed85b08ab31d443e9455185720af405694a289eb0f7ca38830a89e70f7c1be81f128e252c2275c5e5037912062fb81c888b31ba4213443d8ee64cda19ac049052e083210ac679013d07be02d84ea83ab013c2a841a980d6042c0c98172833b1a8c384415b88e611e478140ed85d207ba060c317042902a626c86ea813701c40794029813600a4037848d24fe507a03ec0dd0dd500a60148da500fa02a476780c101da0014904815b0b5e399c73584ef281237a20add2451e4611ac78540ed818201a441740c180fa3b3c24a8ec11d7a11ac060407d80fa3b22054c09b093e1e9407a882e813700a46d2407d80fa00a42518da480fb3b3c338802900fa1a7c35e8255105101f676785c3075e01f436086990f2e1ea4396407d805236947608ed300fa3b047698069193d00a6456802880fb22cc64f405383a22c02014cecf00a600a423392090d2100a6764806500fa1cf402980491d02012c75e8029008e383c9ee8eb91cae061c000882524b24e6c3d38ed680fb014c01480a900fa10cca9c8065013603b4043409b9d9e209492c809a81db016c74b40a980fa10cca9c802900a601fc0328ecf035e06b40d880e704fe0a5c13180a903aa215c990808700aa270c01340a99d9e06c40d680e7052e3a02014c05300523b3a03ec05300ca3b3c0d681b11d8201740148087104a4c8492c9279122601f404d80e70e7a4c1204dc4b509ba137c76292b71d7901f60328ecf04fe0a5c0ea8e80805306b40d88029006200bc75e8e8109be0a5c0734053800a01f40398e9700fa026c0298df51d9202a40158dd68153001402a8065010e208c38884eb0dfe001402a80650d1e021c411871126c2401c412807101d2002c03f8ecf03523cb471f8d8f08561164302855902b6041c27f932d11da3c5204dc0531bea01f476786c1000a01c4039805300aa0194076809b1bba3a7c71c802b010e208c38884eb264a0a9c7438f3281370194002805500a601f403980711d9e1b0404d80ed0016067405486a125d2379a0cececf0d8203a4032802b010e209441193210e22401c489819d1c5a13ac1538e871c8e4d640468e430f4e38d20cec68d08b2181421584ff1d9e1b0437b806503521a4c2ac819d09d64c54153815b1d0e364c476932d1e31067637b8ecf066a3ac49748eb481db3ca46f08ea51c7a00ac34b88b7010e3d4c41195a51d0d026e76786c1000a01f4038807300a60194076809b033a3ca47528e3d116e3a1c7a9419d80a601f4076800500aa002c032819d10c24c840438001116200ac0168179265e372a0cec06500a601f4076809b1d9e1b04002807100e63a1c0ce8e9f1c724c94799419d800a01f4038807300aa0194054802b010e208c8038e310d263b6a04dc00500e201cc02a82a7033a3ca474f809b09d506760028055033a3784752802b0d2e4b5a0cec00500aa026c2758e968137001402a88612642021c000802b013503b6a0c8f3d08e63c8a054cde11b9e37546f28473116d01f60298ec101da014c002805500160194764847300fa01dc0ce802b010e20944119321105a401c4898def000a01dc767867d0032002c00d83b50b9202a427784f7087a38fc36086a525b21c34384821b0416082413f80c3096a1bac726874b0fce1cca21ec0551d9e19f400c8693087a1204107833500ca3b3c7858f411e921b0439493591e89120610783350016006c767932d1e2a3c6436087090eda4b6221ec06524190676346847300ca3b3c0d48d891b923744412882324b2401c22c84f309ea13bc6ef932d11624fac6ed407d800a002c767807d116200ac6e484ef265a377a03ecdef08e61a34002805500ca)) (q (ReplayFast.packedGroup 6 0x375a071c1f301c52cde1f38b36ac3b0f9c1df5205ac3a4812b30c29b0d82597e33e86eaac230f34b08961aacbb1ddc3f9565b8ffa5222aacc3d92ab158ce367829ea8af0fd4a2b40e381c60a6aaacc3ff0ffa58ca923c3cd2c36491caac565985a20cea176c2c505d9595e10c87e5880248ea095c3f302550c9e1fb87e50ec2056419342d38f7a0b4c1df56558c9a194c38454758e7617740919474aca70d2c17547e58c0e1f92aa0c37107b25502b28c3c323a9593e0918bf4ac9b0f3c726564bac3648cc6e55649a432586a74bc3d51d2d591e1aa93671bad3a5e4a489512c3e3a5ab22c1dd03be0982a43c803290d518e2f89462ac871bec37f8d12ac2304a4b08564182b22262b1fc2cf067958f61ec84229aaf0fbc1f98d56ac770dc419d54098bea5022b1cc59102a55026371874d0fa14ede2019408884f17d421387d50dba1b8c9db441f87f60da420f56378d3a1962b1ac3a3067922a6a4892b9115158ce1c1841eac631aec133562fac5e199a8f0c3fb0ffa1ddc8f0562f876620a2aecd5d9108d587e1ea961eac5b0b3c414546187ea1bf43039460ac570e7416c828691330fdc3b083270fcd210642088828f8b22644a187c4ac4719f4b115629844a0adab13c2cf077d5896139921f053a012433b820a8e8f1d1c29156238086082a158c6fd23110ab615883970559588633b829eac3f21148f3920505ce47e2aacc1292ab13bc634f8ef0ac3b0ba48fc561b879a177c09481baa9b7179409494daac330fbc208523187aa179442291e72461585e6069132a46313ac91887c8ac2b1f9c69c53c780a24f1ab09d6131a3a0d4c6a4561386920d346935611a48e0bbab07c941103a375a851d0a32181519e1f19466aaab0124023830886030f8c18084208e870ff439fc3e306f25552318c7430c621cfab06c3fd1bb9582e1f9947aac130f141444eb18e0a3ac2b03c3c505195816005814cac070f8cae887d8ac030c34026830aabff0c2c0fc86eeabfb0f8c3ac85f10fb157ee2f784e90b8a154aafbc3e12bed57e6af48043061157de09d940d285557d60b8905aa84f509c6a48b7506a232daaf9c6f121c9033e13c80cf26fd57c633b8673061d57be0ac8c9284070514101830e825704ac3f155ed83c2077c15c55eba60e1f12af4c3092baa0822af3c67d0dd91f963b087e4abcb0b243a987491c7d1dae3df876aabc7191c37655e1857a0adc35282309f2317d45d6c3e30ea22eb27c7cf9d1f2208ec7c74301860223b29e0d3c12bb5577e3a887f511d90a3e2fb83e1051d577629385cea3a34744aedc3c5082549d63ac9274abb320fc0c755d78e6a04649084acf959e2b4c013540dabaa503418453ab8e6a4eaa472c40311c9575618486810619574e03c8172aba30c2c33e8f44ab9f0984134806d24d55736020814cab9319f491f55bdab7a1f2218fc3f910e20c7a9dac13f2769571e1f98412ab8b09b414355c3a406104aadfc809217556f62ce87e29f67091488b4fb187f2326a7d1cfb11f4609147d955af8356212a180c3012ac120f641e8190aab7177cad754d1aab643f4a688fbeaab7556c120824721d951ce3049472ab67177c1e395af824206ea851c23b214556b6034806d056d54360b2950cab4b0d6460a55919f86447c11c9106aab73e9411d8faeaaaf0484908554788965004025829aaa87192c3288708aa7f004c012814caa730f54902476f8a4a1dbc3a48f489f171d840ac8f8aaa0b429c18c90c49fa711ac7e9535787aa4d5aa7dc2c9067153be49b94b7a3ca1f9aa5ad0a11ff20aa485a54b19b4e3aec1248ecaa95701ac0b654a384220d4488954a187660a6a743c5f31d0d0bde17b83bea91b0914848547985921ddc19d547783fe13d2a38d4d72ab61fb2a35c2bd056e1a94a2cc06d0461512e23386b49e33101478c4ec18be63b02a20c89d23ca04b2260c5e109821f229e6c2c9265e225c3de93cca86b0fbc1a78410a8530f1c8ea5427a84e0d641a78cb4a84f2dac1a68b38a847227c942541f8596042c184541987921f1aa04c7850fe54fae107833ea7c70f1c1e28bb8a7c31bf438790b4a7bb181c6ef53cd8592225c20087bf1c7d4a4e38392929e331c1c3828f1882eb1fd43bb81750fa94f2e34c8658a78337e487953b583ee0c3a9d5c1e5061504b6304947882573a5c4a84003825a000c095539b83c63ca29cad1e7296d4e4691984eaa6af479c42285e509d61f2405c86cf27a54d062d994eea6730f248ea53378f7e09dc1df532f87be07fc3a9830a863f0c7c15553138dae4c0613682889e2b039478a52fd8bca1f22974d1e70f914b760d782cb240d4b5e2f283d525ae06ea147c145051d4b5e91991f8a58f43cc95cc86b10914ad603b822ea52f04d40a28026a4ff16cc0e5527587c24bf2932c3f1187d4916360829ca4370f7c1d982f70535483605c90f2a3f718f49a04f5f87660e941dc8f029ea70ecc1d2830a9e9f191432183b3074a09e4186830b009a04c40134f49859a1cca7a2c30b061a01341044a49948e292432c4f41831e21044514f3d8dae3392799c5e10bca2fba796c775252d3ca616580269e471d4c3d84f1987be481c91082cd0cb13c562fb81ca9d57160418847838f063aaa785c2b91de20af2781d22127560efa77ac3ef18c13b961f88ee49de301cc1184eeba4321052772c3ef1a01) (q (ReplayFast.packedGroup 6 0x2862bc1c237223d50860179420810b00ac04252e18d2e4b82bc0c2a71b9d5dfe422977d91f64732a81c5ef09d1445688a9502ac935924206577b83ce0d5c87a577987b65a9ab02c0172c095dde06e829eaeeb1b646525773ab3606e2bb8c3dd0fa55dbe9b4861698b30f0c36b8c58aedb2004476576b900a1f5271cc3df03e238e2bb4c5e50c2a23a48fc5641858a5902bb3c3dd100a108aa52c2c906ca5292bb2c3d905255d8e1e486d729ca576abb0c8032aa545563a89154aebf1c7c48d88feaebb4a7c30e575b868e103ab3bc8032ced5d6620287ecaeaf079c87d57558d3a1172256c6dd09594bbe3db826d25de377aa8bcdcb0e76545aaddc0732b755d4e1fc8690ae4b5c9423c84732279502e116822b0c7a502aba8c205040e002c31e8230ad3f229420a547986ce51e2b16c3e72d3d4ed61b7962c9e670dec9da4e8b84f63a2a419c5d71e6504b61fc812c81db0f844194039807203b240ac3cd10295d3e1dc80290d9e0e9c1504551abda1542a59c3df2965531e1f294c682bf019c0af47998bae1e62b97c3c72e5d0b4e0d782d2ae9b26440e7895aae972ea4ba4c1cf165951de3399476add32a5455396e914715d1e58a81cf17213ef63018fbd0c315d161f983f107de340aba1cb1d039e2e62ba0c30b27060c22b9fc3d30f8d5cf62eb85d9137d5cee1e881bcae730e8419e573797321f9c5d4573598ae1f9c63953a7a74e2792974c3c925d15cce2cc858708c55cc600a800b01cd5cbe9b381bc82c704c40b1572d93d207444c8572b8c0617fc64b5729a466547ab93c07725e9478e41784eb0766478a76dc6ab0cb1137e26f8edaae4b45042369148adc70f1c95454d39f7e3ee42358fbaa2af18f4231515587c61f6288ad6e3129d3ef6a6988f88d2b44bc7de911522ae1a548aa572387560e8418557218c060fcc954571fa53e1052b8ec10f02995c3e0ee970eae3717e43ec5719a9a20bd47658da704823a62b8bc3f311195c561eb92e29d830f847604f939f2642c412090a090c30f44430571381725c461e381bcae1f078414e570daa3e3102b85c5d70ba62baaae3c3c92b8d5c26367802882c7149c0b157078ce619dc18556fdadfa1112b82c675089135962eb85d31ac95c0e1e28c2cae0317642ea85d317d55bfe2ea85d315911d2e1f1874b0fb11a463018690adfb0f840a2804b03855bee1f0939b061a0c2c0ee9296adf307740ef8264a243077489056f798d25bd66108dd117355bce06b8026a8bb191432986f2a84b19f4a1241638596058a5f8c5d70bb217545f850a3a14642522a3c54728b95bc660581d117214e9e0e8898c97ef175c2ec85d317ed44860ef825ea21321146e850f18bfe30a2877cc6903a22e7a029c053163e073c5cd405383a6014a7d4c67b08853b6e33d8eda97770b2c188477d88061df4b2c42fb878e0f141e48bba85eb0bec17a4fa78f760b249d34fa39f5243bc7d3823b048e3e8a877cfa9049208fc7d14fa79f4e09048774fa99f5243c411b82431f4543c689082391f913ea688490f1047a3ea27d7d6f12226445c1248faeade35bc47df823f1f6d5bc6120823d22615bbe038807329f55bb611b9092add7175c2ea8c86add314344814d5f8bae17546af56e787c206b4794d2211e520efab72c06f02095b8e46e861aadc3480c20a55c38792570ca0c4b7b83e22dea240c0db09015b7e602834d18655b764fa89cd2a3e2832b6dc3f1250a576c61654a987ea52a26bac5d70baa174c6ba56d991ba1872b6bc5ff0ab95b562f98d92ada7005c0058152ada3374490c95da90cf52444338ddead9f028408256cd87e6326a454c0bf0db222a2b65c6d910d1546647695192a515b2633c86ee873f0fdc1e587b7073d5b1e594808118f55b16150804d29855b0e37e954aad83079c81444fb8dfa0f4427d56bf943e303498584e4a5fb0f5442291e709d64bf405c9632ad7b377cb5dd2291c99583e2f2960f114d562633c95890dd55ae60f39066ad6f0594112833ead6b41bc6069066ad674c2ca1b81c2ad633144b57cc2b03ce3052b56c6d717cd5aae33886790f6157beaf78c60ad5319c491f56a78be60722b52c37104324dd433356a38cfa0832b50c31720e957beaf78b28ac27584c65a8cad068e32da09cc71b22b1037e06f813903853dee39d81291ef558f61ff963cad3f1b943a687d2a88f511c60687d0ad3b1644646569b8d9e170aa28c3cd28a15a660f38cb6a8a3177ca28569784563b2403b81a6ad2b06ac5d256939292147c4495441a882103ab48c5990b5d5a3e21d919c81c317dc09c80e0ac5b0584b16520183ce4802483c9070fcd5a3690192bead17161c64951238eaa5292158c34904220ac4a6b9122ad134c1c145546184da5182b43d4ef114d3c561f28f1490af17cc1f280df10ad501e0e5940705355a161ec9488ac9f047cb2756838242409a3e2c3cb05020b9416c87c4ad03511c60687d2acff02e4920567d8ef605bab3dc1e7212559e61ee948787f6521a1cfc6fd04da0e7ab08c2c52c2159de1ee9462aceb0f0c17740e181c20712b39c89d2ce34794b05566f87921f22960c6a7258159b60919210acd709b41e5880aacd30d2c1775667801a00740a856658e1e1ab2b31d5612b56054216fd25110160b7c1444d7b9e7a35ec36c8cf49e7b1b5479e445987ce1162775c3551dd6) (ReplayFast.packedGroup 6 0xeec2e583b70b8e010c104931f26a6045c01394f32f4a02da2b8d353034a0c3203dc33308f2119c340867d0c7a198421483b1076e24e49ea805500f201ec0378d9d1b4636f46e08d950d1e1de46df86bf055215c46e1879b067209622b8c1d70e4a0c8431d8863042d0cce765830783ba19dc49242598f7a1eec32d4063a69656e4458403b80c63b0c0ee803b011219f4355824f1d963b443df87bb0e2a1c2476a424b890e16bc73840898f7e1ef42198eda810b1eec384406380c6369c042803b049e3b2a042c03b046a1efc3de868d08e60224218868325b2021438981ef01531efc3dc8ed101523b1a0f7c7191da902160f7803b01121efc3de868308624b64239805d12264c8476a84ed1d8e4fbc72d8dd9031a02120f7c03b04963aea044c03b04963aec04484730d1a08d43d98ebf006207bc6c88571031609620f7c661006208d40f78307126600c4239868d0f66062c6c58259af2a24444879259200e096410983330bb6147c29c84a90c0a4f620f7c6810f7a1ee43ad852b2f2a490c12c40899d7e08d401d824b08e601749ac89132642022475d818d1cb500ee74c803b00c624543d68dc6807735440f7847300761c444878915046a1e9c9ac8ed884b3198423c933083df354448a82592f3e1a241be81ee8d135e8476342ff88f23c3212cc9150f4e00ec388890f1aa21a3c78b823510be3afa01dcd51122a00ec23d847906fa3afc76381ef8cd2065602883bb0752373202bc65d0cbe3d6c7a381ed1e6100ee11a89151aa2015c347805b1d7e00c433081951db21ad43308911122649649909331007602242958e1102f2013417e8151021638cc0c08e5a832b19843de87b905fe1a043ad852b087e490ca0940579aa2245412c82350f7e172c1de85c10b720774218868300ae06549608edd0d123b643d08ee2832b015cbcf81ef054e3b0c9ac8ed90f1e380a02bd79f0d1e016c9b08315121e244c9908e371daa1a8c3508ec31dba4c9471981951be213bc02b8e251d8d065680392e10aaa01c40ca8e5b1c22061c0004e37af46244c990805b010e00ac712d3ef1bb1380e3dd96649b9b4fbc99682a09aa3245412c87ad1eb12456031891504cd3426085856f032e574a48ac6b703ba19dc49289151d761efc3de979f0cb2342468dc7a91e7534261d883b71a1211b43cb833b1dba1aec54283190f523ada684c7a91e3d245648a80631b761ea46e349258f7e1ef42199636922b018c3578266805b00ac0168dcc91e71bec684485f88f21ad241dcea31d3a3a840f68ea8906f016c48a47798f7e1eec0ce465b8d4e1de2044c4790111030602d84330f7e1ef43dd81dd2f3e196432d883710761de40608e4890771ef43dd883a906f1ef43dd883710771de47aa48378f7a1eec23c8f1b0ef315b43c3476988e611e478345718cc250522b5cf1f08da371a12bc319064238da033c3171c91018e03187931dc5018e033939d0ad6119c12b824d046a0ea41d887b90f7615c403187790ed23cec316841d10111da62358ebe82bf3cd42358f1a80c717042e3857300860ea41db86830ad2111c993852b0a9a0c341068f1500c63bec7598e491c4a20ec7b2406387520edc1868ef307620ce40318e9b1c6e3bb47098ef90642156c084815f1a36047c5e940639de6018c7178ea11c1a3abc18d855b05ce346a031c31900c639147018e3b0cbe0b9c39289252629018e031885f11e61da42ad8f311076386a3b4c3190f7220dc6a88d1b0ed21ce47114571a73a15ac233825707520ec42dc8f4b083a396c76384751d7e1a0c961942d082e01bc050805324e215d42b8542d8d0636227a5c06f08660edc1d8825700ce15ac233825b00860eec2e583a90b721ee43dd85c703ba028407c80fb083a072405b8027022e4e042bc857f029e0c1c40487b09ddf014c2b8cb29035331bc0e68ba480cf15ac23393db049a095c2b5939d046a119c0d48eef0ad215c42a680669ddf3afc70ec46b1d8506a61d883b7035250b23bcc77908de11d478347799e4a11ac78640679de6119c02183bb07520edc3418569088e4c9c295830d041a037415086cf092a3b0c2378f4b2f4e3bbc0338ea31c3a3d1c18c872526c20b9c49241a983521e4c79d41a988ce11ac23781a92f3e1e4c78f41a98ef218f402183bb07520edc0d4878d061a083475f8ec7092a5ea648582a0af4f197432f8f171e8e12547ad539d84b63b2a2b5c25b1d964e7412b824d046a15aaa16c33b033605c29edc56f2859019e75180671e49373e39a86cf0f8515ae3888e991d76018c719856b1dba0c6498a8ec3091a4f6a2b5c7111d76018c71987110f760d042b88ec31b9e4c5415383150ad63b5427b84ed1be25e9607c8ec6a73b093412d8235121e3b2c9ce8e98af471c64763539d8d1e4e7476c86b50cc24c9c75f57a18e323b0c3518ed4af3f1efc3de81dd08621a0c32c579d8f3e3c7a779c68d0d1e3a82777cef3092a3bba788cf2b1e2211b46dd4f178cc2197c78b576b87ba5daabcdd29b0b9d55460a6955102a55e6628897978daa1e62bcac66108d64c12bc9c3db038542467c7824704824242aecc1212bb2556abc8c6fd11195e3e1e986d70f313c663dd8f18aa370f8c2f5951aaf1b04840e7953924a61ca2bc5c3df240e4cdc386534580d601049a257898a663462bc3c23706b95e1650d8a1d068e))))) (q (q (q (ReplayFast.packedGroup 6 0x27bc2c784bf0652084c0ce832d15cd12fe278851513dd0ca627889ef0a2a084c4f785e503561ed425f86010c3623e447d884523ce54e427591f927ea14c447584bb06510cb61968ac8897f27bc1ea85e5097d0cb61ea85e52f32393436a85a929bd0676196819d086218943158e631cc2484a2a5c1192a7113c6109832d88624322109c9ef07aa1794109832d097f160c2c985990b1e2bcc4c18ae70a3e12fa260c6290c46484a25fd55b0242116e42388d90a6d0cb62f2845b065a5df222dc5e52efa13fc218884509d602e48f393f50d9e139419484bc86670f5c2114329905a16644bc421393de0ca427f833308b6084c2f291cd11f6479c9fa8431108a13ac05c86cf09ca12f62c78ac888b713fc2c4845b1591084e5738ad30bde084a199c32913de13fc1ea85e50ca2192c321865508620c7447d85930b32473456989830666556a22fc3f30821116e2f48212866721344a193f5114e1b3c9e88a48865b0f5442291e7098213aa194c4bf097a07ba193d23327e90c7642291e72a7214cc8fc43078e6a046496b42c1909a16c2125c7bb0c16484a120c62d1cf618b431086271cfa484a109c4350862568c27186cf017207be9c893f4833b10c48674195865a0ca20bbc6c10d8a0af208bc63d0d990306091811f175d02266558bab02422cc202cc05902ed021eb9294d280f71d64a52406387a61b5c2eb87c880af494c30a4051ade2305201dd0b1048a42a201bc03d087d00ae2f5976a8007000c01d8037143e06547634003806e00ec9e38a1f00a20ea41db84ff000600ac24c93270a9a49ec18681a5014e01a406e8102805700dc34192c50007000c01583331d8500ae0018ec3006e5e7c35181ee80071efc01b84310f7a1a0c00192d92f3e1a7c0f780628007369c02e8057006e5e7c01d93c700061eec7688e990b02376401580891d9607bc03d808710461c44bc0870e81131a6422d40578e3600dc02b84971d9501ee03f83bb077a0ec4b8c94b080c713b47a8403780f6018c18380370e363b2a03dced1006e13fc03d82c0806f018c7638037060e000c125403781123b1c01b8117063a03046da4117822e1de46df41178006122c9b981168183000c24f85af1cd100de01b8063863a3b0a01bc089006e1de43d68f62806f022476380370cba1de424386af000600ec1d883b71dee09240ce927300c60ce47208ead195e0c6c060419d8d561a9c75688371ec102267638715006f0c7476183071d961efc3dd819d03ba00dc10983270111084e0018e990482369c245802c806f3afc01b866100064fe476a4037800600ec48892591da216046ec8037042612d4160431d88be0c72042c7bf0d32021222fc7bf0f76116c4288ecb00da01ec160871b1da1116e2768ed4864f19f4768431d80da3b1a160c7bf0f72597a154c51f27b2484210bc0fb039107b692a8616822f16bc73a406d80da3b8a062c04d27cd01b63d687bb0f7218b440483a90762107202bc003005b16bc72d40038006015c01d93c708ce15a4455802c80af000c02b8d1b000601b43d4856a80f700ec2e585b909c61604270402d87520edc3aa95a6800701ec036805708ce00ec7888dbb1e56287c9e3927b0ad211c413f82d7096a14ac79f93ef0a9a378c710802d1ce206d40c380c5000620d441840a98ed236d42358dae80f7015c03692cf00f611cc2358daf022e36da03dc05700da4b3c6da8f2508f2045c783406d80ae01ec05483b1077601a403682b70f761c3c0f68f251bee13c479741ed87620eec15b87bb0e1e07b46fd84ed1bfd07b63dd870f09ee13bc7a140a980ae00ec1dd83a901f63b0c054846b1d7e287c24a82a0822f00ec0ca8a1e8153015c03d806900da01ac054801b1c663b0c3df87bd03ba045c7538ded0cee196434c84f71d59045e6f887bf0f7a077408b82a91d963b5433b93ca822f3b0c1d883bb056e2c647658e5b03061eec1d885c118861efc3de83b70b8e077433b86590d360d0c2b98c33187a13dc18e83268153023c03dc04300ae00ec03d86430416119c05383a9076e15c43cf87a31eb238742188ebe80f7119c01d8043014e0ea41db807b01524f1a03dc03b08ce010c03d801d014e0ea41db81dd26a6069408b94f3281a081208bc03b0086119c05385cb077601ec08b81a526a61efc1d485b90f720edc27182172bf2575437582a0822f03ec07c80b680f700ec0218467076e171c0ee8117004d015e233805703da00ec021806f014e10cc1dd85cb03ba01ec07d80f9016e009c10b81632701085e01d83bb07520814105867d0541045e98f9353022d01ee03d8ebf06665e7c35181ef1d8d02a6993857080af0ccc03d846708f6015c3598433089a00ec3df85cb077a17042dc81dd1d7e1a0c9e3979f0ad2022496082d70d4614ac10b80a91e863d842a58f5d0e4a1d044908711264a117c72040a98d061c54054421790761c54756405780f6113423380572f3a3c5a02bc03b278e15a43aa805683db01ec6d7979f0d4636fc23383071b761c646db803b143e1a0c1dd83a903da5ea203dc4330f7e0eec2e587bd077a17041d885b90f760edc0ee84290666198423c807b01124b0432c86870d4618ec02a807900ea01bc22d8d9d06860b046ca8da31b8636fc19082a903ae33fc68182170e021d7c9a4463b866611e403d846708ea369c0ee84330076) (ReplayFast.packedGroup 6 0x256c0e989e88b97172c4f04a778b12009400d82bf02de1cf457b8dbf2bbe014c53b4dbf8ca2190c657974d141a12044fa86eb0daa45a2657c50b0c0228342eb861b120a22944ad89e1104627a257bc3ff0ffa0ccc1ff87fd0b12009400d82bf02de2a4449480130296256c4c889e10b96276c08f900495d7174465781ad24252a5647c861c95230ffc3bb836d067a0e8cb2d4a778b12256c4c8819d1b7e2834575953f2d0627ea353d59b2c3516c616495e88b131a9c2c48a770b3216442c386110b621fd44dbc50b1243146c86e466f886219bc86746a78b1229dc2c3892115c2067435389b7135e0f24548492194ee194432187c10dd616242cc85910b0e36d449083c913fe27d4548c5ff2f3124862188a9115362a5421d86d52199162653b85990b22161c2d78af71b6a27d449085891419248632886430fea24822c4c5130baa1b544ff89fb13d217fc2c492a49b6b0ffc6da4af78c222bda53bc611130629dc57bd5b515c31ff4a4f4a779306142c53b498381b649044c14a778b2237042c386010c2e23ec4228dc515c226dcb0d8a77033a3e4457b4dc58b223704300861711f6211447c88e10c0216642c8843313f627bc4c8844f0a3e36fcb0d855f2dae276c0ab837f0e7a278418d917e9b8317642e989b29b7f1fd46dec19d1419365621984311b2a3f5c2358dbb88e63f326dac7fd290536763fa84589b2b10cc218918b097a469241ed55b024220f2575c025002610c421b85f10e9e2baa6c8c8c311fd16c6219843115ee2afc22785b1218d362e22784f89aa3050430a4d1ba53e104267fd10911f529be0e981d112a928c60e78cfe933729bc5188dd11335340e2eb85d515b133fe30b9253102917be2f78552995f17642ea89ae995714142549442975f1d4440188ec96631bbc8aa4af389022486a56892095d72404573c14b0aa52b4eb0d94cd0a710646040819095931cec8124ab7804a004c1f28ab69587036c2714ab781b25b540a881c2950b1cec84e4a699d724f12524c60f106929062829514944b1bbcbb049838ca2190c21a84310bee036c2748d930dd925ce06d8ec092670734775492584da37ca490c6ef2a5124561f481ca921f0d849d9483187ae20c2447c5f72ab9132672686d5127e230c264485f87c60c3239ec2c908061cf242dd0bf1f2a11cc860485188da3e72427c79704c920ee21a84310dd203749254837879e485c6e548358f7206b42fc921290630b241b0830c90470f24a1a47b3917e1d5a3c7c6010ef3140c481466f88664354297846b21bd19ae1be81f1061d1896929861c8b832b240908978884323ec45f94dc842f0fe47de4037806e484c21082171cf515ae575819d1365085e0d686250b1610c478e81ad004a004c0a682171c4d1086218803724263c742198f39074e06b41d7856b0342068c6e284211cf611b4ada85950b5d15ae2188f1d086e389c2a982178a6627ea01bc43308620edc1d480031e7600dc10b85c1034215acb488e7c8b83000c74a84311e3e10dc71485530b81085e18881a3061500de2188f1f00060ea41db8025002600dc29585330ef238a40a8830b00063a542198f3b08623c7c325801b06ce1ebc1be8f5904621e3c337403788623c7c33580031d2a10cc79d87bb004a006c00984370f66154c2c785791046052c10b803712e62b0c55b8a6924b20b944888eff2c821ebc5428f5906e24c1412380a71b8d085e2198f3b08623c7c1d484690ad6085c7a6482380063a541d483b705ae0c2c3d7837d26a23d646e382470cdd1ece0018e9507520edc325801b0ef229cc18583670f5e0df47ac8a2504621e3e11d8eb68ef3000c74a802500260b5c17481511c511da621a84371ece3da42e7475f8a165dba389c8fb23ce372a388c353082909f60f8821904f91c0620194788d9b228c46e86bf8a16186a35ac1cf02425dca355d2950c291a9e4d2972d03391a2612d820a8d0f06b42f6824a8d07473c376465d957e06744d5465b8daa1b5c52046558036004c31dd2f1014d18ae12d86bc8c530ff4966435b811a0c6442d835a8c4b5d345034623a6fa223c1ad45fba6d214da2e5c15913fd170629982e914e516c6575843b15b1162697488fa8b03164c4f745718bd2568a25fc4330ae2160425f8e6708d209022c0c4331cd211ac2978e70897f130425f82408ae310c473190cf1cc213020cec19d086242aa0cec19d0a5e15c423590b08ae310cc856452f886614bc3d490d48a5f14bc233864b0c8611b43d48fa10f2e1e8c3d790eb21d21af4862823504b6095484f90a72a0a00f498a884f26f914be21887a9219d13c6219843109e2431c23790ca89e311a423a90d2897f10cc21890cf08d2435225ec4791fa50c9e1939538865b0b241ef94f4863b5ca46e842138bca537c9fa419d865a0c7425e821313de06cc0ce84bf203a1664a9f44bf95ce04842cc8982833b0c7425e832d15ce06744f783d50bca06cc0d587c10f6a194432180250036004c0108515159e17ec37584a91c9a1b5449b89411d9e39cc40e92132a7217f429788ea897b084c120c2411cd639b426090dc865b163c4f7432983e20a7a18ec2130bca472c194831d13de10c447d884523ce13ac9fa80b90d9e14542724329833a0ca447d884523ce13ac26193f48653084c2f291ca863b084c30e819d13de23ec18e84bc833b)) (q (ReplayFast.packedGroup 6 0x192c00d976524d525561fe923a8cab036414d456b823206ea1c5c7f92539090632a89c5006e281cba6824084fb415c0c38fea848309f427f8037140e09041c596770bb2194432186ed033a29346ff8dd12e762b6405c8e328717195401b8a07071609444e0438b806e281c32a8241132e09f427f86032f1e59dc4df4241806e281c1288037140e19546e0827d09fe09043008955071615ac4d985f5100628c4a338a7292ab00dc50386551b8209f427f89c50c2e23ec42289551cd225f42fa880328ce25921c5c037140e19546e0827d09fe180430b88fb108a23e48f2838b132e2704bc79531137e59e44cf438baab60e2c1e8947b14a1196e1e8955a848300dc50386010caa194432186ef1b82271413e84ff0c2e23ec42282411336289430b88fb23ce39a432d8de31585266e009802101ce194432186ef049608344cd897d132e1bec71d4a25900615624c3c36127c925f640a961b12f9195632886430caa17e43eb8a248cab1f5c01b8a070caa5c2c13e84ff0c0238da32ac7d70b1e19524b0c97912c2240c4c34e6992c25e3c4c34e45a51e391411b8fb29c773fbc84d828521c12be61fc92ee957f180c2ff8af8938b2714a2783810142190c0098abf2a8a08346cac7a904d12afe4e2944f0f5227141c080a10c96190c00d801304d2099c10693ff24d527164e2949e947b0ffc3f649c59006166413e84ff006e281c4e28a3d157e18042eb949b00c52716321864b0d7a194437689c50d6638ec8ad465584fa00dc28d427d8caa166413e4caf806e32ba32ac6551b2a00dc50387d72e993716125843321aa13b48734d95806e281c28590ae84fb27bc325864304fa365473686bc9b2b39a46ca427d8caa00dc50387d71b8a0284736974d04f939b63d492f09b8b19546e280f50c96190c35e8e691cd9371621a843109c637142724e6d849610cc4e286b3236a469427b8ffe9cd300dc6f8c507140d378e3e493f507a6265a56dc8170f911956328864302b61bbc32a915125ee092c8a9465d8db237d232ac7a90ca2190c377815b0caa196c8dd46558ca2190c37787a32ee109064e08adb1ba229420adc0370a16281a01bc807006e165c2c986550c4e17b42f584250f5e056a01bc03700561e9c21240378b2e164c32a8e69006e09040adcdf102b509062c9864b0c864bc435e415b8b5e197201bc59309fe188432a8241006e1e8c2d784330862378c0ad92128d071a0c3754e6b8f4e00aa734c3db28be105c0d6801b00260084494842501e60ec40d192130c4204142c98383014d37c62188df09cc3162c0a847698bba147c0919516806f00dc3b44e45a22608ec8984a6f94de5c5a713c8dd25490dae1b593789557140c5554e218a0627d2555c5071555380e8c0917308d645ea487c3d7121d37fe42288fb239522361fb888c9a07073c31288149587340c56c8aff137e293430181cf2b363742343cfd11c4e3f522e0c7f924bd092eaa1824b195d15c621a84311585092e6ff84ff2a861a1c12585c10a0a26ba125c5712ac6092a2e0c5932a8637fc70185970d0e10cc2188e210a1e162c2e0953f203211a480d4e219bfe14145554e039bfe550c70184ff2ac6092c27f857113ea143c7314e1d8ff618ba125c6510c861b3c37585e90052092a6ffd5431c4237fc70e8cae9c8328342eb8e378c2a23ec8f396dc9c3b1a1c70e4e298cb64392713c46b1fc53886aa18e21195d371632886431b8a1bba710ce411c6e389caa183ff1c4219443218025002610c401095511cc21bb471485e90c4e039c32d8ff720a2465c72281b5135e26cc733c43b1cc7164c2d74e298ca2550c30587bb1c513986328864b29021c32722c6510c861bb43dd860b1c8a17a4313865b21b1391632886430dda10d4218921309d2196c7674e418ffa550a71dc9cd0dae283232dc65b149a1b6456c4e37aa8609442c58a069c6710d421895029c53192c909870d074e517a713ce272a853886aa18e211c4f1a1c6574e2591da153cab04e21aa8632bcaa18e111c41056e0ad8f569c43090470ec5971b5b36b44c84e1187b251ba701ccaf2a8537feaa182510482281a6fdd75f0c3937de2d7974d014604126f9d19d235611ac8dc4df19b2a565caca4ded8ca2190c1f494ad0dde1f643cf925a9bcf36f44c84de381523c42575caeb0f72340a454c3d1115137663018a129b9b1b646f34dc787b64b8c3d5945e9b8b17d43764ac38bee2b0a6dfc3db083932be1288a0695ef028c28d495b87924a9a128c25115ee16244f0895b13b627a453bc3552e3e16aa2e5c9e1141a276c0ce83cf13225e644fa89e1086a10c406d85f709d2138c36784ff0f3109f6278843308624324868846b21ad09462c487bb0ca2192c32180250036004c12883a1074e0f8413e877706ce1cf4944816f0c1a4ab42bc87f30f3e053418792d3279109f62c48af713c209441f183e104fa009400d816d1b7e29dc6e2427d930e06744aa42518b122bdc4f085cb0fea32bc3dd86510c96190c012801b00260084201877706ce1cf494482c902de15e43cf830d061609449e4827d1f4d29de3fa858915ee278465745cb8b1229dc1b3895b00361624012816d1b7e172c00d8589004a05b457b89e120c929de57b8589004a006c53b840302da36fc4ad89e1003600940b68dc58b9641926dfc433086e18343ba857293c3) (q (ReplayFast.packedGroup 6 0x26bc2a688110902053a0ebc003076e0ea41858efb1c9201b418b818316b5023603481a71b1218f42c3845c80db000c77d8e9305ca3d92034c06f0b225ccc31e92c2806b3b8c3c98035005a262c4d9899f13c21abc00183a907620edc19d826100da394c046806926a60c247048e511cba124c73c408d9b4e11ec7634035931626cc4cf8ee30f3e1e4c4f08003006a10247298e511cba37ac73c89db00c20d6a01ac79f0cbe000c1db83a906160ec43c9833b13c21ee43dd8e531ca239746f58e791cee075c34789db00c20c64392808d1a2a298468f8d2110ba571c93c8909113e4df40f5826f24a200d44864a0d8bae180c56d499f933e00b24ffc003141a11cc7768e8d13fe386c0c6835e941b000c6d08da91b3209140c4835e933f3b8c4d993290d5e2834316899e941b0ea44c583b1083a283251cc1c91ddd28c628f8a138bba545a506cee30f721eec4044a07808a11124ffc0031dda091474649fb862e32a24fac941103a20524f0c00313ea278474249f58006091411f8e7e93df22944f4c3472c312786122823b1d35276e72e82e51ced273618d8e2e9383270436b86d51995270669886d919a526ce76587a91dc526be00189af1d0a3a441738e0a935f4b2c17282e91c2526ae34f825528b1260e0278982934b016ca104663803630aa17fc2ff08f611d46d742ff85fe36da32fc0030cc6197c748499f9d962646763846f1d85262e3d68ee291e71bfc47949838a9a05420dcc121037125e6009840104e60b2444b92dd03625d3caaa80272dde58a24b6c3b3074a0c22260c4c1185525860f3828a92ab004c06596f281a7004c06992b2906b20d482d8f9502fa405a41acdb91ede05ec7c040898182022235fc0130cfa027a337c00f2631190e8778c848b13433429990e289e31b645dc44c197260744610401b9726073c58b401389e2281c0098589003509061b293d68037004c2cc864311f213042788a071bb2006c00982411356164455885d30c36260c55542418c8622741208a1307e6006c1e384128ca31d448854643848259c450944c1898213c46f844c1848213c45038a1300361302297c3c329ed094622c879f2439006e278801b13fe161c009401b940e006c29789fb0026260cb7f85ff04a2283432186151c8223ec3ef91e71b96276a321c01b13063882128ca0704a21554524801a8b9754944a7401b803613c4ada4581aa4255822b8c8d9118114be2c8801289e3165c00944e1928223748e644c1ace22a5225fc3f30c06117e2eb895a886f0fcc21ac60308670f1c2ec92a688634cf447d403787860d542084013803600dc21a8a0704a2004c40489e10cdd0676301815b8a2600963558dde8027004c0ce80252482598c2fc94ad01b6056a0cec435140e094401b8579157e194432180132daa0674712866f0862036c3768e32886310c40e98432833b004c2f98435140e09440ce443380365ba2218c9790a1a25820cec01b1012490406d8dec8027004c21a8a0704a200dc00d974d134a270433783f30f5213c430e951111f1004e21a8a0704a200dc00d8433086210dc0d985d92e9a117c2bc8abf0cde18643cf87a911f223ec73791e5108a004c8e481190aa617c44044013833a06cc00d8025002610c421b8a9f15522a9c3dc85f10aa604640a587e703764f7454183d114ae225c51c445f886a281c0d9974d006e006c2198025002610c40a6845f12da2a6c0909019203611ac297901e88bf10d401b8a0703665d34128866f0f5213c430e88f911f6479442291c92c16262c0908af0886b00dc2c5801b0ca2190c0128013086210d46d681ad0bda532449580db0d7e1bcc50689fb13ea273421d86db1e2613048d14435897e00de01b8581140d092e30587ea806f00dc120c01b13d100de12089ef006e163c22f858304a21844307883512aa284a01bcde7086a16cc12582510036376430886510c8600dc37584e10b9603649e9443584a2184421a85711bcd255628586fb14dd1afe0128d9302b6598a2b8cd9309c3194432186f30036202471444358ca2190c21a84310a2a138427180dd0dd9117eb7f80371b810dae37d8fbc8497094412588f9120a4794452836b2c1629721b5c12d250a2bfa125c25100361804308824b006e5cf430d88091b89092e57586be8483006c73189e1140d056e3288643166100de28a857080430f1c22f401b806e281c1288021006e281c300801a8043056c1208037049625541b589b2803728c400d899f135d006e01b8a071322056c00d802109fe144c0798df6935f00dc50389af0c2928c60ad80371367281cba682410ca2190c06c87d7156e52b4bc986eb06524f14062829e93232644120499f91f247944d9415b82b6267c6f389d39006527a4dfc0e9296926ce5098ddf13a5267e120815b1323194432180d90fae52b4375883b870a4f120adc24107b21944321815b01b21f5c92086eb278626ca0adc9911b7a056c4d78037140e32bc6ec861b11f249748f28241049620ec50989f51bbe274c97980e9133d26be1208037140e17442eb85d90baa364c4d7883b137d2716375829e93670904328864301b21f5c6df8ab72f261bac75c499f8df6529a4cdc80308b1265e2fc9760930f0fec4c3497d86c24a224b2c6031bbd192e1fc979086d709041ec824b0c9625941fe8273244a0dac78549658482) (ReplayFast.packedGroup 6 0x15fc54b8be7153937066db898d039a27926dec95f130a258c32280110046195c3ad815112f6223c39d897528ba1b6c8e14db78b2e255a556c1dd1f2e3db49868f9f0a6629c24b7c0110046054432286570eb625bc55d8a67155a048c56446978b2e1a5c4bd4daf8b261af24ddc6530c8a1bb40ee8999137626540f3910e9b5b42447c790a50472425a4bfd09f218a0b8c4bf4da9908a479cb0f92052129369e3298645239e0f94375970e9b471bf436b91629b33282436b89c8937726ec36b89949a630e1c565c0a122412ace1629246934f372c901803692ff0b9496b482780b626344eb964b14111a5e02d8963130a592c4a9405b8c9a006401186570b2e162c2bf85930a52118c698805b104e25fc4b18011004605442f587b92cc6254c094844f1c321a5c2849048904f165c2c5857f0b2634c402d80190c9a118c32280110892195c011852902a217ac3dc882700fe598c4d28d991b46386434b482780b6191400884490cae008c29481510bd61ee4b318827134b04840918998904f006432684630022008c41389a51c323dcc82080a70d2e412423a816f2096402c12e818320791a5e329801f0d2d269600c864d08c6209c3298011003e269470a8f71014e1a5c00c8023208611bc0b79045201209740c1903a934b006432684630022008c21d846908d6269428b8d99209e05bc053825d201a060c81f49a5889e2b2a413c653003e406480d8e0708d2407434bc6212889016e008802302a20774533896f1566048c28f966300b6269c1e685af149a4044172883c80b72acc28f896f14ce006432684630022008c0a89663134e16bc1e6812303be077452690112026406c17289a500b608e434b88272bb1368e239846d203241140c687af20753686040812306ae3dcc7b88f6f08d61ebc7bb4d999b3236848248477208136862368471208536667b98f7108d23dd2698c58b13ed34860b393469a3f253ca3d4d15879a0734b23496b9a2a0d2c1a3896a9a2b258c1a78a629a13004401181e303ba0c2c18487550299332e3cb833a995f1b5c53e4ca9945a257c08f899495ff2bfc8544bb98dae26125d5d0b316b70a148494b3194d61cec5624a8583ce2a1257fc1df03ba5bb48504af186b64a32575c3472c212b6e28294a6813b02740f9825e857b0864944409f857a027c15b4ad984c2391450a4ad38ef65a92561c2c906ca0c3255fc7b50bba224a2d6c4c70b5a14da256c44f09f909ee13d84ac956f182c70e4ab181521fba555c5ff135d2aa61c18dbe954f0f24a7284128d7f09cc35f4a9f84e6499c35fc2b7243e1afc14d4a9b889e157a54ac60b0ffe0ffc3f74a838d9e4a8a539c43b098929be0e683c30bca591a530c5f92a5223b44ed96c894bb1b3cbb04a578c1617ac3f780a90fe129461f98690949b177c0948ad28e630a4414a83be8d371a6c398808c9493182c387431786360c5c88e4a39a0e60c6483449ff8a0a24c24fdc7d50b6616ec3f792210671004e056804700250bfe32383670592192431e82fe93c30c3c50f95fa93b70f9c59b962d24b61b7c04640a98d42496c36080a88fc31ddc3f049cd80ea49c24d9c6c10d4602324d7c5d30c31267e28f85ff0abd26462f485170c5d262e1ee9256921305840b2895490bb012c26f844b0f0719fc3ec474b8d8602c42594013802647ba392c0132df51a3e009874a8d13004c9cd465f80263ca232cc0132dcd188e0099296884f004c213455180265792249c0131d6110f60098f18876f004c78143b180263d7a1afc01327990d6e00987828683004c2a84339802610f204fc013013d0856009821485ff004c71f426f802638d212cc01329e5095e00994d483d7004c6f7415f80264b9a0aac01325b102a60098154811b004c32c40278026009a02cc03108da0162036c60d0eea1faa033c367251100d60218688805b3b8c4c589b30d5e267c01687930f3e01b401a80671df6057c9ed834100de3924759831703d5019e3c98066806b3b8c4c589b3133e00b401a806d04de023431682ff015236a423c8ee6815301b401689b31316267c01a8ee3011a18b413782ff0152278412c83b707621d7419d8c091a12095a17fc9e107520ec42dc82ff04b2068420e80fb147109663ae83b707620cec00183a9061627842dc8417135e096465681d117550bfe00183b707520c2c2dc85c71df23b9c2358eed00de4d4c2a989af269a384a137c6af0006098212cc003076e0ea418589e10b72171c2a989af04b2382c7068e231c2e00f418c862284b3000c0c4835f1cfe3a2474883192f1101b64c589b3133e1abc001826104de000c1db83a913160c2c77189b3133e27841d89335067209643c98e491df63acc03689fa84df000c1db83a913160c2c77189b3133e00b401a808d0c5a278435783b10b7209943c9833b00ce09641378417135e2eac65681d127b627fa137c54d032e4a1a12ccc0904af095c4e68e9a80cf0edc1d8833b0d5e000c13283a90616278477d8eb300da096465493db00cd09666e184731e6902364c893db0f3e26441d883b706720964357808d1d363acc7518e2f08f60c6c6d1806f03d502364c883b1076e0ce412c86af011a0bfc03781eb04ae019c77d41eb80060edc1d4830b07620ce462289af04c24d4a0ebc58b029d023600183b707520c2c1d8833904b202340eb8257188a)))) (q (q (ReplayFast.packedGroup 6 0x1fdc47640c192ba03044bd495d934a26c453849158bf2245220dc96b0835209e51b895f069e28ca20dca5f15020d544b343a987a65e620c9c3a907f6106c1d081e303ba0de41858309032625740ef83170f1210920c9c37903be006401181dd02da064ca4f825f104d0c5e4b18317147241aa18bc321062e444a4b1d139062e41ca0c9c0190046064c0b6495d87520e8420d81e303ba0fec519895d14360dd418583fd14aa0ffc54786530c9a19143a8898492bb0e840ef81e303ba0de418591fd1c89207e0ef81dd220e5e0c89d441b939225741e9899500b6258c20d83a907fa26ec5298a1714b20b140f38349103e25ba4ddc99513ae084420d83a903be447c20c89bb2235275e4b189c29377258c0ef81dd104f1e74413499592c6106c1d483fb03be07745198a5f1436079c883910308321e7472249858e1625d4376958c92df175cb9f496392ba106c4e4805b0706280cb2285d70d5e1aec4f585130dae52fa4aec3a914120ff44e789c90836275c1fd89dd12ba270c011801913a605b44ab83fb13ba0d2c0ef838322265914835913706421e2c89c495d83be077410881e721d9106e20d8a0912c625743da83a907fa0fec1ff83ed1392275c50789dd139e180c16287030fc6252476f966a92c7106c1d483fd07fe194c326864525d61bb44e48a0f1b46273a4aec05b1405106e39a880311da0ea41d087d50bea59dc1fe83fb07fe0fb44e48a0f13ae1edc1e589f113ee27744e7898d28a60b1413695ae8753106c1d4842312ba0e0c20d87ab0eb6270a4aec41b075210723adc1df03ba3b2c741823b1d311bce4dc8a4b0daa28fa2e6c3790839106e0f081e308360f741df85bb14ba00a220dc75b0b9a0f5c1ed841b0de6077c0ee838300b625743d789631c3d1bce3ad85cd0836527a2e6c9c90eb6173437981e103c60efc1bc81a51cae06b44b7801900460db40b68bb91c1e05ec718496f8022008c0cf814a8eb71734379841d07820f5c1ed8985149628b44dd8425132a193432281df03c6077440387fd0f22291c527833b14660fdc50a875b12dd285630185e51b52252447d87e30e2e186a4ddc1df03ba2b624dcc6d70db22b524c2c6f30dae28224bac6d7151517362e68985084a0f6c1eb83831371257601180110296264c50c895d1452047c4ba9014937326eca4f81df03ba26e4ac8895c93770044011949f029640e24dcd0bb030e3f0a4c2c4230b9b1bcc0ef81e103c607744c283bf0b9a10741c189c2930b106c1eb81df03c607744c28e450f220cec4e486d703ba29f454581e7069243d24c2c41b224228ac36b8a1492eb264c0e7895c92c725d44b1899892eb25bc0118011029607744dc8a27039e26ec4c9496f948a2652379c02924420f5c1ed86f312de106c4ba89851446265402d949f148b291c0e7895e9487194c32286b30dda456a511c0110046077402d949f0296288c4dcca29130226e40f3811f2051288e51381cf1446264a513c95d1447079c4d0c1dd220d261620d83db07ae266402d949f12c729e40e7896292eb0e0c4b7c1df03ba4e1cb2288279c8a270a3adc0a11ba51bce32986450dda42ca34bc6530c8a1bb232bc1e103c60f64b879709077d18ee37483e72e1d16269d38a02818303044b1417382e6074c0e789a082e726e40e68aa0818304a44a9405b8b2e1324322865700b6162c3ad81730022008c0a888070182258c4bd858925e225722c4c9850e76077c0ee85890bd24e2c4a98f7b025240ac11c902e8b132614329864503be077437589750daa44a488682391fc905ce0088019289a164c05340c18022165c26488070032164c31d85970182162c008802302a215fc0b987af152e36e441a818308c706247b54173899205cc1c196f882e70064326859709920304322858b0022008c0a88593089215fc23181df03ba16240b985af138602047d1879b152a1a5c6d08a5f14fe3e2c53a4697950e2bb47c58adc8b13016c264858b0afe201c0ef81dd06da52247d183d91456288c50c8a272d5a2852060c4c90b2e004401180c10bda39849c540c18992164c40392f10b12165c02d86450cae07742c5875b0182258c4c2895f12f62a144ae40c1804600440a586450cae1d6c060896f0c8a004400c84670102029c2248aac8183191432b875b1456288c50c80c11591162626483d900b601f6329864503c20774b87807d05351326264859700b6194c32280110046195c0ee8a450d2e17b42c4858b0eb6054420b83e5111e1bcc4138a6b153a1b6c4af812314852a764ba8123158929ae84c82e921c5209e81090250e762cc436d8a428b131a5c52284c90b2e016ca64858b145a194c32280110046195c3ad815114e2223c535844b0de61b6c2c490208d2f2914264859700b6191400880230cae052c2c5875b0d2e2a744138a70953b2a7409189b1823e26c254ed0250e7627da54bc019004605ba522c4c9148a162c264805b104e2ba2522c5970022008c2c58151111e016c56a8a7d0b2e2614322801108962ba409190190b2610ec55d44c980b636dc6e08a97141217b400880230b2e162c0a8841707ca0f0449580b90b2615fc2648a2d14861da452244c9911e1b5c264835514ce372c7268ac494cf24fc4a1886b114a581c1cb840e899329c45338a6b0a1e10ec2644a979b8236dc02d8a631546532451b86d70b16) (q (ReplayFast.packedGroup 6 0x457a20cc1930832195a0cfc1930072077c0ee819f134116260c9803903be07742c489a18f5653422c4c19313421eac02d81dd0072077c70f84090b12028c5158d99148616ba4d0c19f2ac210240c989d70071207e01c81df03ba40a4816823b20651c9600881e10032007c3dd84050cb118c61418e1e832700e44d087af103d01f61fc91f4807301f451589c3032600e44f2428393762792123c515020d064e515819280fb270c03e8631217501f64e1807d0e4a064c141407d938601f469880c080fb01f40c9423983be07747d58247224e08e47ef4247848e08ec7da4a8f87c21202545c6d7150d2a261f489a489c313840314a878a16175c8f54a85817e4b1c6e84a7f87a6547c36d948a94fb1b5c8f54a798bae526c6e54967880a259a53ac601254d29c61ca840e94d7175c5534a5f8bea1f620fec801274504260fe868880bf042402f800894b7177c094853883230d440c84a59801649c252bc0b109a64a6a52ac3e92e35294e02193de949f0f4cb7087c894972e9c6e58ba0948f06bc12c974e948b20549298a28947f305c6078a3b8bc21b5465587c89473100413982b7044a1ee41f38a3904b206bcb134a3987ce1ee420082732e9e4a2c54f4a378c1a1dd43fa84050fdd28ce94f95da89f70fe427d455186ce1542516c7df298d28ae3928da68e63000c3984a29839e1ca2513c3fd155106e62ef81b8897b11d425e4a238696590234dc0031bc1078e0f1869a943b0dcc690497d839a56ca3f0c3fb12f91cf61b3873c80f70f8c03d43b1875a0ec23a5c7fb0fc1135626a874a806b19dc01a4a1b8dc23a92245c48b26e528660018e8285bf0f2c16f47c5850a1f1218fc7b7063d20863048820942f0f2ca304a1587ca501a2a8c4010aa1283e1f893c094130fd4b614a03871a58aa4f8c3d326250d7e1b3835e93bb363cb7e49cf8ce251da17ac00305e927261bf912287770db48f043b187760ec24dfc5070c390e2e30683dd07fe0e2a4dcc2d10e650e2e3fc8ab1071526963fa946293330ffc3fe82be9327346c30c498d8fee295a4a9c3e70dd25262392c3e70e4a07840f1802310c31ee4b0e407d87b201f232ad2e9113d18ee20283be88370f9432a40f78c065e62011c9a5137203dc31d8a1d00460a0e4a9841a804726944dc863b143a008c1d086530c8a17e4a5684810dde0a0c3ec463b81ee26e44d28a03295a272220dcd3127e503de1d086530c9a19140ef89930e1226fc15d90b50836263492094ad090203dc37790af0e2e42ca20dc999134a0e844dc8023132626fc200841b10c227c431d89c98072270a430c3ed074207840ee884b10c202e414d89c88837106c4e787512f09273e0f181dd068a106c1859784937f194c326870903be006400f80f3296a273a4c9c02303be006400f84050fd203cc7fc89bf132526664d289e488370d140f081e300722b2ca59841a932710144e7484b8bc65cba060c84b13c9008e1d08999137226944a980231a6228744c98a2903a242ea011d46312a626644d280110046078c0ee93f3029a409c78780c093730e844d289b91332254c4ee93f32175277632682350c8a268435e81df03ba028cac849a183be268488f823b22c126e61d086530c8a26e44ee85f9295a120437787a10fb1280e4a9858893d74fcc70f49dd937226944ebc1df03ba254c3d585891c3d26e64d281df03ba39143ce89531372162457f49b98bf252b44eb49a59006269232bc657032526961ee8423134a5204329864d07fe1c2c1fd81df1372296c54782110dfe44aa4dcc6530c9a0ffc38589cf0dfa45b24d2d2f113852666329864515e526561a382c52ce926063a8921c928b29744a2497b908a25d647d88ae92cf182c3f84953aa36016a491c3d503a221561a68410909737f44c64827adc2229a198c26d0dfe0cc445347278dfe430a188c3110f4e0c22392d7092e1d0abe37f82ae857b0d8c15e469786160c1c184466d916a1052264c5d7239905ce88f96a1227500e669887250326209c26481732176209c14180388c631eb44d2403983261c942648173007242da141c79d0f42591201cc725032613240b980230022052c80a80c10a5632a472b81dd2126396472a8e5b12ce08d433682e90072266442a89230c621d043e086970e4e0fac8598bab24420a0c27583ed109505ce0b9895303a226024abc8451029209e392837d2c8a1ea432986451a120f8c37683a10326077c00c8023227645a441394fb2cfa4a22413c82712ea0d3c5dc47258022006400f895706fa59143d1872492af255c0c984c91405255e4bd89950be6275c4ee896713d626e44ab49f796b63fb24dcc3550ca619140ef81dd0dda27dcb22826306e202945048bab216626e406d8fec941328cc51d96190a265d724fbc7af0f5243124f5c97b132a17cc4eb89dd145a1a5c65790b293bb064c26489ba93af194c32283e90fb2120437749bb92ae074c5014995832613244ca834506e21eb44dd49a7934e0e54a3a49bba176008cb318dbd03a629e457d8ae3151226c61629474932b008cb31801102a2064c26486450032007cb2286bb111e11244ca89a51b7a074c53c8ab9159e2b8c1aa843b22f126963d49644932b59144c2c7a9217525ee3d387a32c8925be2eb941892d70f1c9b395b292cf0f0c1e28a2c92c7180c3f1495f8f6e09b437e831e92bb) (ReplayFast.packedGroup 6 0x277a2aec4830b3514ee214842f0bf20fa420b85ff0ba61d7c5214417940a07264c484170bfa072450884cf13d62a5220bc1c912e210a421787b71312181c29d81ab0bbe27b446a84170a6e14d43b0811902521cd44ef883113b114ee4c7853b0fae072229dc53b0aba282c4f9853b039225c4214842f1036230446c898f0bda54849c5481b8bfa10a421694d88abb17f40e4802b0e6a24ec3678971085210bc216853511b6230c26289f28a77262430385fd085610b429d88d524ba26b229dc9890c0e17f4215842d0a76239c40d89ac8a7725c42ee85d11312181c4b481c9085210bc215855d0ec223441ee802b0e6a14ec08c938b29122672468c9bd11a22a324b4c807039117f64b885fd0bba177c2ed81c912d226f456b80db286125a62fe89710bbe164c4b48509135125a62fe89710bb623beab289f28bfb072440384ff0afe164c2848ab512d22b042fe857f0b262ad430385ed1352165c47749698afe164c2848ab509fe0724a608a9511722af43ae85ed0f6a26a40d58605082d17f631785fd039225c4214842f0856165c477898f27160f6c08c94890a6e2354470855d0ec2277a477c7b7039225c40d588ef082e233c1fd836d29121d740ab963491df1edc214842f085a06ac477841711b21d8429b812112d128e64d08aa493d71bdc3ae89ea93db10bc21687b70c0e23aa4f5c42f085610b430284f92b3e157220bc42f0856105a2a2c6210bda4e2ca1881ad0f76133c52b8544935b1bec27c49898afe27f24b8c58b13f1257640284588ae3131c2b88536839307244f348cf885e10ac4f5445baac61fdcaaf41c98b2e233c4b8895d039217a428b8ab7142107260e489ad0b16116c563495d8b2625744f64971839225dc28b85e90b2625c455b898892bb14244ae49898a1225744c448cf8b1628e42bf859315022abc56f8aef0c0e14244674a81839227ccab2848114160f8452cc5dd0fd2276251cc1c90c161fec4c889f2946b177455349a3900211624aec609119f10ac21688ce8043229401047e9885210bc6e5873b2591105e3f4940484af10a42168a3884270c7c43241c98b2610a421689ed0a1e072451c8a0a8393084c4c781c92b2627e20e4c213131e0fa42f684170232072405c859313da143c214842f085a176c26388bd1182479446c960b0a7a284439a895c8427084c0e682568427084c2f181ab14220fcc3db842f085a18244d14a2f87e634524e7ca590889084e282821284af165c4ac4213878e178c214842d0426095c1d083ed141617ac3fb925b139e104a12bc2130bc610a42168a0b04ae1d2c1f383e3145e231c26380bf139528be1e388a5109a374451a89e9145d084e214842d0425273e44f86cf139d298e202825694c33934b38893694970f242828a4a94a71bec0954a4b8dfe24c2523c1cd12d5290ea90841694730f242f08a3888b710a421785df0242116c4be4a398daa5382515c50528e527ae3f488e30abd2796a8f86db127e230c26649db91c6235c29b49d78d9e29524dacacd2aca26d24e7c8bf0989233eb0586fb119d270e2f086d5154d26ee05180fe93671b549fa42138daa084a4d1c8951a3d2686549956513452636a3288ee8a7f0f5c96f453b8a76167c29f497987c61d440ba495580724f924a3d5fd0eb23aaa484c909234211b48d7490988f211cc8c9485f94962e5a40fc2c910bd1fa6216842f11251f661ea87988f43372c50989410b4e23744d7475ba17a430423590be8e4b0f2474f94188de701d44a3468f8bd61f6232cd72329f5195e09780d289eb1adc0f891d7139e13d413b8749003d194e26c8fa88c9b0f14207464588020da4abb46258c4a20b2318c3c52e4108f67e1823d223d188e13c80b6819b00640a58151019a5a9a2c4c40524751546a569565022e54a2249c7fd1479109e3fd824a8833245c48c91e523ce56f2203c76114a10e2e37d91c086bf0d7c1c58b0b02522df21c5c11f02462fa21afcbc316be0484696400188f60002126c24d14a50d6e33c86c3003d00460088a3886730044523432180220e2a009c01100250bfe0088af085d300444844283802226ca054c011015109be00889da84b3004453042578022263211dc01105fd08e6008897881a7004406941e1802225520efc0110d1d07760088622833f00442134199802215420c9c01109250306008835e811b00441ad405b80220ce201cc01104dd009e00882588047004412b401f8022023200cc027002308ec00c801105d20d9c02d4019807207740ef82e9033e0664318401183260ba401c8199033e077400887ab0642008c0ef84070ff618c2008c03903260ba411a8199033e1eac3ad838903be00440f0801903ba007c32c84188047077c15d95ed07420ba40cf81990072077c0ee8e1f00460a0c06080390ca619140f081dd0836120437586f3285e03d411c4321864259540c982e9007208d40cc819f0f560e240ef81dd0e4a10660608e1e864300640cc8039046a00440c982e9033e1eac3ad83890ca619340ef81e103ba007c38587fb0fd219644f542e983be00e40ee82e8833300e40ee81df03320ba6722823b8f52064a0ccc37f0332067e0c9803908321eac3ad419983261eac2c48a6303261e840cf803903be0774a68881f033208ec174879506e643b4833910506422a0211dc03903be0774881911b0476))) (q (ReplayFast.packedGroup 6 0x18e4003842f0c6e10ac2ff8729073623e447d88e1108a157cb6b91c906361d940ae44298af217ec50887f50851131e295801e885317c44fc84c713b20f8c20b84290a6b18044d7442983da279c2fd8a11255a277c1f785f1098e276409e83c7082e1764214842f11f6241442288d7114a472429a841102321cd41a2830d07560afa0f6c655081217c44cc81ed13f919562fd8a108c671804bcc461787ce11642218fa90cfe1f4a2fdc417027a17642f8842f085a56a4bbe45f18be204f420b81cf03a217640d5842f085a279c5088959070a1edc30195a9112a25244a08ddf13a20ff49bc8ddd1396229c50545f1827a105c0e781d113ce2b844ac42578eaa20c20f6c4170a16279c2f8813d082e17640f686170eba23e4249925d04ad07b609e84170bb210bc21581ed2dad17c630084168aa70b4451044c7882e04f4b0d8129108e236426342ff8be21f543e883a30dc61b7404682ff0a46064a29dc3dd0ff21f52295c5251e9113161f280d90395120e32a8036889759cc326431981a64902141c6d7149d03de1e780f683930d1c392413d8896263c0e48417027a27f4141858712b10a0e14187d70bae10a421683190172036446843198fae27cc92685f30c0627e4281875e85070c6414187e90a561edc2eb8603085e10b49d885fb023212fc53283e1085210ac2408e5f1cca070c241940285070a0c18cc1d313cd0a0e4f385d7085e10b43db860327620e4430c88fb23ce1f1c48288a507321a4431c86370c66206c41192e50e8104f6225898f0392105c09e8af5136a0fa43018429085a175428883190c2a131456f413d8392105c4c7813d1416490405c8603085210b43eb89f30baa14ea09eca0b027a072420b898f0aa620e4ab28282898f10a421785d30a6d0a0e1f981190c0610a421688630506175430a88fb117e131a141c97703a617ec30e8ac7120a0a0c452803714d9218e28189f29073072420b898f10722a4c2ea83e90c0610a421685110632185454c84c591f622fc54184c4907312d451c4553aac2263a09ec1c9082e263c2a9813d2ac2282a09ec603023204f44fc85fb885210bc2e985fb135d154e20b898f0896154c57a951d136a2b7c28183188aa7282ca8e956513f227cc18c850d0b0a16ba290c3c314a50a0e29085f30aee1d64afe81491d8248242a942578dee20e20e4c98f08960a0c50881c913fa26644f341c99416072450288630a22095a431c5d713fa27cc43183a10901218e30087750c1a1fcc37b850b1aa220e242ec60127611d8eb46951e85070a0c3fa8a108b0304649dc4283942227f4476952907d2518c2fc828309be490218cc5d5085210b418c84c7acfe131a18cc429085e230446c858085071d1433c86390852001c31b842b0eea0afc0368405050608549d49191224a46343b1857d125e45c44318319047e4d8241cc42b085a142c27c444b8896263a3b2c839125a1d922aec8bf26b5112e42e844b03921574a8e9333119e235456b85d515f923560e485d70bc22b420b2c16102ca034a467c8d514151576225885d0aba233c20b89f92ac2490408c80b9085210bc29b88db118623dc4f948cf8392233c57285db15a115760e488e30ba216742d28d7523fe157457e48e393f2282c46a942b14b1235605c80d9085210b4468c9cb13ca27ca467c5d30baa2b1a2aec1c915ca157453d485d889617dc3d280db23fe49044478119141610bc4fc8a1313b11fa62ee87e88abb1ed4214842f085a177439d898c8897112c4ac44cd87b6596a225c44b131d0e6e217842d0c320e6c47c8393072223aa225c555082e17fc266844b0aba279c42e89f9119e074c2ff881b0baa23bc50548cf9b1e276242ec1d3085210bc21687b50bae0f249d8839b11a2397c0bf854d1c09206e1e18355073710bc216899307320e6c9d8455d8bfe10a421687d713f227cc2f985d5249a02e429dc81b0c2a364426344cd8896105c4c7842b085e17fc2af88e3117e10a4216853b03a6157492080b9099a26842ea8511098d13363eb89f3248202e42fc842b085e17fc2af88e3117e10a421685d514ba13322aec429085a27e450589e70be6175c3eb96d5249a27cc4e580b90db6133229dc4170bfe10ac217855f103223f424bc50b0c39112e0e48497140907561f485f910ba245402781d5089619ec52a44978a7614ac2aa81c9085210ac46784971e02166c246855d1b55125e29585550392125c2cd455d91aa234224bc53b119e15742e98483092d23562e98429085e10ac0c0818713b6267a24bc42b11aa0e6424b8f270e323cdc7de87ad031a3ba246ac483093236c2467c5d30c0e1edc214842f085a27b446788d50a6e05ec9d845fd80de455c961455d8ba614ec30387b7085210bc473855d13da233c46a85fc8abb14ac2aa81c9085210ac2ae8f091e02121c2cd455d8a5615540e4842b12d215747904969892214ac2aa81c90b35239e29d85d30c0e14ac2aa861711f223444f6481f86ce207a468c1c9085210ac732855d1cbd1d7e2e98429085e5e4c08c935c8a770724214842d0a7628144c785ff03a6174c4f387d713e61d7c40d84c7098a02e492086d51415206e0e4850314091d7e214842f085622f446088e111b2157c2fec17b0a6d14ee4c7853b141628442ee81c9085e10ac50285ff0fd22aac4ec88f911c2157c0ab81590e7a) (q (ReplayFast.packedGroup 6 0xd2c28d91848d6b18042ea861b11f22c7c62b86ff07ea23fc48d88fb108a21c45cd8dd7188e1c7c36795fd18d61ad4aad80b9071e0ca41558211181536ee16580d5029936de2ea85d3170136c630083c90a5536ae1e294349b531b6c5354da787be26226d1c3f12bb5368659e8dd1160936661e39618958f1bfc36c871e94f729ec95249fd958e074c0298b23163227f45788b2a93fb074c59189fd248252b459680b9162e3646096826d1292494436c96069aa30f1495f476387921d8a698c3d3126134b601392149a435b546354ac7958e014c6388c69186a357c36a86ff1a3e31acb6a88d11841347e300861511f622fca6e843b0b0616ba563c9fd00a65664a568c3518d231cc32e8c2093fb1ee43fa860d00da014c2fc92412ac256ac9fe8ac713f933e636a8cf89a371dbc3a9801e9a1f469c8da846b233134263d687a904c132a6106804d009224525adc2fb16b64c42585c60d276e1e146544989a3ce262211ec23d22752626a5c89888e1b175458542178dfa085a072ccaf0e19031678a80e5018933fe0af829a8e171b0434c870a995f09dc9224cab8702099a071c27301c609cc91c821b03260b4c556469398fe1a4ca3d4ca9856a0cfa62cc2f505352fb6338962097d316cc995477fa5061dfa560c60d276d1dfe560870c8a4b14943bf49b985422e34375469d8d3a099a3bfc77f137108fe8518be9047e52325f4d097046e42925f2c1851ed92f8e13983d9298a49225eec5b30b7e13a25e1c63d271121660d78858977350fc14f4bab83e23d4c90a46298bae17545c242d587fa0f64979862905aa48dc91a876b02a90b561fe82732bc24bcc00b82d4818b0a6c0628b8d854219f414d4b7d844a05ac9a34b5f8c02218a07bcc43188230c407b8c3896b70f3c1e68be28d4f17643534b31858a047cb344acd959a437a585c5110c952bfe4d7925310592bf61ea863282cf0b243bd840106ce059c9f2830d2c024ac257dc50b2db12bd698d92b095e70f24bcc4af18dfe04f2577c41315db0fcc1f78c6495d317d40ef4ae5979e54c45f24ae3885a2ea256fc60d0fea239256ec00910552b666358c4715af586c5cd4ad58bae17645f14ad18bb2174c5ee4acf8bb2174c5d04acd88d64352565cd671a56586c5f24ac98c064452428cac9159611ac4284acba1a611e47cc4ac9a18e432c2398f96958f06bcaee4ac58d5a1b9a559c3471565216e42d80450eb52ab655680d100312b0613b82a08c771eec139863a957b1b54b374abb8c022b6a132d3a904c91b1e36380b309652ae61e186fb06aa04aa55ac8a311ba22ba558c3c915470fbc551434385920d0a373c6e70dc2007a556caad00312abe1f9803692130e4455f47958f3e1eb418647898f121e5418642f780060bda25ecfd7097a36ec8c547a182461e82343c9090d0d2ab60af937e82cf059c120409586f607c404a958493d30f0c4f44aa9859e2182552c34716d92a8e3008aa1869e264a54fc5d30baa320254ec73b19010c8e1088322953352bc3d69378952f0a6c14f867128792a4e1e78a8dad7625924d8c34b13612a2ea8489648abb15743ab4a838c062594289929525492a060f89215053e1f347a94a7ba52a2592536c01700160542532cdf5192d0cd6ac3833514a9297637d8b8c94b31beca394a5384320dbcb2c4a4f8dba00e2521c3e728c528e6b16805a9437286c00f4a2180b65d62509c3c5254d28465fd961b1b01282e16780188ee71fd4b16826f166e064c3b9975892ef017c4bb8c28940b2a0c38f476d8eda064a4fec3e92bbe26940a849f98246063a4f9c6ff260527be1b393d693db17642ea8bec93d71fd485d49e78baa10b24f2c6e50dbe007a4efc3710ea238f24edc6ff15b5276648283c313dd2746200953a85ab48dc16a402191f62414b0f802093970f340de49bd8c824d0a4dac6fd04da0c7c49b453d8e6a14f24d6c6fb11a1239e1f988e681bf0f9406f49a9989e1cec64549a1870a4de24cec8a7121b4c1c48648f1a452372a409c81311e1263e2eb861b131b23a4a8f4989908a478a4c3c6d50dae338a4bbd5db113a47944b449718f7a4a2a4b4d60b192d017e1f98c96800f001c02f4009800e0022478c00711e12036003880c9027001c409480f800e203a4acc3f1187924be08f81211a6524b6a018811254123de2f28dd68b4b479c3da966f257a169416f48ef879218ca473c3f11a1d238e47d89052c3e5a7a46dc6010a55235616294a891a30f4c54548cfa3ce52e244ac3751c59218e1e7979890bb17645fc483987de317a418c7fd295d206e1ed94968e630ffc3fe92ec8d7f0b2441742d1a43e0a6c35f82d10e611516a2d94310bda06b43dd860b099e2a5445c8a570a8a54f42e747e1930e5c9c3f047e988321c723ccc8a7240619323b2c0bf21e51d7e1f9844a8e830f6ca4a45c187fe1702392c73b18b11c0ea2487568d2f0de46df436987f60da46df465582e2416231cd6d10db202fc6e883972572581a31bc3df03e20b2434b45fb87e6474c6ef45f184e6595c33386f701d22b6a295c3f1255110be3819716885b142c37d971688571b5c1e9850b0f3110a640294ae882f0794b04439b99fe22ba0f6c3792e2905764039488827b0f244984007827a17c420b85d9035610bc216800713fa10a450587b510b9001e09e81ed13ce17ec2f884170bb2) (ReplayFast.packedGroup 6 0x9cc4ab8053080238641f3801101d203c40c883390dee21844b8923b059e089c1004e19920a229447d91e70c2220246f78e191cfa194470d8b969c3b23ec42288f923ca03dc4ab80530baa31cc70b8dbd0f72386ca988c569c370d9c11c4e19908a17544be8dd72e2202e4ba780c10af2313270bc84518e22e6c9ab8dbc9c2b0f145c94e0598e2240c610495781ee0ff44ab89290f5a36fa604d5311811334e1398e049717036450949759bae37446694957933225d407b83fd12ae32745d488030a220ccc5c5495787fa255c4c58ba692af180c1fe81cf12ae200cb3c8333115e073c2ea88f911f647944228dd72a6231124abc1cf115e07b447d895718a5384e0748aba9c1b1bdc55d4e099bae374460e4975933203dc3088975039e2ea430185110daa382448186629c1300a44cc8ba907b207b49bc94931bc60e0c5cc82d510430fdc074882092eb26644ba8ba90c065e640f68de292eb26643e0831d12ea30bc30185111bb21f624bac9990f8207b44ba86031be227d462a497587b248c44ba416b839e2ea207bc16b133203da468c6ff11a129a659181cf173d0abe288860109520aba4a2c5111a6221b4a48486987ea552a07bc869128a03dc61c494590d2322207bc0f710d22c8a07bc16b10d203dc0e78b9f0c0625944a788dd14d2142c37e83f90bf2180c4a24a69add6548a434c869188621a458c80f710d205ac0e78b9507b6144430185d5292630cc1fb861511f247943f1cce70fc521a67098e0f1c1a05ac53494ad10062ebc4344d318baa237444d93a094d3144464e8683185e1bfc698468387b60364b6a979329263194704837914d2486c6df932f0d060eb43239215045a528c60c4e0d81ee3834709cb2d1c1f14444b285d51c1d38360e785d5175214447064e0f8c061aaa706c603004929fe0f38a7e8e07547c36d80bf0e05382e5808b2b163654ac5924e09993a324462a89b118c921a61ee952925e25224ab0924118aa319461786cf1832046405c88689c0b0f6c06c841b2d8a5e4a6fbcdf717e137fe929865a9bfb0f64a4940f79bfa03dc0b58999191137f607b8c3902d6085c54f96772dd537deb3b970081ef140c07b497b993a547c61740f78b0603da490c60112f5064647c925d157503de0b589211bee266430e8c430c0623f441f88fb23ce310458c8c3701ee263c4d986d506f2306c5ca92bb01b2476c39a9793175630cc08c8191180937de0b589990c22146c38786ff21b537d64178ba89b87370c5964df1993a593462a4de387aa378a6f7cba9136632726f6c07702d91b2e36584b29bd71a9495a4de7982e26cc5c84de3879e2e5a681cb2b18a6340c5d34de18daa1b645a64dd98daa1b646164dd3ae1a306a6e2c3ab2ba12486281816b1006160c30889208403009c4f282a1053e09dc0af8201003d370e5d48b8b9a0631525bfcb7f08762e2a6d8cc2f1ba22ea26d4c3f916311b2e36583be96b31bec37f8b589b3318044574ce78df6310a657c7f92c7931661e283c919cd2cc62898c7495ff073c57f4ac78a0a2b1a062c3e5018918960e78624928f0f8c4a344f586fa13d24d3c355134d0cd61e68b3085ef0c0c17b404980920cd251cc7f51471294e2008a52977b0f7ca7f4aaf8c0210aa29fc3fb0a7d19460e98aae8bfb0dfc3284485890a17f22a9c7710aa51cc61eb873094cf09cc33342bd88020af211dc4010475284e9bc827307fa5d3c1ec8c5893f71fd44fd47c58f6a1f124fec3c514cd248e1f78922811305e4044435d848a0d7211cc3df0471275e2e98a1292d70fc41f98c42915b175c1e489928b3b0d3c6cc442f8a2231a20b5c50b02d50d0e2ec85d5177905ae217834302d627f461c89e7188510be61a834382d60d0c21796eb115a17542ec859d153e2e7c3a7969b14a922b62ea8c88885f0d0c4fe842f115a0d0c0b589fd07e232745358c88915b0d0c0b589fd085e322430088ad0dfe14ac47f83c3078e246c62a8ba90e3e1d444eb43438686175463448ef81b23b021a1c9fd02d6566430d88f923ca04b4639416b82d627f41a18c3911de5bac6d88c8691df2c8c56f8c5b2eba47121a1c16b13fa0d0c4b588ef188125ae58c8adf0fea30cc15f83ef069e0e844d28c3b12d618745ca89052bbe22944f48c30868705ac4fe8343195d357e1f88da8995f357c65783f10baa29ac8e68c2d120a22946d14caf87e217543068a6b239a24144528e43006e471420a8413182e314c631834507820b2438081f11baa4edc1108caf1a35357e1f88b2b14d71b54535434382d627f41a18adf0baa357c30088ad120a22946d191c5183d357e3008d5e868705ac4fe8adf0c02175430d8d5f0fea0d0c15f86f707e2241445280371c8623fc48d91c50e3e302462286cf03e21cb26e0c27504ee12ca6afc61b120a229447f891b163a27a437f852b16361c7c1e386cf160217e48aa416b82d627f435acd5f0c0231a4638852d8f6a12a430d88fb23ce22fc36a8e4d1366218c3ab94dd25760e445cd8c470172224c760852d18d505ae0b58c3486871fd4036416b93fa05ac63486010baa186c47f891b158e30820b5cadf0d6905160d684030f0a18349db87bb05923e9c0a281352f16057c352816b068536f65cd8dd7188d03961b181f12512088407246b598d227f458f8c570c221ad42fc87f5175a23b462385830f4e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4419143938a6e0e4c25c45618ec21582341c07702dd0e662ea819082d703dc0b583990d0656846b585d50a22185447d88bf0952218467086d912061d5cb3f8d7090c3479ca5696d51ae2359c726851f12111a0e2ea80f72e56144430a88fb23ce1a0c1fe8861131625ea341d72b0baa144430a88fb23ce4944621868312f630bc92086d904da02e414683cb175e3152341d4ad0d052086a5b88f88733208407b86030baa14441cc8c6c904305ac53a86030baa1444410861511f247944b287e718660ff44308c1f1206262c631482181ee0f6c7078c3d07fa4b8c4308a2713160de4614899718261bc44108c4e94eb1f740b548619716289c66947dd87b6524a2abc35120d514b628581908733185447c88fb23ca49740c8c7b709521bec3ee947b09f2155c1cc889282d703dc0c88c9702d631ccb9585d50c3223ec8f3852d02e237bc632815910064192296c51123b6370a0c8c0f72e5617540c880531736142c30d88f911f6479492e88451ba231b43f38c2118ae259429686fb186a31c44308ada83231edc07b972b0baa29d4281861511f2479492e87dd28f61bec25481909aeb378c7264a7581ee32c4b9585d514ea186447c91e52a62317a658c1cf174531665578c2894eb175407b972b0c3223ec42291db146f2e8c6eb8c4e93df288c5cc48eb988e120eb368c6a832b369419f419189f20e642ab88ea81ef064407b8b22818303041de8e1a81ef38fc0e98e41032203dc0ca8483146e31644f78e510af235d453a49ef946e074c1018579190e32044d38c4a8907064464481911c7e06540e9928118490be61aa8e3a85ef0fcc64442038ef610040d683e106ce08ec164876f13de2df43b5801f02d20664aea820300320c2c13c82f6832b03dc7208195146e3cb438286ea832b03dc7208e3f1bee0644a56827301b20f9415086cf0c2220240ca8e510906321a0cac27301b20f9415086eb0d82191c4c78003035a10043bd88972cae0efc91d8e1705f206543d8858326f5120e0e985d71bd2120c1ac834f1a2e48546584e5187de316a724d77f1029390671f80f7032237dc7208b9f0c22190c2ec8c89146e321c7248ab118b539263088643191228dc6438e49155e3092724c5d90c22190c64487bb1c365dfc7184e4183222e7c71f8611032237dc32184369c7f37dc0c88c689c7b0fbc5234e3b869e345a71bd1e700c537de6fb83db01ee0ff40c88dbf144e262c1bc8c0f190e334c62596b3184a1bc471ac1e70dae43fa6fbcdf7032229a26fbc1911bee2c8a719c80328cd37de0c88999191203dc1fe81911bee24a46df8803144e0de466986f1190e3b146124df79bee064428591cd0df623ec446884518b6476c71848e991d2018a718cb9f1bae312a4fcc34b13f138be1f789c299b3336430097969c5317540e9842c99ab54c466a49e78696063a16ac1f704d106460c882d5163e03dc4f3850b1e5a28dc37b813d1655276630089d9115d279e0c882d5163e2cb4714851113ce014ca569571162d279e0c882d5163e279c5964e29965a2cac58f86031c3f1754381c51129362af216ac99901ee0ff44c581910a2203dc1fe8b2b0daa0b5458b86f10e062c041ed8dbf06f20e0c58d8b1510435acc70f47038e062caa16ac0f700522cac59683d926f207b4a49838316362c7416a83cf1041387e0f390fe932f1b3c4cb8dd89c1b0fccaed4ad38df6384a35ac40125bd064635a8e1f0d6a2b4c0c880f7120a22947068f2d146e140c38286eb0c02208a375c3e501b2487c69086ea9c1b241445288f923ca3832710d5db183938360e985d51c1a0d3cb0c8e21078a582c6174e2183a62bb401b8e210baa263c0f88e43085a3062710d60b18a938362168c649a430f9413980d91719263e139841a9047074c4c7834f10465c0cb0c498f983e263c63146b58baa1ad468fc51112af180430a46b595a6255c62b81910baa03dc47c88fb23ca479c2888e0d146e31c435a86d500c6347c6908c209c1b54c46394ad395a6383470fc1d31b31383656989570baa14447068adf2b321852706c95701ee064406685110c023812066c401035a0f9413980d90182106c16881c300060134078885901992b4e0c885d501ee23e447d88ff120a49748f3891b114a387c0e98511157a390c3bd8ad3295a2b7c70695db0db20fcc38f841518321bdc1a295789c1b300c61782bd1c412b4e3bd8c1706e22b4cabc80e91c19388e15e96029c43194460e4e1f91f6479c45f8191035a255c07b8e1f18e252b49208c21017254b270fd51f1c9a30841e780c1188d051e0a381371c3b03bc078801885a310040d683e504e6036416892669c330dc410c80a52c61282e07780f11415385e1f2827301b2215c20d921f171a530c37586c12cad379e21d94dc90c303a4008419192ae014c0c888611b32175447d8905108a479c4528511157a379c5c98ba7078a4714b908b9915be2ea26f3c97d1ba22aee2bc8c2690c32484b7a419192ae06440298d98832303dc139861112ae014c2ea88f911f6241492e8845117e479c45281912b02101479687f50dee1c1c70b8abb01d20adc4308de701725c443ab86d5174d379e08180fd0a360294a2c486181d22b4c7218de683232414452895700a638740c88aed10c247145cc4861920a229447d8845078e25f4208834f0af231720c8ce1d01ee) (ReplayFast.packedGroup 6 0x2340e985d501ee0bec18485ff0c3223ec8f383908613074c5db839317f10bee0dc808d00be03dc18481d30baa28a447d884505f6241445294351ba2479c28185f112ea33644cb87010432207c7218ca48be3074c2ff85d50a550c260e985d51b3223ec42291e71ba22af467841b981ee017c04681d30372175430883090bfe186448288a50fea120e2888e4321ba146c24f8491093a121c2338fa1219e437c86a80312b6d0c26184850303a6175430088af0a56241447383c7114a25e48e28bd28613074c3008c3d115e23e4482925d114a2e8c0e98e430c020f1ca1a8c130be2317a0dcc08d01ee0c240dc85ff121106e62ea85ff03a6186447c8905114a23ec46b8845174e390c0dc91c91bae305c647811918a61d54335438d87e229aa195c5d515790c260e9860115e63252114c1f10592334c1848149191d0236195808d0452014c1c69241017203dc63685ff184210be2ea850b0db215721c6c0f7065602341148c6d0bfe10bc702422980be1cc407b805f045202bc07b805f090617fc11486f1071a140c1ed85ff12061b643fe948902e2318c0ac908c871b1754616838d183920fe288949a8453170411444838e6230a465886d90a2202bc64a951f127a250446c88dd0baa185469885a701725e4cbbc8119191626a429c432b80be20fc19595df09051f0e16481491d8249d41b189468907120c04685d501ee1f0c636483f890602342ea80f718da17fc30c88fb23ce20fa3e1c5ff0c3223ec42296f48907120c19547419746374461443938c020ea2195c5d500be0e4c19587410bfe186447d88d70f860fa43fa946311da1cd447547c38e8202341c9832b0f8520fe638951f18411f0e2ff850b1c091d061c9832b01ee31b2195c81b00bd02be1ed83ff035a1eec3fc95292ac24904a408dc90aa24a0c0578a3d077e0caca9741fb83f6064a1c9c5d501ee0e4c5c58c6c8727023402f80f707261f0c4e085d50bfe186447e883f11f62114b3b89e70e822e5c5d0815913f1279e1ee965a938317542ff861911f6235c42288f91ba206e46eb967719990e4e07b83930f8525d64ba8dd713824fd2497c92f178e048c5f947c38c0227d21c8cb932a3e2e9a046c08d0f86279c07b80531b1e1754a568c6d18d631c42ff851f0a22185447d91e71c9a0e4455a49e7811a1f0c02980f72daa52b46238c6d18d61da463847c3aa16017a1c6c51129365932114c1cf0baa32c45d385ff0a22526c6ba408d811a08a424189e701ee03640d6805f0baa31b42ff861911f223ec44391e72bbe31c41c68273080a34843759215087a191c785438d8baa315c0ac8c350daa39343e1838d0e6a0c8c605837d17550c8e1fa832293cf0234114848313cd27ee1ef87bb0fea1d442ac962d0dbe27ea4f3c05f01ee05c42ea8c6d0bfe315c30c815911f641948f387f517bd120e398805e8453023407b8229090631b406c85d50bfe186447e883f188e2fec48a811918ae05644f349f58baa22bc473c8fb108a28da114c05f1036017c2e082288e832e646eb8c44845303dc02f8229072717542ff861911f6479c2888d751a0508a61ff8741195e2e8c62789f51aea3252046c05f072602343dd8e1a811b0e4c4738adb00be100c3dd83df059206b41df8275011a0d9c39e870106124ad411481dc811b2b6c06c84030f760f7c16481ad077e09d499b81ff011a0d9c9f29289256a08a435281dd24fe1fca55ac4a9157d239e473839300be03dc55a805f12f217542ff861911f6479c5efcc7113662e6a55acbdf15fa25e46b448e7a3b60e4a241c4830baa2e2a241c5d51242239a1c9c05f01ee0e4c55a8c6d07ca17542ff861911f6235c6238bfb134a05d439a848297f717542ff861911f6479cb268c70956b262c02f439380be03dc55a41b98356147caad81b902420e4a55ac5d5156a262c5c5c5ff0c3223ec4228dbc956b36642ea88fb108a239c4c5c3d92cb5239e5ef8dd71a49218613c86b482d725ac01b405f90c205ac07b805f11cd25ee6178dab18c9239e2ea81d3192e17fc30c8905114a074c8e28c6480bf262c430816b03a6175407b8bfb00be239c64b85ff0c3223ec8f382c9035a10041f0876b12f617e41b3819922aa57fcb0148e797f6074c2ea88e70bfe186448288a51569239e0e985d519e6239c30083c5197d017e07b816b10c2074c2ea805f0bfe186448288a503a62e2c62a4ab5985e368c621405f9a76017c3008ab4997f14449544bfb83a617545fd85ff0c3224144528cc7197d334e164836303e20c24aeb8dd4998f074c56d8e43183132fe5fd85d50bfe074c30c88fb23ce52b46f84bfb83a60364300805f156a34ec7608d81135e24144528adb1c8632fa56dc0d906c607c490a896d04ea0774048821f29e12ad60e98ab5006d262e07b816b10c2262c0e985d515b617fc30c88fb108a36c25c5c35508292b6e0e98bfb1b9a33ca4c5c5d513162b6c2ff8ba915da0f1c0e992a695b7074c5fd8d53078e0d3cb0c8a75914623746cc498b83a6175453a8c970bfe186447d884515b6262c5d44adb8baa17fc0e9861911f60f7c56d81d30baa17fc30c8905114a390a56dc2c91752327460c8363105d29d62818dc2932f2af4663498ba39204641a8490983a62bca430ce2902d5207e8f38abc873b0f0c0f39609073a0baa25cc85902a10d463a8881e8647)) (q (ReplayFast.packedGroup 6 0x1196a8d9677029e20141ee92f1290e08b43e18b3d16062cfc5a388230252404a0eac7872cee546c49d802b0cf2045c40283dd2862516c65481d5008e29b4a43857f24d611949788593014e4dec6d688208f0f2014a4046a98e821aa45918b170f0e23f43e1c7c311522c023e1c6d9160a1f0c6d048fd90021e1cbb695290e9a1bbc360888b0f1a092a475c43b16a51e1e58f8787164521661a38b068f0f1e1c424c639162d1e1e58088012eda54a43a681170dde1b04bb6874d0e8a0ec41f48a632b262004a8d87b92ac256ac2bf966325fe29b442c846508021e1c85c90e720ca23ac86a47c39092178c05f87c28d532c8c3a088010d5123ae2ad8a5c8547500415148e7a4da24e4b724839939a20e2354d4c90d5122e6139840115511aa6354888b0e8209cc2f583e728c6546c92d87d50cf2551c2c9814f204e433c1af843b1649222e3878b5921cd20e6351932905751aa63a094c90d5120864288b348d530f9c2f587f70faa1cd40118820842b0854354824a9043546ca318b1b163e2c045928aeb16391d0659488210e81208e5a08211165d208640390ba8a8b2a5430584cf0f7606b42f694310a8a22e452b958e9033374405f88490f87230c520474196562ca43a08b1f0f862c8a409c1ad07ca18ea3e1c74b1c5e2c723a0cb2d16562c7c59186bf87922982266d5351365120e445886885f3052417c84312bbe1334218c43100be03dc1c98483190617fc6348e5118b60d3c4568c868d2322d4b0c4521869e0f24b0c88a311ba13221c9c2f90e62052217cc3930862052402f80f702e213341f485f9015e1fd464185f10afa41f417c8c68899b10c407b81710292017c53487f5190617c483243938862052402f80f702e20e4c26681d31906316c6258c8718d217c44d88c812daa1bc461286d70ffa4232266c43101ee05c40a4805f1906312c2f884cd18d2394417c85208be3056462d45218bfe0f0cb758992899b1ff4832439380be03dc5f88a69072511562eb966e8863017c266848308aa10c40a495df099a115421881ad02921eec02f80f7190631a464396eb05f623ec48291e7114a018c9428c25112e30e2266c14908aa10c41f0965a88ab10c40a4805f01ee11540e98c83189631a41b480af181e321c3b48c812daa5de461280b90dae018c983896088ab017c22a8c4b14ee31a222ac149086202bcb7580f700be05242188c83099a0bec47d890523ce22946438063189631a46128769250a320470b8c388863017c534843088a7114c5e2812317d5114e08f81211a5d10c6218814912f2017c5cf805f01ee17641c9443180be10c45cf443788a61154409443197e203dc02f8c8305f623ec42291e71c62321c9fa86d70be10e4e64182fb11f62114718414980be322402f80f70c061afc3a08431086e074c0e78d5b1a862f6c51183932ac2348c28f81491ab110de02f80f70f86167c6a1843717a2148421685d31031148630182f90a42345a2cfc60307ee1d841c9859f0d2120666c78d4a8f87356c40c94ad2502338a218c05f0e8210c4241c1d318d110c63a086bf0862120c02f8c6907e620843e18a9f05f629447de89050eba1bf44528c391c860af4607482180be312c40fc603157110c640f87410d7e017c41083510232208c5cf82fb086231a2410c821104717645cf4821973e31a45178c4a903f1d0402f80f71ab620664f6842c8e83017c07b88191906180c02f881f0e8229a240fc603103e167c1c98c5a903f0bec4108c5a903359e435fc05f0d7e074c40c8c688b97172c6ef48198d7e017c30180f714d2320c3ee874198b61f9c51181590ec2252c62588191b1e483c64046bfadd6017c35f8483190e1d0425f8c688e83017c17d88f923ca321c47d91e700c630941f287e72926316a35fcbf100be120c5cf82fb190e23e447d91e5108a479c3f38e31114e316c2f8cc250ac30f7c195448380be03dc64143938fce05642b0432b86ce1afa180c3ff060202ba191c3db28bd0c2698787011bd61cf212cc2c5064508a62278d408397056462b41b99b8a2892046c73b2cd9017e04681d314ea03dc02f808d0372072c0e985d5045217fc17d88fb11fe235c8f3891b061217e41f495df0fea269492d88ed022e1cd412c86c1261e0cac1f78c452cda3172195c0371c410c26195850303a6208c1848dd91c861ddc60b871f06e21bdcabc422983a617546cc88fb23ce2af464a82290fea23b43a2874d03264c3c41c95db18510c266168da31ba508a64ac80370452577c6678da319f508a66788da31a19072e0dc808d00be03dc11480d92482072a114c1d314e9072e06c83e5035a074c2ea83090bfe186447d91e704520e4c31d86eb131e487c38294f90d9e072c07880ef2cde042462989e918c50e4e55e8c40845317542ff81d30c3223ec8f388d707e2390c01b822912120e468e28c6284532af4114430981b20f940e985d50c0222bc47d91e706120e4490f86cf2cde32520e5c7bb08061ddc16880f10fe616cc0e54391957a3432184d28519290bee2ff86188453305c1148c52839709cc1f280d9131e03bc0e5804d10b20062114c3e506c608a20dcc0f700be023417d81b90fea074c2ea8611174617fc30c8905114a120a0dcc2fb0372023402f80f70fea074c2ea8309145223ec4228dd112fa38244808c26861324843a042fb8372) (q (ReplayFast.packedGroup 6 0x12ec2e141e3a95a2e941e388de812b0fcc483406587e602540f193e32ce6103c1a2880f0f7230ac60a86d90a5e01941928c5083c74904ab09567017204640f19613042630ac60a96cb18a10c961f1875105921ad47a2950d1e9d0c663e695d08427335c1098df90c99084e66b8cb51a3a1b644b041e3aac204bc18c83732d6e1e343c988ec812b02549f184f106de084c65381e31a01084e3b282131946078e1a688de812b0fcc9209567017230fc6158c1518a20f1436c852f1bf25242024c10d02e616ec0f18049013a52b405083f3070e02542c38c61174a314464983c7058a0d1c3b087e7113225244a5815710fa22240d383250232083c17581e504bd078e0f1810c83eb0a2c39181e52afd078eab78c2a8093012461f884f18c2161c37e80a1070e07d43ed877319261d443c38e2d0ec2375436f870b03c645aa427c3870142277c2c3877398a2324ca568ba50dfa0f9c9ee894d10ea246c3b980e9055a083cb1882670b5e1abc28787208ee74f744a488450c0e041407e84ff0172170ca2886cf25463232024c04909e24f8c61f8c2b174a3184109c6fd042513c69f183f3187e30ac5d286fd0db209b405f84f110ce2194303887119260aac1078a1c842709b410984f08ecb55bc66b44f18db21d92024d2412ac2559c0978319009213c492080b92ace1dcc18fc3f3187e30ac62886fd078a09b41a3831f113a103a3b9ccd71b2234022ddc10d02e616ec3b994ad174a178c04e8c61295a2e9405083f3012a31441a388cf2e5d1dce1f9834124825584ab380490b7a195a2ddc10d187e1f6c9f044f1870e02840b2821f109e0cfa21ec579192502563a880950a8a19ac00e813e86df13c4ab6434198565b445d241f58d7207d4134410d821a31ba0efc3e704e60a7490f84050f764b740ff83410e0e1c1421e85bb03bd0b063fa82c0821b05cc3b9886d06de04323c3c37f014223aa1b7c6d5193104360868c9a813b08649da8a6706de0272086c10d193230541e48e4d0a0a24fc48d87230d661e1a407cc15069a3182086c80f04e607ec0868c9918c22e941e485e11c9a24fc4618a410172485462888138b220d1c16294db191904361f287df0dd6204c06c864f021a070a47ec4032cb923ae27a8e2c919f02e4445c5992a0121b664d81730ee621b46bd86f1193230ac2f0966f127e250c46188a511d630544458ef518c20d34326488b982a32642f08c2b1af61bc41b985051482222c05c80bf119e3142475cc2b070e07ec8998c61068e314452080b9017e233ea158ba49137023c00c41fb86e61ddcb5b80a12d4a08649da825f14a655e407781fb0031222e1a98767230521b63b9880f987e292c64c47738ee6326a04ec0f101de027400c4553880a1fd42a9454584e615122c4c40504e60f9c00880f1067222e44b88201044e1c1c2c447738ee605ca3e7c6bb0a351dce3fa85050ee51e1e2cc8c7a8ee745643b3c5990a351d36201928927ca37ac3f94733814203f22dec08f2b1516d64078766827f04c409f80188aa71dcc2d995690fde1c1451c4545812a34b2214c36f2c5d0e2e2148c2a858323943bb930f06e616f42d987070e0a154c00f874d2d561f420fec5b50dbe27943e78a390e65076e1e383472c9232320ecc1d903b622420eac8cf129105ce594857f02e62ca40fe81d5100e52bc3ed870f25f507560fe8173165207542c985af1646201c2c982c10de237841c58465164e113c8d8438b9bc21f6c387838a8583201c2c992f10fb61e1c49d96772a361c3c08b937b1f52117437d850f1a1e151458b87b716022c9c59282c116351516a1880fb0d0d07f60b98b2903fa384459641fd82e62ca40ea85930b5e07f45c18b87168a113ca608a950a8a1cc43788b850b1651fc5868b61029e1b5c5c08129209907f659694c10a8a1cc42c581fc8fef53bca8f41fd9c162c5a0b9cb2903aa05cc0fe46a189521bec51546098c0a55f210ac3c9147505ce58f817316460f24726893f11861b542f0858b164a141473394dc82e72c7c5958b2302e65324400857f14862c040d585e3165a2c9c59284a92c1618243db969282e7008c58e83e70bd61fdc92d87d50afe09bc59b857d02e208540b945758c125af2160c60705810a9e3fd916883fb2c8c58f81fd0bc22af449b91e503aa2ca4b0587c11bc20a9c37885e1157a24fc46183c90aea13fc28c89310b5e1bdc350956b29ba162c5bf46a1a9ba162c47545758a0a4542153ca4b163d07f65918b2903aa1a841538b2b162e2cb458c86d92ac61fdc0fe896709fe14641f183e90dee16bc58d8b010bc602fca2a8a41164a22f42ba925d0a022c9a42ac3e903fb298c0fe42a796460a9c350cb1f084f55bc58b42a7965a0a9c59581fd8ff6182c21383a126121fbc350878d250607f2213c5eb0ff6496c3ea81170f1a4a0c213483983e20dd48ee872d1b9e5c8a280c605095214046c5482382e241d2160c1ab28a6147c16048219482230c49f93f49033178c1e880bf292221b444d8a4086031fe418047c392362b1a3a0c40104320dc401c96588d830fc442a46a9ac025c72183c1f1242a2eac183896c873b04641ce446590721172214c5e30db220620eacb290e821aa40ea8429100a530444541d5927600ac33c86ef0d82045ca60951b2cee1e1c0ea814f08ca2d445c38b0d16c22e0437e81292045) (ReplayFast.packedGroup 6 0x5944a148bc885870b0c68542c798de012403083e7058e26946468c8518a230fc2ed83f11a2a52b45d242c7809201846be8d3f1a260fc4a5682a917fd0b0e5e082a919f90126030825102e6274c02442858c7a48d47854281a95a018213dd1f110d106e61aa81cd1791063e98593bf01f9018603089d3031d0186030818f04f606de1bc83dd0e7e1d440dc417582ea06340c18f8882eb3f2c0c0907a80c3063ca99818f00c21f5c0ba86630502063c03087d707ba5a5462885c1193659dc4018155029e5a0414281b718290a1659c8b55073e2daa030c18f2a6601840c783dd1856314461f8c8519360f2c13686d902aa30540f3828910ca21c4504948718c10a06b3c818e84f7063c0aac80325e101860c7817500c20c043318155187e321436c881884cb0f44aa6417580c205d41328cdf07ba09ec1bb87511006289439f944f1b8909ee030826519be0f740ba8cd11006521c6ee8385289e520466b83ff0e1e328c66283490e4d09960ba806104ca559c6378ba52a8a30fc45481db190909960ba806118de31441ee8803070a4bc4a4096811b9230543878c3f03ce1bfc84d42138e82007a0bac18f2a6605d464d93e1187d076e2fa8e32836f593cb604175831e0ffc3fc833302e9063e0308c6e82eb30ac0db806102ea31442fa8c6f0fae0c8429d873516522e94630811f06960cd4420818e82eb31440db85f500c20f2c0ba8c6f07ba1fe4aa9853b083e1b3c39a8b29182a047c1ab81e705e62204441886b103a0a2432d826d191a0bfc61f41b782ea0e2c642417580c2055663780af1749048e1f783c5081a048c44f406180c230aa091c1ab023e0b140db40bd86ce0bba030c061024602f420481a905c502f60918061081206a44f5407d8146145407f406180c2055420480490bea048c9f18b2919365b3403e8c61017a31441f1947b12a222942078345101e45543a884171e6603bc0788689027e0c3205ec347089501f60aa8c9b2d9a2ca403081db081201242fa812327c651ec37d894d12a2246c452840f068a01f462880bd246a455436e82ee817b048c0ed806116520554b668c9b0812012437d947b129a246c4a888a527c6103c03e8c51068a17d413d91550dc60bba03ec40906a601440508e192b6231ec357837a80c305542048049024617d40308d5727c62ca4b4a8c9b187e31843db86fd063e09b44af83e310ca227448b807d068a203c8aa875101421b3c87996090e3e02e40f284ff061603fc16180e9283902ee28484ac80fb103c95f83f31a250186594815503b6102402485f5024630fc0308c5106ca0b24b4583e304da326c9ee894924a20a12030cc3f19365b345008ba52d2a4f8cb45826d0dfa102430393dd15f201f44a4894d12a20b1c9288875114a0aac207852f00c20b6416e82db1406014405d80bd014216d43878fe91f5a214c7bc4155881201240cf8b290b0e102402485f5175a055461f8c6118a20b141a3826d07e2048cb4a8b2903b610249f1864d113a21c444886ff10d201443fa83871df9055620480490bea2eb46288403192630fc1f88123174a2ca40ed840900924f8c0ba840f0a5e0d1402887f50eee4c3c2c880a12812239437b934f191a18142df85df0a3e04a421480e9260621cc43b88710426235c46289170172055427f8515238e13f463d84731f8505562fa84e30502139c334815504c910a61a2826d07e217d4214887312320aac107833b067e0e8c174925b01fe1b3c27f871e885304a428f85df108a494446b9451017214dc29c843905ca13a4367960882eb31442018c93187e09b41f88123174a2ca444e889f10e2235c37f82ab041e1ddc1b98591067632341d185df0a3e04a4ac1817483b70b8c2048049033e102402485f5175a048c0ed8ba508523b9409193e318a231841a3840d113e2114b0d8579191910a656f81db881201242fa8bad02462e9459484291dca164462881db18c110a65948123174a100c61f8c9318a20fc413687f50eee4c3c1b985910dee3234b0d851f108621c4155820f06760e8c0ba87351499105eb6784dd0e650bbe3a882c90072388a16fc73305d210a2142d1550ea21b3c20b830a850317d436e861f0fa210e429e41b790fa21140dd81b705d60bbc2d1828505020b7a1bdc5090e41067e20287f528120dec0cf83a3096e064c13d801e896f1fd43a2929886f7191c3838a2085ff1d3c17f412387d212040918c84831f05e4af7818e86df1b8c574434184da368c6fc96088247048c61543258a1e29ca18fc31f18c10aa62f18d148247048c36c83408247102425a8049024612d41b7837b0649048e25a840900920dbc1bd87f502f2577c1f488ed2a32518c39a806d02e257bc7278e4b18a2324c64686050952176c09182a886f71fd4987951917490dbe0e68638868355b464d4325881206a477a834085c74a0464d428787d217e49c98ca884730eac04fc3b3059a027a109c26d10e621d44229251114206fc14382e31aa104361398213145901266428c6f021a012435f8c9883c70dec0f1421387ca037c06c81c30e6604bc70e41e38a8a04c45de406583ce4402024cc6f021a05cc02480650f72084c0f18345182a203c1a9823918a1084e03294ad03c62e9460a8353078e178c0d587b7187e203c628858706a201ec6498119191a4f74303851f1292211444981bf096e)))) (q (q (ReplayFast.packedGroup 6 0x24fc5d1886b0fbe50ac9068c288b870dfc28885d507e2559c5d181d11152112c61481fd2e5516fe17c8b26828b03ac0a28454860f175c42e42ad8ba6085a0a2cc6d151e0e2c5d140eb88aa03ac18382ad0b0e05121c8cb9300c62e9a195cb01162e229c59541458656051430083910a16192c29583c919390e462ec84cd1b1e16fa0a2c32b0af205141c585be828b13342e183df2772051428584cd07e2180430d92a9120a0f2445283911655170e45a96da899b175c2e98c8e86570f8c3a88a5f0d9e170a075c45501d60ab4183c58701ed0ab630885870d7d03ae2668b9b0dea31c40758afd18d103ae37a8c71099a2e6c25a85d913c61804285978f0c361bfc61088f911f60f7c06e830710e221141958c0b2a7213ac62b821100660fd415582ad0af209c40758c6b0186047456e46f5899a2e6c2ec86f501ee31a41bf85111152192c61081fd18e51bd62668b9b0bb23e44348c21718e513362c384cc87a30f4436c80bf128916fe1908ba68af737ec2898b9d18fe180c21e44cd951e03da22acc3102bf057c22a807a848f028c12344558af611542df8731188637f461987df172a0dfc34884cd18711a4606e93c50d9e54d49fa45bf88aa1cc462186030af6306c39386908af731044e984558e0e30d40e88b950fbe4ef460d878f187101ee0af807b08aa310c30185bf0af60f5c1bf87df1bfa2e54619898907ee25243f145bf93a631022bdc57b1836310c30185bf0d23166461b41b782aa06da2bdcc411836310c5d781db0c062e541cd8c3888ab1cc403d43438b2230ea03dc15f00f60d0c61a83c907be175c22a8c3b02861d54a52866b18665b7c3484455986a0f7c2c38c3d155623ec48291e7114a115436787df0f0e2e54602832b124630ca1a1c6f500f7057c03d8c410fbe0d0a0fec7510fea2eb44fd85592c5a16cc1d586df03fa016c3d886990fd50d0e4c08343186a2e5461c83c70a2215ecb908c428af71d441bf87f512f227ec1d590c51baa5b7a03dc15f0e1631041f189a50af601ec61a8c1b188630f4619974523a21f9a385c7290e1630d46208b95183618e461c8f91085a310a394c15f2ace3102393c5d700c6144ca4d4707986a31040e887068e1717642e98bbe8e0f559c5ca415f82be30c221ac1db05f1057e0af8b19072610d454786c0886b1cc4621839303b631042eb83d70fae2e548e6860315fe30ec47d832b0af230f42cf8c3282bf2c640af843500a60be461a8b951882105c61d8aaf183603741838c051c86228c2bc88dd0e5230f2290c32b11f510d617c8f9100a630d45ca8c4312d610d2147c603254d057e17c861102be1afc1478c35188212fc621428f92e6260461a8c431876306c4b5860313ad057e17c86110d7e0f849dc81351f220a3c0d68c3518821484619873d1f4e1c0403b815f0deb2abc60d46c1839e2e522b5c3d10ad51afe5478eee8d6b20fc4d946078c02549a2fdce45277e3eba2f1c6b30e41170e28586ff1bf516fe289978e8b770d9c3bb874c8b6b237446291df0c29168e5a1857587f2139a2a2c5d7042d14f68f3884507aa13aca9c87c90172046436789e08a771d842888ac8855f09b415744f18a16112a273c6030dfa1b6443c44bb8a0e185225bc5d3085912b62ec977e88970744b71443d83a210ca183c37d060d10a630a87c311fd107e1e295c487170f1c0e8838a882f180457f440d84ea4dfa1c5c5d906e10dee2eb85d917950dc6300850b0a550d962ff8702866b0f142fd43218bae22d4942431f8bfe0fbc1e485d71541011e37a8047008203f217fd6ab247d0bce37890fe8223086420083710eee1df4b52957b2af258ec0c980ef01e2044435c80190132099a177c27f2401033e070888f090204bc1d1950d019d0b8e3d48caa85bb0ec415c42db9b961cec094923c85b3100c3bb837305030584b1f42518bca5d8a111c26d0dae1ed411182d90f8a5042067c01901de033a113c59117e9088e3da948505ba57ac14441b9879e15d2085c00d281d018631e845c8093042c96d404380c20944024804328d2200c024c227008601240bc8061044609cc16d8901050206e4a138751242a0df43358dbb1ba90a0606c85f911da485450a41b9844e088c14082e303720122171c55300c1088e11380430092018411182db02f21d444768eef148631845d28c6f187e305464683c712fa486436042db844601240bc8227284e1fd414081b998de2e9464d8c6103720f1c04a843c8447010c024817900c21d441be866b1baa2eac16580d901aa053448095fd0eb22a046ea8027059a02444f2822329e1089e02191db044d0b0e3dc8011112e03c419c422780c2010c4ef836700920a0411395a518dd0aa61e385fa844f05e4100ceef215106e66378ba5191a5b345234043808654cc0308043295a01240bc9677029e3144b3b964f0b821c3c64d8c3f0dfa40da0a5c00b0295010e63781b90092018414085530086355c100834f044e34fc5e481cd0b3a291c44e8d3523ca15e4b0a422780920a0403081b90aa6010c6ab82c28403355c154404380c209cc024817907ce004420080ef01e23bbc19c88b912e2009c00c82010536010c11381f324761a647c98c14855334745ea82a91a990a8e7d482a2858f37042e742c3990a0aa45d241b998de0b1c024828107e60b0c16d81cd03722f241e1944085b7) (q (ReplayFast.packedGroup 6 0xdbc7a28b93185a1d5457f8c2682cf0f5c3a9857902cd0c6605e85c30b465cac18c85351852307c2cf8c2e8a6b205c0314319863232520e5c53503960f4c36b8a0c8b4702f424b860306de2e4c6168aff157514d6422884d11f6250c4d78063191d0dbe05e857906dd125e05e85c30c4a32721b7c5c30e822abc5d340bd85ae019c3a180bd06de577c17c849684771d4452a81ad07c61004164836706161dac33e823a892f2c8c58f8b17165a1754288863086df0b5c0338743017a0be41b7423b84760d9c164875107c6084c7a2436f96462c7c4248b00817b3e440ed80bd163e2c5c9408b2c817b17d41b782d700ce0f8c3a88a5f0dba02f40ed8f91092e363c2d18535185e12dc61345358b7e228c46e92810a6a32422d1cc5718e631ac1fb85d306d5125e2fa836f05ae019c1f1875114be1b7405e81db1f22125c38386ad12ee28a42d146ad91f224148f288a50d591c1e3f18c6c8dc726bc17d8c8a8d5b25ec2df8c290fce307a24bc36f07c61d4452f86dd0bea0b5c03380bd03b63e4424b8905114a1ab460f8c210b3a2e4a356c905114a23ec42285bf0af21f0a2dfcaed2bb512be5918b2b2a3e2c5a13cc0f70b7d032e13c80ef095e032c05b409f81e2027a32dd5ad014d0dbe31e863f06dd187e30f87088af71c1c60145598e9a2c5a2abcc091831151636a8a408a4717642ea8b0c88ff1fd42ac445fa3e64d7a0ccc76b033111063d1830e85ab026416a4439ae0e3d1221ac17f17c90fb6813818b1f410d0608284dd01f90cde13983df066d017e075845500ce017c1a0432b83ba070a02fc05f0e622cb41bc93dd1292253c8f388dd07da2c041958b23136653f4595432b96020de40ed8b2b06564fd406e86cf27890fb62ff8baf1b1e1f5c266950716450d0602f85ff0c221afc1a08629163e2cac3818b228683184435f80532bbe52b41a083f116462cb42738b1680bf017c21a83ed0e9e1cc40e78ba90b860de42aa93dd1292479c1c88dfd107205c45cc974702b2155a1f6c05f0e621f5c0a4405f83a6184435f805f18d103b658e87e71659019e22a80eb00ce03b4398843907da088410b8b2c87db363c1f64439acee0fb65928aab11f247949ee8b2c8443175c2ec8b1281db019c22a80eb04420fb416482f903b60de41eb85550872095c07687e10b861d7417d870b2ea637d447d443987da0b2417c81db06f20f5c2aa84cd05f61c2c47c88fb105e479421c844127ba2ea2220c2c906f24cbc1fd83d7035a3c5499b80390fc110e617d88fb23ce15140318c2e87db0f5cb2d422185f2019c22a80eb03b60de439883190bae0bec47d91e707ae088410b8063185e3a1c4c48ba88633318c2cf8c9c84431334385821719225e343eb8ba883972e9c647865b185902060318c2680cf03ac22a8067044202040e58b1e85531aec13441cb87e217fc22f8b2a810302040e585ff0b860bec48288a507e24a142198ba681030be40e58ad505f631c45cd88fb11fe5e341ea884523ce22ec63581bb037a1f243e3811901721b3c39a8e392bf6302c21c844118ce144c04086b308fd088622a822105522c7c1c58b008553363c59285d3042e577c596422180ce260417c41cba39e0be2033c0eb08aa019c11085c3039508860e58d8f0999072e17d88fb120a479c45296db184201e60318c7080cf03ac22a87cd039615543a883e30bfe0aa417c878f0bea297c164836706a2519c36786dd0dc60c6401c85810a46163c00f86b704420cfc033854d25ea36941f680790d5a214437b857b18cd1606567858107e20512154cb01165a0aa458f478f8bfe1f8c1f884330b472ea42cf8b9886832dbc2d18b78855b4f746b341cb8bf21f343a891550d9e0f8c07584551b1e072c1648367061607942c08341184e0ab4617458198d60ab463941cb88aa1e3c0a4858103951e3e2ff878e839717fc0e587e30fa60d3c7a091c48fc7315c2cf8c72839705640e587d3983e0cd463247cd87c61154aef8f910ea21fd417c87d30d9e2c8c58f8b17150a2c023e1cc6b0cb62e6a3c7cb1f162e2c941f889d68deb32c4593438f87fe0cca075c38f01d61bd422a47298f3e376a37ac78f19061bd43948c290fbe488c5d183ff192e25944a491e71366274c64a47298e520f445d14729aace50ac3948c948f1f1f5c5d187c3039e2c9c1bb878f01ba4f1412392230d9e31e41ff85132e5629923c7c78f18511f0e3eb81db192a1e3c61483d717460de44c4894912ca1cc464b478f83b6234464a4575972615d45d4438f8b0e0e3a13dc3f904f6258a3becc9d1506323a3b9d22f00c51d962898ba91742180c53d4759812e226a1c7c0eb08aa03dc0ed875913320de43eb87650e9e5d2c4b286fd07f225244a691e710ea018c00d80dd1bfa4f1441c86cf2e8e1f249fa838f2a922e623b2c99901ee076c3b287d70eb2085c312c0f7165a2ea4312857919211896416812115fe1894423884d0b4e13fc46c89430a6e018c9fa8439185e1b3c9e847658eb21c2a394c0b90e511d662bc84cc8e9f2cac0e78ba68e9b2abc5954741955e47346ff8c8e8e7f18045d48ba10a1629ea394c26d121a018a385c21719391c1e0318c168deb017c593464b83a22e8a2e1c5d70bb22e9a21ec103293a041a0a2d2a7087a3852075c0eb08aa05146368c8307e217542df85c3192a1b545358abd03a2) (ReplayFast.packedGroup 6 0x5bc429a835311be0d4229acad10c2a23fc48d8c730a431bec2f144fd800e312225dcbd9176a4a045e744af83a227a224bc1ab142d11fe40492fa886f359c0ed8d44886734643f38d36845323eca9141b7a3ca23840ed82291a8d01e647c807923ca2b9203cc8f9120a4794452960b17662f645e683ef0a5d001e03c85d90ba617542198437151e001c21986111dde0b5c0db443785f22c346c78b80886701e42e891ff0477174c2ec80ed8b222e8203cc079086603dc17c82d700be04ec0038611162e2c9c5918eef0a2217fc30a890311f22cac8f2823b2bbe03b2219c00700f2184409d86be8853018c6b442298452267a093ccd519c101e609380071b1e50ac9de956702761bc42cc85870b5e27742148079190e320c218c5ff0e4d01e605c850d00f2547c36d8d31128101e664786d900f110a68788c21185a1c0c612441f8a22321a20bcc6d19061c0c64a4127800e04ec20b82d7024e03ac2ff815f0c2213042cc85af0a261c9c19a84291f2243ba20bc00702760d4416b812702be03ac2ff85ca87c7315c0e88b98824f049c308813b000e13042c885870b320ea418f85af0bfe144c3938615066a23ec0cf847f117e43bc3678de686a30d4463943a9974207446354127800e04ec1b286110982161c2cc831f0b5e0dac093872706690dae2d7836506d6253c46e84ba86d75cd40e8973686cb180cacc835183a22ea219acc7103a22e9a18fc64b18d9076e1fb86fb12c504ee16b813b036f07b402f40bd886202f209dc0070e620b5caa280eb02be04ec46885ff185e056cb48414587a629f209dc0070e620b5caa281b70b22057c3be969080f70f442ba40798876450a003c06700f217440038bad0289001e03c85d30bb2174416b800701d617fc03d806702760516b7593bd0b8504ee7198145063e04ec48a85fd0b2202e40f281db18d50c7e5cd8335175105162c88c2680f30d4418f82d7000e01ec0a280eb0bfe186447d890523ce22946d1807886a30d4418f814505ae001c07585ff00f63e44aef861911f6241442288a51b465bda1a8c2d7063e051400380eb0bfe01ec30c8905114a368c348431f828a0b5c00380eb00f606dc39885ff0c3223a4385414585ae001c18f87311842051461683c900f60fc407585ff254d051616b800700f60c7c3988c2107e203ac2ff95df02890c7e61782d7000e085c03d41db9b4637e420f400780ce164400341bd87ee1a8208ecc63193a1f9c64a400780ce001c08e95670276223c2c381bd03b613348e688fb120a479c45295db00c60c661f78c6283b713346168c2506ca30a20dec00700ce161c09d888f2a8a559c0de8c2118d631c4636898d155506ee2c38c288333261c678411d82760f840d682c90802066456140ab99f233a2003c0ab000e0474617400781562b3c0038067024e06ec60f40ab959e001c0ed831917360e6c0558ba883b72b3c00381db00ce049c0558aed063e5cac0a241db959e076c0034319800e583403341db80ce049c18c8c5703b6373462d431981560c7cb958619063223e40ed91e518e61f9c636431f8b0e019a18cc0671b9a06f6aa28c6883770fdc1b5412786fe0f8c3dc831906a1047600380ab80ce18443fa819f0b3226da003cbf70752309c616860117260f540d589c700ce5e648e6850b11f223ec3ec925d11c221148f386d30da206ec0de831f024e047429887370b0e2afc61480ab086e030c2af882b000e203437c84fc880f1ae472343a9955e2fdc0338c8f2a8a31c41cd8c9d0c0247340a288f907de238463185870e7a32540ab851f0abe113c2cc8c7c8737180c1f9814486df1664611431fa3f25cfc5c943198592543409f827983622182040c6110ecd019e04082d700ce030413c836f01020b5c03381cb0632027c314850b0c020c7a18cc61104f20dbcadf427981020b5c033827312a60dbc0e585530736363c6db831904f10e6e13c852316462cb458f853b16390dbe16b81ed00cd0c7e30d88fb23ce2c7c5918abd16550c6658f8b2d080e2c720e5c08105ae019c17c81cb013f1eec20292dd07be037404f974f0c75027e1ef827301ba032c19b82a1171a027c00c430782e24192101c579060d072e16b806701020be430881ed130256fa05ec4af165a53bc58e4081817a020413c85ff05f22c8c59583a9162d059e5918b0107362c5a040c0bd0ab2059c0e593bb023202f46c784cd07c206b416b80670632080c30086e311f6241446b91e7114a018c0408c2918420c7c9088e43183e1cd4601840105920d9c15e876b061607e401c420385ae019c1018aaf18422ac460f431982ce072c9dd8135017a363c2668c71185a0f1418c8601254e0fcc1f78c9d18c61cf4341870086330b5c03382031546318a0e5c7d702cf02f42ac82d700ce059c0e58601017a170c18c836f0a6a30a46108b93185e28a4bc6831f11f6309c60f875506ce1ddc15e853c86df170c3018535097e308218cc0bd05ae019c64a8ba718e217fc5148905086622941f983ef1c8632746318c1704af1ddc15e41cb839615e412b8aaf1725095e5578417184d072e05e85c3174e30b42bc874082cf02f4398855907ae02f42e1831902ce072c6148b93185a148417d41cbae56170c29a8c95174e327417d81cb11f6095c422856a82cf0c64164837907ae02f416b8067092e1dec30182bd02ce))) (q (ReplayFast.packedGroup 6 0xbac24083a50782223c097811901c2036c0a084e106e231020a0ce1d00fa03fc39984ff02822abc63e42eb80f255943d2800705d630746168c270c020bde2858a7885d701e43d29565099a12041d283c1111e04bc08c80e101b60bdc0748e1d063e018c175893d11b20c9439d83e30b4e14e21f1c0790f4a5594266952700c50c964688454863f323c62086010a160fc44f98e2710ed0bde03e80ff0b5e13fc399814085d7234461d4141800e0bac031894111ba050430092a485d7314c6478c170c024a940f3835311f6241443e88a514e20baa07fd37f113603fa16fc8f12c150aae37f8ce683b71df4620414183b63042040c063193901e6040860100f20aac2ec80070a16186c47d88450b222b6203cc08100f231c415585d90c22130430380628177237421b40798556184426085d909fa050404086010a1601e40749691033e30d437f859118d64a9447c925d0b0e02ec18f4141810231cc15585d900f203a42cc86fb0c0216bc2c3831f0176050421b42afa36646542618ff4855702045cd41db8d661dca040c08103b607440038325055613c40ed8081000e07441928535055707442ec91cd11f624148f388a5095e0aac6128c1f157a10b461682c1185d0aae0e885d9239a241445284af11f621146e8871118b6303c0fd82f684772114b0f961b191d02060ed8081036e07442c882de81af31544b28454810307442ec80070102307421691cd047630ba040c0d7000e02040e885d9239a08ee2c8853c8103074404040d78c02001c0e880d70bb21b340e885d92bb65df41f988452c36164464841db847612dc0038b9703b608ec5cf8b93096e001c5cb807901d20aac1f18b9507e20aba1f1c57509760f8a2bac8a30abf237468f44bb872e0fbc25d43e38c9a14bc1a396f103f60f8a155c511172655c41a8423b8556001c5cb823b03b50aae300807901d2157c5d486110982001c155456b814256c2155c50b02a616441558ba08abf142c37d960b0b6a253a29dd281172513f687786d9017e1ecc27e45358c720e2c61c44f18716306a25dc3e3058207ec19a8a7f2de112de2ec85d5173d01e62c88078875313fc952439d86a60e721cdc2c118b50bde31c82f72bb50c9660e8c4b0c722e5a16fcacf03b6157c56782ad92d6180427841db972647349408535175106de1c5845481032abc0cf8c5280f302040db8079173630846e68c68836f020403c9701036e14ec00381db183a18e462541b7855a12dc1cd861d036e23ea040c611098201e487785112e02255c87786d907525c0447d88bf010212a43ab8325017226ec2d7407980f212ec0038ad1188e0b7c42284fd91f610da03cc4bb15a201e421bc6012a4501e6003815309762e6c1d48611098201e447d88ff108a235c8f3891b086e018c05c833500fa17d42d78513033e30d437f871f0d9e161c3fa831f0fa2147c39a8a5a897701e425d84fd159e14ee29d855fa39a14f647d8905108a2294b0d89e918ba309c3888da3182207ec61d453b974214d455589bf174616145ce4535972623ec48291e7114a0e444f48da317320b045ca44fd800e313460e84fd155626fc6278585189113f647d890523ce22940318da318a6067c22a44bb80f20ea428586110982001c0a982ab879607442c38599063e16bc2ff851f0e4e4a945d388f9120a067c43888e1114a2e5422792bf0dfe09b41f8855f2dae0d141a382ab02ae1d749f583e287372b3c1cd85130b3231fa25bc39b175101e62858078855b001c1cd8c5483b7001c5cb407980f2076c30e88fb108a0ab416f807903b60ab430e88fb159e06dc5c9863117510ab60038c47000e035a0edc00702a6076c56895990c2a23ec42282ad014203fc05c8437973651441d442ad82a6184426096bf2eae5bc20edcacf06ca0d4430a83f3120a229429796cf2de106de422961b184e18c464840d7983a4a0462a40798b0e180406b8bf70c2a23e447d890523ca21144528079036e076a03cc60117ee185447d8845000e2d6c156843700f20b7e5cd961b18d501e628a860117ee185447d8905114a001c5ad82ad0c22202421b91e713d201e41b990c506a60b7c2bd40798c02185447d884500f212ec39980b9139510de0038c5306d738dc60e42ad8a2a001c1b5815305be14ea06bc5870c02035c0db861d11f223ec48291e5108a22940edc1db086e2e6cb0d8d05055a358221bc96b09f9076e0ed81b7836e2b44219cc73004a30d20edc58108a906de0e88acf06a200945ca41538ad6311a06bc5f50c22161c3078515005a001c065853d01ae03ec2698153036e14d422541b7800e01e41c3836b0c3a23e447d890523ca211445281a702ae06dc25b8a110aea076a0a9c153035e4d8a0dbc8e123ca001c2198575086e06dc565457595da13f61e184128867001c21984fd089e267a1b5c36b063d14f606585870a2a1ccc03c85350a7a112a29ac5f50f261e34a048a4f0fa101e60038079063e187447c88fb120a479442288a5096e284429a81db83b6351a25bcd331a7612dc692407980f20dac30e88f911f624148f28845114a14d456b84368a6b2bb41e189e9082212ec1a9961b19650dae567836a80f31804003853500f21872225c3732d6e1004140801880f318040038079188e1764576844a8a6b16bcb7885350ad707445cb453d812e03f229dc6010b5e) (q (ReplayFast.packedGroup 6 0x185447c925d0dfe1404b48435198763104518858718790cde6438c811462161c64142399896314c525845481db2e6c07685871745054e1e494e881db02ec87781530bfe14442ea805704722e5437f861511f2497428080ec847317fc2a98e1f174d077e3dd840505624b740ef8e1d0d9e1b9411c8029240d07f61bf81fc82a7054c5cd433581fa2bdc0814153975202ec877851106ca1754355960a8177015c8e78b9b096a015c8e780250a1602ec2c8860114f22e8205dc057239e184406e84b5004a0f2405d8b950dfe2a1c3678b970652014428586010bae185447f891b0bc603b62cc8b9c817702ec25a8057239e009406e809f048e054c2d78057239e0cd407640bb80ae473c5cd84b500ae473c01285d717520fcca3d80bb129d0cd630082ec864b08d42fd42db879a0b6a151d40305450be6ba38c1485d71774a7540cd821a0332171c3c308950b062ef9556857b07342ce408d8bba0232158c0d5066d0a1e6db8172842f047429141db82f20e4a0e5c45519f906ee13f805682bf05e40e5405f85ae017a075c2d701d50346068840c82b70b5c0af414982f2052208ec17905f1039615e80e481c70ad407140258c22047432181d118e2015c22c87f503a2015c37480dd0a1618041f3921f186a17640128350823b1844321833500ae03741f386e9243e2e5422c92a30fea1cfa06bc607136501e607c946a80af164402b8c2700ae047403c87d7184a0f6c0038c1d070a36d406b92e3185e30b45498c1a823b015c03c8007183a2e4c094838501ae30b451881ba81af0f744018155290e37249718c03183e30bc1588c1a81030a1c62440578b0e015a03dc603042e056c2d7405780ae01ec04080791b6a5cac08e877901ad04761ed80af870a4b8a02bc007010201ec05780570bfe2e8c645952b1929015e02b8779174d015e2ea84b50ef2107c02b8c8e81af12d464e841f0cba3102057cc4f0bfe1de4629407b800e01e4040807b015e5cac92080b9085d01ee03c83dd0102001c06b8079070a372403d405780ae514a03dc07907ba02041c292e30b3201ec5d083d1187501ee36c851100f62e54a2a8c3681af2e5c1e8838525c61152040c0d700f202043eb8007189632046438c830bfe0e5a06bc9d300f10206040807915c2035c08e8599050d047603c972b023a2fdc3938c9d03b6144c30a949f11fe246c16080a104320b8a160c521182d035e003859901ad047603c80070b32035c1438ae102390a1e5ce8c7d18ee16bcb25411d97ee0472114c12914610476b9587270a261aac08e40d7989e314c2188c48810301e41ee800710060554b4083851b920f74971948702aa200c567850b2e56185447c88fb23ca21f406b8081173e320c6448c5b092e30e2040c5f50faa1cd4387855703ce0a1c8888c650dfa30ca03cc08100f2308207fc5ff18d901e62c3808118da17fc04080ff00f21de4638407981fe01e40409561248202e408c951d18d608a42cc8c6681ff020407f8c68850f0f2c0f382ea810301e404080ff184a0a1c0dd8007183a0f0c2ff82c12f3230b2160d51d2ac249046138119017208a41b7428781020a1c6168007183a0f0c07f8c250baa39342af8940850f01e404080ff184a5474ab09241184e046405c969104531754286843b045223ec30a85a90b4e15c2114c8bf11ae16b2040c587010107261f88c408103164407f8a9f010201e40038229064a0e6c62782c1192a0a1c4d48d5f1286072461e88a518be07ec3888c12873703fc54f8079000e0f0428185ff07390c966258c8319020c945558905114a368c4f4839b187108a607f8a9f010201e40038229189e0b041f18613082d0f8e300800701fe08a403c8081153e313c1608c951206320a160cc830bf20fa4ab087f524821f5408c952901721cd428184a90d9e132c46088c710fe21bc4ca90f318be0b0461e422981020f8c07f82290bfe2a7c03c80070a220e761e289030c2a314c47d88ff120a1b64928887d117e246c452871f0dee112c63188fd0b662b1c3ab8c41017207ec0e2839d182d112e1f7975a87c708a41e0c0ff00f2490405c83a98fea54a436785ff153e140c2ae42298bfe03fc54f8079000e312c640851f0452321c1cbca790b322cc2114d5610fea046447687350a72235c11440818b2202021aec6d71afd0c966258c81064a321a146c3f314650a1ea8f896f153a312a040c0ff050e2a7c040894111ba0f02040c0630102142cab88c86850f03fc03c8007050e0ea2145c905114a23fc48d88fb11ae494447c91e5078a147c29c85370e6a2954367828d0e460a2c1cb803d0c9a0b941ae87e718a90ea654f83a907835caca9143a9953e5cac47c88fb23ca49741d48c81192214b464543a9920a229447f891b11f6235c92888f923ca184430795612482195c06380b9025e0464ad585f90f722a7c1e281ad0a1625a428f85390e6a295436784d521e61c7c14687230516173c67383970e5e16f4225864d048a155a192c71315550c7e5578c5285db141c53c42eb86920bb20a0c063128223742eb843681ff01e4ab287a50282180424083a5111e04bc07080db000e311c6108c6b18e2372c4a088dd075203fc70e88d118690506175807909020e841d195650f4a001c2668141183a30b4613873b1b9607244a08c1f11ba36cc5558c28828301e43d29565099a) (ReplayFast.packedGroup 6 0x218c595815b165a0c042a9816682b701ec08e8b23006603dc59385ff115e23ec47c925d23ca14441cc40eb80f6047407b8b270bfe00cc0338b1b164602ec58c80eb0e1a218c5968301165503ae03d811d01ee2c9c2ff8b230066019c58d80bb160222bc43188fb16562114b0d80d7acee2c9205dc07b0066019c07b811d01ae2c8c5938b1f163617fc05d8b1910c622bc5958905114a27a458e94ad162e0a343888b2d02222c5205dc07b0066019c08e8b1b163e0f0c07b8b270bfe2c8c2ea80ba81af01ec019806701ee047410b8b23164e2c7c58d85ff01ae2c640b38863115e2cac48288a513d22c742c4842d1659035e03d803300ce047458d83c301ee2c9c2ff8b23042e02ea05ec711167502ee288852a815f01ec029403380f603dc08e80af050e02ec01983db16462c9c2ff80bd28be144430a88f923ca1f7458e87e70ffa2cb205ec07b023a03dc59385ff164a2c8c14380811632144453c8615165623e418091e512ca2cb2019c0bb00f60474057828701ee2c8c5938b010bfe14440198615165623e447d85c123ca49740c88b2c817701ec08e80af050e03dc3088b23164e3bbc58f8b250bfe144470f861516564904ab094ad017204640038b1707520a2a057c0bb017a035cb6a83db06461ff403d811d01ee02ba06bc07b017a047458080f7164e17fc591967700662caa05ec07b01ee04743088b23164e3bbc58f85ff017a2cb45448e1f165502f6b6a8426817701ec07b811d01022c8c5938b190bfe02ecb3b8b2b2c9a24fc43580bd079e5af4580881b165902f61e696bd165a1ff4b1e8265162d02ee03d811d16322c8c04086111dde2c7cb6a83f107862c5c36c84e7165a2a243788b2b1d9a088c3b140af964e59dca4980bc8103017c58d407b80ae00941ec8385083a0eb404080dd05421b3c0ad89d315c202bc05d850b0c02176403d949b27e901ee2ec8c9d00f63102040c08100ae009457083d9015e1c3c15585990c220cdc28d90da8103009402b83d9293e0e1420e83ad15c202bc38782ab0b22166430883370b5e146c15191990b0e1ea468791b5270211e47ec40338bb21ad2012c057055a00cc139802512a631c406e86010a1602ec1238c670b2231ac95282ed11f6311c8f394b927a5009601980bb0bb231a401280d718e100960198057055a31a4300850b017617642a98c730df6009430d888d11f2315c92e8e13002100960198057055a154c63987b718d212a430080bb0bb206ac2c88c6b004a224c28f8238804b25244659531004900ce15680eb0b22015c139895303fa12d42cc86010f6a02ec0e880570bb206cc0d581bb0a16186c47d88ff108a479c91888bb2e2247248fc93f507be00cc3328081047631344ea87370a6214cc36893b10956030c415880d0d62114423e423b920a229447d80bb03a208ec20a41fd8176074402b85d9085a473464e8905013e22940fe8c5281d702ec02b82ad01d616441e381d10bb218048e688fb24620f7c161964b1c3e312a161d799190103ae2cc80ea83fb02ec0e88057095e318c04e8711182d03ae05d81d100ae1764285859103fa321c63e8c8f0c02473407586a711f61b3c62988452e264f4a0fec05707ce02ec0e885d90a16154c300861b11f62114b8880b9243e1b3c8e488f923ca0f1c19a812905861a4c07581fc866b10b464842ad8176015c15683430a1630d4300833501ba0d441238c6686a3015c6ce8c710dfe06cc308859118d60bb49528c4711f623fcbb4837f12361cd46d385e31756014219ac3430c0230d405d861118d20d4463889b30daa24dc49f925d11860cd44ed4351855a0d0c28580570c220f9c3fa89a50b3231ac634851b18ce185cb4743438c0202ec1a1850b078e07442ec852a868702ec0e885d908aa142c30d88fb108a586c1a142ad8176176430082ad0a1610ca156c0bb0bb20ab219ac75701d202e419a43378a062cc2161c2c323aa31520fec42d1911056e06e8246804b1f0402b80bb036607440128c5715a60042075c50d254a10ec21040bb8176015c30880eb01db07ac3eb80d9111503ae0fe80eb02b60b5c05d8ae101da2e9c5d48de3151907f60ad82d701d6015c05d838515c203b45d385c3173e2ea46f180dd12ca4f149ca894881db03b45ca415b81762b840ad80ed0c02175422a8a8b1751056e05d80ed08aa015c1ec8b97173e488c39880dd0756091c4e48765173903b602b89a1017503ae4e980bb80ae02ec07587df295a473c0768c4718e22d7c63440ed81d602ec02b80d907ca070c08c8d930ba2473c46494ad021a1f7c07683c3066e144446d805711920d42076c45518a60e3462540eb973603ac2e180eb0baa2e7c0768d9d00ad03b607585d5173e015c308921d08b24b4456740eb817603ac07683c306e22e52076c05704e603b425b89530b8503b602b82d701da473447d91e70b22217a076c27312a62e7c2168ba90b1227645cc40eb81762e5c07680eb02b617fc1f881fd0b86256c5d341fd81da056c02b8981173e1c340fe8ba881db015c0768ba707920d943198b9e86cb027c25f8ba881db015c139895303be12dc57140bb80ae03b4a5680d90fbe23241f281c30176311c08c8c7118d628c411cc58718d902ee07680bb00ae52b406c87df021a23241f281c30232364c2e88239066e0d441b28587149632521b2c5110bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x644b3b811d01fe207c093419f82ce018c29d8b9a832359e40b5c0ff00c62b3c0958b9a823b03fc03d8063023a2c3c0b59677161105ae03d8063006e00cc0b392811605047607f807b00c6174c0959679161103fe08e85d91c9203fa0afc12b1611056e1aa885882570fcc1e1828e824f018c5cd411d80c600945d4406382b605ac03181270256057c25f8c5280c70ab4093812b02be05ac69485d7004a34ac301861911f6479c08e80631991056e093812b02be05260128c54824f049c095815b006e00940958149024e0d540c8816b0bee32742eb8283185e18041778aed1159064609382fb025505ae09580250375056eb398650824f0ab40ad813702560f3c2eb87c10c0600940a480370c32283447c88fb0d9e47948f3819101b6142c0cf81b702d65e3c09341b78bee0bbc2bc842919b9067e09b815b0c06009409581490bee00dcb9a842b05de30820c8c6cf025604dc3d08025029200dc36b80db19b605ae1f2921e82b70ab40128c72825703fc0ad83f30276180c03d8067006e05ac2d085d716ca0f0c2858a5925021bec0748b4d02560b44552416b82b610b407f415b855a0cd207fc07b017b00945964037804a01ec01b845518862c6430180bd172a17640ad40bd804a00dc621860300f62c6422a82ad186a0f0c1aa812b004a0aaa01bc0bd006e04b205ec07b00be00945968c550c0202f464e85d701fe2ea40add59d102903fe01280bd193a180403d805f18aa2cb4156819118e502f6012860101fe324403d815b17521764b3b80bc82b7009430080ff192201ec02f8c55165a0ab41f48c73055605ac28588a11236281207fc07b00be009462a8b2d0ba626bc47d8905108a22946eb816b17520ab463940bd80be00945968c5518e625ac68a403795f6253a012c025006e076c308807b0d7e00ca01bc07b006e056c0e98b1a804b02f40ed802500cd02f605e807b006e03fc0cf837b02b6314c1e48b1b239a24144528e43286a301c0888c44833f03fc01b8033239e08ea07fc0ff0179056e01b81db188d03fe0cf8032817b00dc22a80bd00f6017c07f832118a503fe01b8455017a01ec02f803307e2367460e850b036e0f143008b9725522a242e98c4c817b00dc0ed807b00be311a01bc0bd02f200dc0ed86111dde02f407f84ad102903fe05e8a7703b600dc5cd40bd806e076c30880bd004a3bba05ec0ff006e01ec05e85d71602238c8e640bd806e01ec01980ff017a067c18040bd80f600dc1108b13116a02f207fc1db066900de07f803703a600cc8e7805700f604ec595888f02320f0c36b8063128622941718b1d028e2c9c56086f7150d051e03d8b2b146210c459280e38b1e16ba01bc0ff05da072401982d7028e15e40ad803701c6316201bc6010bae2564366803682b7072407f815b05d9051e0e482ed0f4200cc2fb8d93155e309a071c4050bee036c1f284c510ae263c139921f028e530c15b80e329f10bb60e487c105da0a8a0e4c0ff063e2a2417b85ab120a22944f480371c86318c0e48111182d0c7e07f82f705f70d5409d84cd0cd90bde03d813b1655056e2eb83552e3e0bea07fc0ff0af201ec0ed831f0276056c30082f718d50c7e0ed831f066a1e84635431f83b604de09d8c7081ff00cc03d81db01fe0c7c544813702b6473c2c785af0e4e308209bc323026e076c07f842b184104de191831f03b603fc63681db0066036c1e783e50bee131409b85d705ae0bec47c88fb24ba479c3e486cf243e30d4367803300f6076c28586ff13064f442748515094e362c633433580f62c7a191c31f1512076c638431f806601ec0ed813b063e223c08c815b18da28c4635415b82b62dda18fc1db0276359407f861911f6479c6388dcb18d504768e7811c86032c041c58b1885df13140a382d085db473c01941db83b620c42e0800700661f5c03d899905da09641778301000e2abc6674301806601ec17687d7000e0964177837b05f60dac47d42ef85da001c62942ed8ffa001c01987d700f61844176801b0e9e4bc436b82ef05f10bb615182ed0bae0c048e680330fae23ec8f383908603175c72442ed80661f5c1768ba684b32c6c0e78b9684770c7c60e405780ae2c5a0edc5c1047605e40ed805f0fae09645cb899918a6313c0e781db2f1a28a462688fb108a479ca9c84eb23f24fd4031811901721cd43678c1d2eee57ecaac93c684b308ec0ed87d704b20c044cc8ba286030c0411d8815108a23ec0e784c88603096411d81db0fae0bb44cc8bf885db17640e78e4884b30bb42eb84370476076c3eb8a45172a23ec8f388f9110e1ff452283912ab25a145c88b9902b20962176c23b148a076c3eb8ba684770bb458c82ed04760ffc3fe95592d0a51c458a8ed716390bb6a5e823a85870ffc3fe94ba84770a8c156805704750ab63eb80328477006c3a788d104750a8e02b8558851b15342cd428b89060d2446a4287a61650dc0e2426589023bba11dc6c1163108e61d19738842f4e0493881fd80ea03f20ddd565029106461aa81d307e222b205ec07b13d20e2c5b68b57022202f20b3c0dd0dd20f9c90f40eb806601ec3088eef172e03ac02f40f781ee2ea42ff8619120a229407b86511735056e0e98c708277559401940f7945217649298dd681d704ec05dc0dd142500ce03d80f7023a00cc03380bb16462c9c58d85ff01d6) (ReplayFast.packedGroup 6 0xdee0038cee86e3001c649436f800e361a1b5c00718c10d960038b7486a3001c6b64343800e357219bc00719a10cd60038b628647001c69a4321800e34e218fc0071a4d0c060038d3c85f7001c69f42f7800e2daa176c00716210b8e0038b8e85c3001c66b42df800e33d2168c00719c90ab60038cde8547001c59c428f800e32f2141c007195909ee0038ca684e3001c651426f800e32d212cc007196d08ee0038cc08453001c5f04227800e2fba111c007179108860038bf48407001c66141fb800e2ec20edc007197107660038d0a83a7001c68341d1800e35ba0e7c0071a2507260038cf683770df471641b787da43120cfc00719090676821904f08d641220c8cc71039a2e9a0b5c2732cc2487a0b3c7812525057e28484bc82b719c499d41558f7a1efc00f41418ff605040a440578bd6015a0a4c4052835051e0038c1482831db4ab5412b87424f0a093c6050a3e2a6a092c5912da5046e33b862a81d7001c637809d800e165c0218c990013001c2cb8c510b2e04ec0038597001204aa02fc0070f3230aa004c0070b2e31440038597174a165c04e800900be592c003969c80bf001c0fd805106a6017c1ca812680bf001c02f40c3800e30aa004c007013a165c0758ba5000e09fc93284030eee0dcc18a83c90f6a5a543ed85e5004205049428aa72b86227444f86cf0da21b54369873903b22114b0f84eb2a7244e405c811b024a0b84448826b04e20a8406183a310560cec4938009101a498c31a84572259050600385e505b20dcc1e48c930dfe292c64280dd048e31ec10b8509089e47ac7f9912d0d9e06d41a99777206230540f9963881d7001c5d2800724ca17940759763185503ae003926507925a5426080eb187d027600385970086027464c4137800e324c64d93dd187d02760038597013a314409b813b800e2e9209bc0070257204c6304127a9b65a7204ec00718a2001c021880901fe02745d280072d9a3a5c08ec00728f6326a04ec007013a2ffcb05894923ce372c113409d800e5b3464d960b129225448f388a5114e14bc260809d182903fe00396430e1e45b207bc0870b5d03ae111879880eb01d49cf40e38db231a206bd32904c102f60038cdf2d32349a05dc0072d6102be0038c7a810353149e2407b87de1c92033cdd918d1018e0038cb519861fdc65c4037800e0f3c66b8ced19ee1cec2ee803680bf20dcb4e4057900209ba029c007193500dea7787c68067001c6284025800e3262010c007187d006e63780078042001c0e881d300f62c04019807b0042001c0e98a8f1636008400381d300f6006c0198037239e00945938b1700a62c942bb85af0a0e55d2029c007006e0b7c0124037804204ec03d800703a62caa012c07b0042001c0e980bc803700cc03d8021000e074c20486111dde2a3c09d888f239e2c6c08c8147162d001e010807b000e06cc029801b004a073c59689ad006d014e02b8a9900a5015e010807b000e06cc02f86f5039e2c6402b8081006e25944a491e71b9615e4592405f8042001c0e7807b1632015c04080370bb208a4592819d01c5014e03d8021000e06cc0294057804a01ec0109749000d00de003807b036600dc01086111dde54cc3a74037800e01ec0198021039e06cc01286111dde1d3c58c8b2d2cf205544cd86fd015e5d0a003c021006e01ec02b806300be019c12c80330176001a033c02100be2c0454c801b004a2ea43e080670dea0e4436b893723ca035ca98974281af008400d82d707fa18441b6877b29260e8c19d821905f20d5cb0b977a80cf008458080251752019c3b4801b174210c407140679bfa035a02fc5d7004203ac0108b0100be1f0436080670dea00945d486030f82377c4a491e70af2217a033c0251752180c4f78dfd1bbe48a41c8406380c6015e1568033239e30840a080378042015c01b807b0e9d00de02b80672a6600da06bc9ef160100de01b967900f600cc0108611172a1bf45cc899b02aa02be00d827b05f1019e02b8063815e008202bc2ad026d00de012803700f60084012813b2e9500de6b882ad18010086010807b00cd008602b8033004200dc06b806301ee314c1ea8a0d0d9e1b5c0938c1c81ef008403180d700ae176428586fb111a59e462240d78042015c0a485d9085a311a031c0210291015e0108063172d008607f860301ee17641e6861911f6211440a8057023a180c2ec80210c31015e07b85d901fe180c30c88fb108a586c40a807b01ae03dc2ec80ff0c06186447d88452c36205448288a511f2479402b807b02561f9c4f48b710af22dca095c0370066059c30185d90c322414452807b16d238345a040f781fe180c0198063006e03dc095807b00ae03fc07b815f0c060fdc0ad834b00c62e9c4568b9a82b7018c589815b1611057e301806317ae2f3c1f9815b82b622b207bc0372a6600dc0cf803280af03fc30180f70bb20f3430c88fb108a205402b8021023b00cc03d80371656283436781270545008647d8845102a01ec58f80211655015e01b80ff0c0603dc2ec861911f6211440a8905114a00cc0b3967900f62c7c706805681ef03fc08e80f70c0600cc031803702572e9c2e183cf141a186436788fb23ce0e44093c0dd249103de03180f702d6047407f8127040604aa07bc15f023a018c01285c301ed057e08e80ff00f6018c110815e823b)) (q (ReplayFast.packedGroup 6 0xac43dd840525ba387413982b703be027c1ef80b7021215ecad6821b24ce05ac05c86f7028231c46318c17190e0c641a68505078e212c20788a1020a246c28c80930e41050611382af05621eec20292dd1c3a09cc15b81df013e0f7c05b81090af6086c933816b017217941ea8a3f0452316c6348e51069a539c367829d03fe0502114c09f07be077c20282b10f764b7470e926702d602e413d422785621eec20292dd1c3a077c04f83df24ce05ac05c87050dd6089c01288330a0e067a113c2b10f76101496e8e1d03be027c1ef926702d602e438286eb044e0f442f086d51482230c49f8eb503da08a2084c33902110c761a8822906860c7415643bf87920f4c15643b78eb6216c8fb40b5816a0efa1b6d33b01ba485216ec40503260b72144d1e724a20f4c3e593ab05110d7e1f081ad0592100c7d3878515824dd419e86a50aee1b2403b822f1a3612b418542af900e01e2142c099282d01e6a4f83fd08460e9421280470b260e0c03c82af06be145c3cd858b152a0a14221435f87fa108c1d284250706164c023879b0b162a54083804b050a1122157c0450cb5075e289847508de41fa03cc42507060ff421183a5295e5d9c02380790bd2145c4c88be9156e130c25e8f0a80f352bc1fe97670de205cc21283830b26075c21183a5066624a4023857f0f5e162c0b8846506be1a1ca3580f500f20db435982af0a16144a1b6c6f101121624823905108ea414a1afc17106be16bc9cb900283af0ff4199892903ad05560aa83b6808f011c1b6936a8aeb032c19b4493a2b61c5c8ae42e98bd6010a023c36d008d019633780a6808f0ba402392e307ba10949bc864523b615d42128065100e124c02940658df64abc0a380c300ca1b5c60691628aeb201c01242e9884a201c8ed8032808f011c212418f866a0b8c71a83e881971b5c1804047880236fc8ed92e307460f741ec833b067a086415a818f0b0a032c40382e9008e0be42ba858f0b360c0419b86d72166424cb54803a8b370d5c84a901703ce047c5c9458f866a59ec1f445758cc60fb4bbd803285f30be42ba42e985d20a043ac80fc8b0b201c2c245898b125dd465d45898dae1b54650458588024b8c1d1833b04320f641ee8dbf0b0a08ec13881fb0aa6076a2c2d2e307ba0f64378841f23b610041d1833b056a08640c787a90b0344cc87f824522b515ee20094ce8aef0acc9ba4575847609c415181fb2c1e0a0a0c3c1870302403a2b8cf7d02f63e322afc4431f521e0a2aec55d0abe46dc234919e8abf11bc235919a8abb46a48c884752359074e1a783550751074618f8351072226c41cd41cf839e074c1fc81d0839f0fcc1f881ce8ab3048419145578dae26d43e443c1863e08a41c8964b06a10cb62f281cd2ec50af640480fe84f7178428341cb9fe606d481841198bca0f243e483270396250c08c88a5250a0af472183c104f60d8c19641cb8bca0f243e483271286047c452928503950d4e19a83530545154e2f280bf0a0d15363fe92f0855f1acc157453d8bba53a229dc701101114e637f80208a6314c429bc043004914c629880208a6b008401285319496067a297c52f0dfe2e52297c1cd0dfe30d2296cc6b039a2e82295cb9f039a31a2291c57f2701148624693808a3f164c2214133826612da289d089210e11a484145119ee23dd423a8f768a1b143c2d7450b8be2320a283c6d51041083e10782110e020daa281c67f0d1d0abe28782ae8a03103400d4127815e051c00d86b3000e008437f85090e42245c48f88e1114a04ec1cb8371078e049c20781570e7a10c2163c3b9058d12c62db938e816f09d406480b7096226e227ec80128c505761ed815c89e3009c5f644eb87ae1732273d531073504e68b4813922c1139602e808289c3107c378851b0a1246ea266c517156d132e38788f32169132636b83d307de0d3ca7344c78932041a16fc04305bd131633c830a898718f4af144bfa11246040bf904e88c74154845817f230d062e41a818b08c63dfa0c5c18b1b72400a25ed26f0c3d0d7612a95ba815702ac36c835c8977376461286d7190d12de6cb8e071b3e05f471543f58dae47a445341bd8406076c0de826e807f010401f979280c70a3c0318270858700cc1618dfd06d61f5c09d842701ba266c01283cf0f6a2a6401083d905425ddc13581e528ae21ec257883b07d90b0e54c80211bfa0dac1fa87d70276109c06e899b004a0f3c3da83d90d9e4fd449b893d23ca515c43f826b0536079425783ed05860472257c2c5023e594a256c1f9098d04261ef83bf0cbe042406a84828957009400d819f10661b540038aa6894f2f0c9bd434983a608441cd42db86920b6a24bc20b1389120e1d194a088b3037422c84e488fb0f24a7344598ad25dda22bc2cd06fe570222ac08f014208ba228c45d11621a72003c00724c9112e003964e886f001cb214433800e5aba021c007008510c6003880e82e7001c0b941a9800e06a2217c0072bdd10b600396c68857001cb094429800e5b32213c0072d2910860038f3c883f001c6bd4417800e509a20ac0071f6110360038ef487db001c59443e9800e2d2a1f1c0071a210f460038bfc8783001c68043a9800e34721cec0071a990e6e0038d488733001c6aa4397800e32321cac00717110e4e0038d4e8723001c6b1438d800e360a1c5c0071b09) (q (ReplayFast.packedGroup 6 0x69e2c586270c424fea079ce8b043a007a054c6cb0b9d01aea1880db02e5015e97c849325f21c6438d91628023010c02b8519034e148c021859707ce0ba402b80430c5a1f5431081a701f6146428b94c90f7200442a7960500d500461f3804309fa010ca8d801080470264048801880230f9c174804300ae145c0d380fb0c5a1f543d181730a320c2407c802b29920d1c011827300220a6c12682bb015215fc0b8846306a6077c235917e80470d1c02180570a2e05cc17483e70c5a496c36f87d50a32069c184827b005653240798023147215fc0b8846306ae0d4e1a981890306402c235900886af00ac1db81df0a5610ec296435382fe4064235901a82ff05fc83240f38e1e03cc1a9852f21750d4e873818920ad03ce01583b70a5e4622035c04101e6029a032c06b00c90c260228308834f0d4c1a3804300ae145c17483e70f7218b4310925b0faa1b3c36f8029058e173c2a3872b25aa14a408781a7031605ca1a9c57f00850d464008042868f0ba41f3857c858f135425980b301f909ee17483e70afa53f20cec00f002e029a046c08d2161009e0138cfe81e7053cb8e82c72429022600e801701e5015e1f382e90afa010ca8d8801148653242cb89a302e60f9c2bf94e32c5a015c1a387a32992147c0bc814f033a498c2c9802b2702022413d419d82f2053c0ce859300550d1e02182e90d6e15fca8d88010b2e164c0b9814f0056157c0ce938108a10d0e8c2917908ea461a19cc50f00550c6618c912e833b0674229850f1be50cc6858871b215d02267d7808886331c6489a4309a6ca140c22343078f3a1a6c18742f380562b3486742c38062198423c93168583021c01542b78cf64b12072c3df08064c3c3bb80e506110ac60f883ab075a1cb4997836c8513113c015421187fe08d41c7899915c2084419a8289042e10bc0b8947110620fa4ba896b8842f011c10b428995c2084419a8999046a0eec21781712c7a0fa436b81e72d6908460198ae1133208440238171085e08d41ff89292c7a10cc09d811f20ce50dc802421195c2266411a83ff042e10bc0b89471004241a4108836a842f4c3c1dd8deb1521072e08f8121199905ae114835306c9057e17b83470669050e252815f0055049e21d802a812b030c3ef80c30102006c09d83c7024e078c04980c100a60dac21880950b0e0dc2093c13b0186020400d837f0042049c021813f0049049e010813b078e030c2048043004a058c2f283710a72292c0cf80dd048e085c0158509089e072c0a1804323d6453436788090f0e049a0b1c01b0086058c547853482c7161c777407d804209b40218025000e14e45258331123a26740cf80e90a1202e403e802a82bb030c1e987c107b61b5c0ae80bb2d661f5c179415d944e00841b487d70a9a0dac0cf80530bc2155a057c0af00420ff434b40af818602bc1b5815d175e00920aecd8f072e0f4c2ee85570e62014a057c2c906c2030c1368d8f072e0f6c02187d7004a067c21085dd05122464563408da15e1c6485a402b82c616bc01580af02d605745ce8b21011a31f4416948e811b02bc2f5808d1c663122046c02b02ba2e74b0d967718ed00ae0158c4928da02ba015c16b164202bc42388d9005631f41588c79011a523a015c2b1108e2364057816b02ba2e7401596770e6a2c8463c82c118ed0ac62bf80ae82d7165c057415d82c61f5c057815d100e058e0b18c6682bb05ac0b1857f0b2e05cc63385af07b6517c0ae870f11e605c49cb906282c7058c63f80af02d716bc2cb816b16410a0e1b1863682c70fcc0b18b9d2a260f1c1f985af0825058e0b191cf0562308a0b1c28307e616bc0b142b18b5e4a02141c283015d0aa630587ff13210a0e141859702e50a0e14183f3078616bc1aa967308210a0ea8d8c4884f7144413d904308f6411213dc47908ee413a0c5c8350316060c21a41dfa2ee40ec8b890770ab624ba0cec1df033908a6114835906ae0c7a114c25906aa0a0a094c22905da0cd409483948453112c2ac822283bf077c82584692089077e23781de83af075c844908108d642120efc475208105ae3fd85970e9615fc9cb830682c731f44e18c74827f369ca1140ed804204b4029408181da028404095452eca023c11580a3012e488c1ff83ad07560ddca4f83d90e1e05ac07d80f90a360a849bf8aad027e058c18684570f12085c3ce8ac482d703b4040922307fe028caa284370e1e454c28480ae81db020491183ad2a8a0ddcbb2949f01da051c0ef954f028203f406e876681db07c490a8b7b0552037428d8140810303b4040838507b24b8cbb2949f02d6502c0a381df8f523eba0b5c38507b24b8ca4f80810f5232ac0a082c30ecd0506083810501924fda076c081070a527c6ca8385244e010c1d683d90536037414e8bc325c602e4bb280ed045a16640a04081870a489c1ff83ad07b24b8cbb2804301da023c04b80a3014208ac04080b901ba03ec0b5829d0283129c722814082d700d4b11820b23f64be428485af099505060fd823b04f6076a084c5e5078e104cae1889f0e6a21142a5866a813f177c68a40938f760ac4202809f03be4b7470e92670e0a1bac0498ba7013e077c20282b10f764b7470e92670e0a1bac0498b9f013e077c20282b10f764b7470e92670e0a1bac1ef8227055e024c0b580b9042a2e6a049c227055e) (ReplayFast.packedGroup 6 0x324409e8c8f0012309c36b8397024631ac05f8c4d0796011c61d83f90dfa106438e8159289a30420acc3970b2600aa09ec12318d604fc09e967918b904fe0918c6b289a0e5a09ec12318d654cc08f870f055630ec1cb88050bd632440048c27017e31346089447073e079c74741238012309c08f8c910ebe02fc626839706aa0bf208fc3970c1602fc626874b0ff6007c62e8c8b023e31ac2c9899119020ce40918c3b2ad6052437b875d0952181414484f9119a222447a815905f9048e37f8009184e047c63583970e9631743fd860b017e31342c9899119020ce409e8c8f0566165c5d081231649047e1cb874b18ba1fec0048c27017e31342678a9525e201e437b875d18220a2c61d4009817e31341cb94c900222e8464785e5023e3844635874b003e317400483ef1a2a2c9208fc011072e53245d080bf189a32441778c6b100e543c592814f023e40e205fc397017e04fca268c6a827f04d46478397027e309c36b81631922182c3fd916913221bc209fc0bf06fa04d4647839729922e841778c91012630ec181813e82c704d41cb82ef174253245478319184d02fe09a8c1102c60c34635831b0612309c1cb8c8f0dae0cac640951f13fa02e405f92ab17410cae1848c27191e1b5c1868c6b1822058c18d8397151e2e8441388a70a5a24fc592891b0b2a0b52186c73102c7058c09a8c8e82c7058c5d0830d18d632441848c27182213ec61d80472a6e31720b1c397061a31ac1848c270fae50c464080b9026a323ca8f893f1186058a186cc910612309c1868ba1151e0c66ab78c80861b04d41774309872e53240088ba1061230ec04982af19220bbc6354309872e53245d08011191e1794608830d18d60c241f88c9106360c6423e431b872e0d343a58c5c8633004464783970d9e1b54640851701ba116426393d0861b51b41cb430980220bbe1779339191d0c0e0e682fd8b2e2c92177c1cd164a165c1cb42e98dae030a16ac24d00561c8a165c943114a4a1400d42bfaa3e1b6c05f96888577107caf9420f924a030a028c051041e0082085c10b08910ace008845b10a90ac6233843e80571acc015427b88f200aa126c509005508fe23b802a846711d4015422788e600aa10ec4710055086e237802a842f11b4015421188d600aa0fcc4690055075e23d802a83a70c6489841d18ffa085a0c3c1870ae106ce021853a801310240044123839a048a0b3c37d080d058e2f0854482bf0f34257414b87c20caa04ec409013905162f982ee826b546c0214123869e048a084c17b031241e2069c5ed2542010449540cd80221bba036c0170295007e2bf801e809300cc0368024803f01244cc8043003e03342c38eef0af20f02066c049003e14dc019813b0bca24cc043c58707d901ee00d8033081a01b61f68a6f0275007e29b806d1e5a1c140248999003e15e42c38043010e01ec8e786ea80f7022403d8033081a03341708725072503364d8839680f7022419a83e9072a01ec17b408983a6057a043c1d106c9007e03695810f5a01b40888f2d0e0a18340b384052b0201243ba8b7d010e2df40b480d3019a010c3d485830f3e149400f808907460cec15a80fd02064d149c2851a81131204b5981c30de24fc43424087880a0cf458583a3059e034c07e810324fa070a036c5370b0e01b4003804900660fb41aa88370af20e5a024c04906ce0dfc1a2857f00862664043840d004a0f2404483e10af2042413283970a7a067a084c043004a0f2420683450822227c8f38eb506d60e5c0cf83ed0bba4eec06d84c9154e0bf4b1980c2811315fc09d81b300931dd4084860d0fe60e8402483ab061a1cd404480870afe26640038043028a058c012813b0bca570a084c089010e15fc2c380490086266409a8145004a3bbc00383c90826227c8f380071dde04ec0848193914e030a0a2d3bb0a6104d62bf80890b0e18344cc85bb29ae105c8898021041e051a044c57f0086160c7968227005615e437b802501860e5c2ee85090289021e2bf806d9332006a024c58300da1ea42c380891e5a064c15982b5133215fc994860d0eea15e4015813516fa199c9eb835f26a601240434135826a0b5410d92690ae61714293971d0032034c3114193811215fc796876f03262664036802b0e02161c3d4813503f2342209ac41722621acc0a340898afe26642c381351dde15e4b0281d726524dc401094b5021602240a641d78af215fc03689990b0e04d4777802b0422075c16587a925b657344284211826a161c3ba85790afe01b44cc8eef0056100c9f28169009257343d4885083af58144cc857f1dde18343ba81d715ea0e84181857304661ea4293971d047e57348f6814683af2bd42b9879f0d5104d65478134827315a40a141358b0e15fc036851b0056010c4cc87750aaa08442bc881102720d7c09a80210f3e08740a194ab03ad087628d802b0a12010c994821d0d29075e284855d1c06075c18d853707362bc41ce421d88c22f0c351805684231ea403641399dde12aa036c57f13320afc1d0806d0b0e084428d406d8b0e0afc1d083ab00da4ab4015857f13321dd410e87b11e464e0c1a1841700860ac491f8138843b00ac02187a30d325c1c35e8dd509c2084613290ba83670dfc1be8345036626642bf85830af2010c0a383ed004a06a41cb842d07aa20f20efc7fd0421)))) (q (q (ReplayFast.packedGroup 6 0x3e84867821721a906fe7f391b1042e468a071c0e3184102d605a85ce836f072c5c94123a806281c08341218246048486581f921a50486119821b218d047e487818c80fb42fc85e8211218100ee00d811f0076007c075813b00fa025208fc0430eee00ec16c801f06e65adc0888147004a027409d80950dae229c2a9893f033e246c0f0824705a900ee00d804307da00ec09d80250bca24cc019403b837e3bbc021801f012604ec12b836707da1c0439e8147044a19bc0b792f5023e06bc08981b7060e00ec100901500020d640908305143e0c742f78390836f1ddc20187ef261e06dc15d82ff033a126424f8be8837f010c01281bf07da04ec02181c51dde006c1ac800704a2030c1418146837f06fc29b87c1038b006c0038048837f04ec0218eef004a006c1ea8007104e104444f8561018506d637881a1883e45a20c6ceef217505f605096cf01fa13fc05c81f482bb46048b9821122f50226044807506c902be057815c823b479408e41638422452a0afd49306d5027e09d8043004a0f540bc842f02be027c00481212ab60c9c42186cf0daa1b5c8f2801f033e030c06e93d301d9057e0bc8579085d0566a0f8dec82530f3c3da82c51dde109c09d812900a60fdc08e89492a6e21f4405866302be09ac1ec80dd28f904a62a681df028d027e021809f025200cc004853713620daa094c12901ea0bb417b8395066a0b8c3db83f7035617941e682c505d61cec6e58937127a2504448887f103a09ac17881bf03ca1f1405c83e907b20a6a04fceef078202240ac809f071a08841c9832307de29ba04fc09f075238f4111409f934e0e641e883ef013d056617682f7072a0cd455982e2825b45148a682171f85048e86890c90422435a058cfdd042e46aa035c3ed02e60aa4596812300d62c0409680b1165504b6a9b88a7163a24dc02391e5025a2c62091c3ed00d605cc2f4851705522cb45808b1712ba0abc06e8b2b1b5210f4a3d81d526dd013e2f4862f09624d04442804f024504e61398401112e12e207acb2d07da182c3fd899102e5035e144914c81970e8499f40b1a89a010c0b981351002268ca04820701960d1458a80d701620e243a580f516ce1d7c59f40f582e6268c1e18345014e237c5a740d79cd6032e58a81731002502409a89a3040e000489d8245046e458488f869f1b5d02c65998b4316ba029e0f3800080eb02241cd834b063d01a61668749087101761c080691955004e0588012806300c402e406984d20186458813880bb3e5c7ce82111f3100c601890cb042e434a018c22704f6431a009c4d30965000690590fd00c2000424f8fa5092243dc24390f900ba004c34682c280270184000849f1f4a482c87e824905150006030859300c2482c06b90f9091a3e9407a800121ea09a403480a68003056407a80cb21ee018406b90f9091a3e94018920b21fa198487d80751222244c92c932126da4adc1588ff1096a004c0bc8000802701842468fa502c6419c00990290f4e14cc881416385de05ca03ac15901ae43e490590fd21f6058c882856d00ea4eba0b1d20b21fa032c87b866101ea0184345944a82b3018406b90f9091a041207ac06101ae43e4246920b21fa08d4a68810521f615249d740d7819643ec905844d0286058c7fd80f502fa035c2a4815881af482c06b8e4481eb43ec06590f7241643f407a8de51fe103d60b180cb241611340a180f51ff505f6052806082c7160c03040cb80c2482c87e84991f4a01a406b90f504d20924053c17d054501a62cc8061a41643f4053828d21ee018487d821b03ae43e40348fa480c3029c2cb828d21ee058c26c90ff09b60a7c053920b21fa018487c82271f4a06940d09327019501860b1828d21ee135c2688a191d02158c0c680611b110636740828d21ee058c26884d71432158c458920b031a098ca6884db20523fc484981c5036a07ea0c6c28d21ee058c26d80a703420632146c0a70b0e482c87e827b1f4a084429090f882c7482c87e81631f4a0a3487b821121f2029c2c38520851b029c0b18fa50b22281a0b1c0a7241643f4113827b21f243dc0b18587139d058e2c880a7a41643f40538fa5044e43e417e80a724160a3413194d121fa3e940eb90fb02c60b9c177c18121250b9e28b82a282c7482c87e80a71f4a09ec87b817327e2058a146d20b21fa029c7d2822705dd029e053828ba1ea035e3d69106814f482c87e834501ae029c87d40d781ae0d1490590fd051643dc10890f906064ca4184428b85ce035c24a84db21fe0a7c146906727320fa4021828a8613391413082a2851b135c26884db14323a042b3828d03190b9e90590fd02e60c0c87c821121ee4fc41734303a7320bf69ed906681af0d1490590fd01ae43ec849851702e6060c0c4906720524fc49a290f704c20844177d32921f1035e90590fd014f08cc10d90f721f2011403780d7014d0b9e814818921250a2e36b82e2819743d48149103061e0b9c19b8043019506360218ff12052424c0da84d9270a43fc14f83d10dae2e4a0bec18d2125058e0be902882b313b4880413f8016112209ed381139a0412092c5930499048e2c5859329d9047e0b8866f25ea16c205fc22b024a5a5a004c397017e31340048c270796047c648812318d604f464786d702c631741fb813f18220564403807918761bf43f44163823e) (q (ReplayFast.packedGroup 6 0x10c01d8809031901fe01e8dfd00f700f403d83d900fe025c3d5945f01fd025e9c3807a80ff00f4a85807b807a05a401c805b00fe0a2c03d8097011e007c07583df004e04c43d18bba80f70a2c09d8043004a105c77783d525fa227c08c809300f5046628084111da60d2412c4039807a016c12e80a104b600e41f681632ab205a409d81a905fa024c27a801b0a6e1b3c08c416980860f9406c91cf152d00e602d825b007a1ae412e8039270e0a2a01cc0a1008600e420d813b2a82202429b8eef12fe0a0c0194099851e0dec0538320807b00f43d492f100b600f412e80a1032a058c04c804302d20b9c15e416980b600f412e80a1032a058c04c81a102d21dec1598e1d2d4906860ca87a900b600f405080431b4a4ddc0d782cf03420e840da93b90319068602d803d04ba02840ca81630f521adc35c88b700860cec176878b05ee0acc0aa83b107d6088c44796a90341058e3bb8403003e058c19f41958f52016c01e80a1032a0a2c0d2c01f057506563d492f10079058e19d82cf26ed03ce021803b101100f63d4803d0f5e44ea01ec043007a19c426186bd0946016a01ec05b116e00041a2803d0086058c0798237223e1e7488d82e50aea0f5cb91841c82c7016c45b8001223208dc0a3403d80b600f4145801f02c606540d281c9857610bc0b887ab20d5069602d803d02c6065445b81a522761e748858228832b105c2158097011e50ac06382c482c7016c45b8001028e058c11b87a9223d058e02d87a902c6063201ec05b116e0004021803d0076051c404911f031a08dc0b1c1a5227500f63cb805b007a097c45b80010086058c0798195003e202429b911f077e1b5c11b81c911be0ab20cac05b116e08a41b383e1032a4eb212fc5f701b6010c33884c30dda1af436184a10936138a114c05b116e0bba01ec31500b622dc0008043083e1bc415488b322d2446438091430f561e7401e913322ca08a4bc342518516007c075813b0a6e07cc04a42138f520aea106c7a9211907ce00d840d04a1041e06d888f020e03f42448515115604b202dc7af04e24e1c106825f00b619c435d86b705ba0a5c148829503e6041c07e8e1d0a361b84373821305a6101414542dd80865724af389bd0d8a0b744e8828a84e34e1c02182bd270e083412f805b04e20a5ca7881070d760c1428d4271841a016c02186f106821aec00f86f304e2041c26c830084e3137490480b0847b13044928020841b08f40a3405b847a016c12f814681e7010c11d86d50dae076cbbb827080b7083411e805b09ea051a02dc23d028e08f417f820d01ba041c28a8303278a04ac33b81f30d6e0c1c90f83a306123a2c079929900b61d1c8fb8bdd0fdd0c26665828a860f0c14145870f05da286a182d1cf0076007c182430381ba4f148e7804310121e7401d801f06060c1607583ed1dde0bf2181c4f3028d08369c387a905fe083454790bb0086009426086d722d10a1600f828a841b0bfc33b94330cd2083400582850a2a49dc180c7a902590bfe11e81470d7649ec35d86b70f9e041449c80b18f5202c217ec28b0112027c00f95f4847b1ea43d7823c85ef0c3c6d2865885e30eac7a242ef81760002176c7712cb10bae547819e85cf20a4505962e85b30ae46a880c285ab010c180823b014e0b7a166c033134e0022162c37f0d1257da161c0d903d6041a145c2c30b0e0a2a161c36b05860dc20f1c10d03c60272161c0530ec2010c404916f274a4bea159c04305790a2e161853700a60b1489d82b312a22294166801b051605cc1a7836a859b0f2400d42c580862022145c28b081e2bbc35f808885870d1400d828b0a6e0f24207889d00a6479415942bb885e208a0a9c5e102a501862c8859900c10a9eb828045808a0a9a15cc35500650aceb0584e685633e6c0c18fc6855f097c133804d2ae50aa640481b4839748d402b40b1839602c2153c04b020d0a8e30488bc851b45341089144807309dc01c9374851710a400d427382e210bc82f906104224172080c1010286137c02b40b580120dc43b48032815302d40544263ac161bec91642579f723eec1088fbe848b44b47db82272261079e0e4820303ce0bea11ccbc30e59088e12a82b884431a6435e935526461e5c0ea421d8afe18843139377003a044cbcd40b38166058e3d491688167122c24f914302c6456a058c0b1233902b605980ad09d1081e31681d5849605248fd41998c5a0482027cc6d0bda364c02784ff0a32145c103819919c655d40ea8d770d9e2004a944199840e013c28b84ff0bda364c10e8199299508760278519005a06b4ab088012eda1544a94874506b6069a103c207192d013e2c582070bda364c10e848101b6223cab28a8f009e041c02085930b2e1e4c3d692ff047232545768221189e0d5441b8008844303d45a4824d2ae908762c985ed1b2624b410e8221044609348ac42238bda364c1038d79100235dc4c381d484430ce4093913e843b33ac6b986d9067245648a888010de1081e1598c950bda13342f68d93130e0acc37882a6839b31b40e68ba281c714ac36c8b93039a038a0fdcf9704663e720fac1fb03ea08fc1198fc883f745cc7e3827b230107d67e281d722e90786844823f2105077e3d7844083ab0934a65404f8a2e223c06d804e8397072c0fc821d1fa1072e7ea823f2325066636c8198838b) (ReplayFast.packedGroup 6 0x14636b83c523ce169472682eb006500f613686d72bb65d8c507889f0bba02e42d280091d8200ca01ac0c300a2010c01286d7081200ac01a801f00761eec000817902220154337803d07c20d9c2d8870104f208940ee4055805641bc39e8c0d05dd01462048043005600d400f8371004a00ec000815702221cf401982ef0ed20a1c2f98008806b00040bc8035057605c4217836b069e00de3d6906a806b007c015c4090086202429b805325f60ba401b4001808600d4015800101ea1f6c23f4001805605cc00091cf008600ac171803507d21b5c07a87db006f010c4049235247e45a2015c0010056223c09780db239e17dc07093bd0f4a00dc01ec20505dd00de123802f01420e1c07e826904ce38749fb96a30ad202b2015c02f0056010c01b86f10ece015a01bc0010ece0b0a015c001005e010c015810d0fbe0f9406c877f03d6037c8fd81c30c8e1a9424b81a304cd00ae0178043083e1bc401b915b0b3200aa01bc0430de2107c37b8035005e45a48598809003e00f48998051014209a4133803703ca018427f871f1232494402a8c7105be0f8c205930080ab010c20f871f123249441df893105a227c40ec4051806a010c12c81db0476102c4ff403d870e051a01bc02f0ad60284133922b0ece5b3a01ac0010fae05cc1c2949f1b7e0eac3948ae10b32161c1ed92e30fae010c040841f038e0a4c01b96b3006a018c16a4037805e028428d805c800300bc021800107da0dcc01b80f3007600f42b582bc807b00bc0a3913b22c200ac12480a31f8500de09d8587008600940408ae1008e015409b4001810e000407a806b0fb60a2a000c13b005e00041c380a104d2079401b803d010214dc1078020807b00dc0008387005e028413481e501d606ec29b813b047a094201bc02f00020e1c050826704d201840f2813b006e0a2c29b8405003602740f1816703ee030c0f988a70dae24fc15f859110d6246c321960902fa1454135845f089203da01bc36b15c214dc040803706f654dc1b7403795c214dc040805b00a5000609d8043000200f40288ae10102551402c805f006e009202fc02f04de0b841d483252ea2029a01bc591006d016e3f380559292479c0c94037806e015202cc02f01320a3cba88324806f5a1c01b405583ce080c17d82db071500de01b833680a3000429b80eb0072017a000c001007b0e141bf80ea8003000413f8081012a03aa000c02f0086051c01a841f007a03ac2c8805100aa4d2c1168ec92a9e08aca6b863d0202002c28a82090892095c000824480ab00bc7d79117014600aa028c28b00a2094201ec147005e527c01e83251f5e0f5c91180a3011e0eac9a98794807b08b405f863d07ae488c3cf82f0806b00bc0218035045a08ac31e84c3001608242c04035805e39147d780a3284a00ac8ad402f80b2016c145802f006a022404b403580d2016c01e828b006a01541278253005e010c03683e1151e056420f86f100b600bc00f842f041901b602d828b005e3bbc00f842f02e21ea4832406980b600f4145803500aa095434f809324d601cc08280fd01ba1f3a02dc05b23b601a402d82c9006a015412782530f3a4764079406980b60b2401a8055049e094c017818d07c21e8c185405b80b2016c4c2803500aa095401780430f523bbc08381b480b7015401a824f02d2016402a8035049e094c017813b1dde03cc29b897f006501663d492f100ab015402c804703a21ea407f405980aa00d44698ef107fa01646e3806909d6016a034c0430ce205dc376405b806a1a7c118800b00b24f3c03b89ab005e010c03682f9031e1ea40c3809f20c9016601a869f0462002c77888d300aa010c1ec81ed25e62f8cb1280dd02b50156017805502d61ebc3d4913a80ab00d434f805511a64ad439e82b280ab00bc021803900aa1e74404801f04261ebc16480f307c210e202ac0390f5e00bc01a869f031a3b8489d83e1082e01a416484012e0e055201cc0c101260a2a000c243000100be2cc802f0b0e00d401c80590432498c077869f00aa1af40b086750eb20c0202cc039006a56ec2cc86b90f5216440858587006a22c41ae812c807300d401c869f08aa166407e810527da161c9318300807300e42cc8055806a00bc1b9858724c6086411284010d3e1af4948879704820a0427880990f52035a01cc02f06e6166401a802f0b0e058410c8225008e1a7c35e929109e200040cb95f100b60594067851b020500be3d4949f006a01ec02a828b050a00e44d581790f52498c8a68fc30a6e00d41278001046a00bc272882500fe49e402c916880ff101402196a90f2e1fb202cc6d30dae380202ac285006a01ec1278235007226ac0bc869f0d5e4984935805500ee01cc0008059027603ac16b87a91f8645347fe802f010614dc412927903d213bc1fa407b807200d44d5869f1de24d2c118807700f601660bc8043020a03f406d93ed083e1bc48a1914b1f8241bc8b480590f22459a03dc53700bf006c218840d00be04ea02dc09d017900e61458039021a024c00f80ea807300d44d5869f24d601cc0a080fd093a037428d40358072016c03d8035007b0de49c34039807a016c03d803500fe00e438080c1056500e601c828b082e025e00f81c880ff016c03d8035007a09fc04a407b807200f402d816900f601fc01d809701464d543f282b2812f))) (q (ReplayFast.packedGroup 6 0x2dc10583af076a006c3cb963b02e102de3d783a7076a572a02ac021074e0ee40d881ad009a039c14e81af00320ef4025867703fe1a0402a81c10072029e0288021008e03ec026802f014e02ec6cd405580ae2b9a025c04d00a2242ca01927b0096482431f8055002601642a080b7004300842e740b7835a0e9c1dc80b71b1902ee8a682271f8502de14e9730816b3f8c10b91a0816301e402d82aa815f4bc4028817921ce09f40ce94ab211e05ec82b40ad85120732027c24d21ba46ac144804f0399029e0998172814b00740638088814744fc8a0821b2279027e04f904e81433e147c182331f0d02768a38211227d023e83f817b2081010602383511786239c04e83510de2017c016801b00721eb43d48173011e050c052800f00824ddc05180a0814b02743d4808f0f261eb4001803900360d44378805f005a05cc29581cd0012028c093919b231645cc2ad818921024ac482140a38a1a14aa050c4bf0212027e82482112085027602293648137049c8c740018442000204cc2070001025e0ea8000812b4e8c000404f809e0002049d2ab0001023e0cc8000811b0874000408981a60002043c1a70001020ea26800080f301e400040818292000203fd46d000101ee55b800080eb092c000407392ce0002037c74b000101b6524800080d7516c0004069a85e0002031d43100010186a87800080bf5324000405da542000202dc4cf00010166310800080af163400040558bce0002029c60b0001014628c8000809b145c00040498ff60002023c62d0001010e3138000807b17b4000403b8bd2000201cc597000100de3578257044e09ec89e4035822e00445e140338d860b1a017c0010b2600042bf800102e6145c09e8001005e05cc28b914705122c9a017c125000100b64038000805700ac0168fdb04663f82016c27b047e46da015d19f1f9e075c8cd40258b260002010c0010b2600b200dc57f000100560588142800f420484282112111000e2c580018036000454c8006800300840218025002a1054015802f000600cc00d87d7000e0f6400081790252057a017c0030066006c3eb813b002a000447b811d108500ae00a800300a600cc0dc819e803700540018007000205e429b802b1dde473c01781cf0036067c15c8152805f001c000817900563bbc1f280d90386364c2dc81ad2daa0054145898f009a04e2015c01b002a0acc00a8429051614dc0018007000205e402182cd028a012200ac003000e000400a898b0076007c29b96d50169009e3518023808e49b200ac0072a16007c0008179000601d40b8842f006e0aea001c00102f2000c013802f0046005420b8035003e10bc83540158046005439e80770e01008e001802b05650056003802301b200540a54035800600040bc828b003e05c2011c003005e009c0008179004608040798416805f009c0018007000205e4017804303e238b401a80b901b203ec09d8eef066207bc01240278f5a0d9c00180390515008e001800102f20632001c379008613ac8ed80030056001c013802302562f0c116803c808f01bc0fe4027a3b6010c27580030056001c01781f10472573a011c00701b2008c39891db004d008e1bc802323b600ac927803c8047005400383df005e07c444a8375283e008a01ec0010042051ca51836a806b000c00383df00860a7c24184c51771000e00380dd000648541d691dd0006001c0008179008600d4145880915b6047a01ac00102f2001c1ef826501ba000c90a83b303e200ac017803503760df400f80a504c25d049308272806b001c56d803a800700d4001800102f2001c1ef8265003e00e401e80f3013e195201ec003006a00e400f80152776077401e873d00ee06ca01ec00711de000c000817907be099402180250a02105c2178171003641ac75e83970d9e28d201cc01f0056001c000817901ca0aea01ac02b0566000e00a802b0006026c00380dd000205e401a931b087a03f428a931c806b37f400340038fae001c00183b3075a09dc1bc8333265e1ff44aa802680071f5c00380dd2e9e0f7c14d80030a7e00e4013c02b0e1e10dc015800106f2009c0ba8ec90079009e0238000802b00ac00383df000205e40068015003a06c413a80c9004e485400180350a7e08ac0b683790079011e04f9070807b10943c9831706d500e61ff82f5244d00d601a800704ea0f7c06482a10d9e48540d8801d002a00ac00081790086009413282b31f4e008420b816d0596007c9fa842f027603148354035800e09d41ef80c9171a0a840d8801d002a00ac000817900864cec01a82b31f4e00840b6801f085e1bfc8384035800e0f7c1bc841d06f200040bc8015003a001c1ef800d004e000c0d882750a7e05b401580c9242a010c1508bc3045e2e3499d803501d200bc1ff8437037a3ebc07c808d03a6060c8384035800e010c06880b6805707b401c8007806a001c023803d018600ac09d8043004a0daca9b8052807b00040bc87fd034900ae0158007800e006a01ac0070036030c021802b0276009401088a7124a24dc8f280ed0a9a1cc405d402b808602bc0124007806a001c00080c3078a14dc196802b02760dac010834f04da4afc028889e80571024015803b003e030c01a8007000205e402186d7004209b401e8051113e354416c835903121c0439e8a8f028e087c37892f52069) (q (ReplayFast.packedGroup 6 0x4b14006803b00f6072a002c039005e001400880250f5a0022002c0170026000400887af004a006c01c800306f20e0c0ce8005007e05440354005800a053c290800702f6002a00bc00100221ebc012801b027a050a00ac0010029004e00080110f5a1ebc012801b0006004c86e90df0466075c86784851f41004e00080110f5a1ebc01290dd21be086c86a40118002006400980250022050c9ed8017003a009400d8013002200e400b8143116207d4a3f802b067e4e32008c039003600940098521002200840038023054a007a010c021004700e401740218026009400d85210022060c090401d83ea06140c181fb056100663d480190039001e1268006803f002c0c48120803b00940044015804a0054009c001004a000c091803b00f60114a768013054e072a00cc02d0849001600c819b00ca15bc002400b8016027a00cd3db0285005e05081e104f6075c840401180220572002c001000a028c0fc82332291004600881f9046645f2009c001008a1122008d175043645c2007d27108ba18f409f400d8932281a005c00b043608cc820400ba09607e48224009807200bc00d8001027a00040274005800202748a74001800600e4028800b001e0004009804d000a06b401e805d00d2024cb33929b001203e412a80890196043c03680208013003c009809300ba017c028800b000203f400487af055d002691582b500de1c3a002c0510016003c0008009001a004c008814f2c0a0ca409a800500a2003c004800d009a110c00b84bb0165005e005800f010a013400980fd0d8e011c3cb801b0032021a008c051001e00240268443004e004400b80470259005e028800b001e1a6408d81de8023003c017800b009a004c008801701fa1b1c03880050086016402387af0f2e008402b801980ea48da00bc00f00a2002c0008085009a004c048800501190046028800b001e0004041869900120034026844300260044059811b053e038c4fb81b7008e409a008c7af0315003e023800f00a201340048443025a45b48a680f909ee3ff2007c00b0026123c24480fc8017011c8b08051009a0024221800b008200d400b400d809a4cec008808a8017002c0288047004e0a32005c00d008e003a004c009246a011c005800f0c7a014400c91bf237a194c0118037235e03e427b90008033002491a80470016003c31e805122d2194c00bc0230519003e8b0871522d9002e023800900261abc338867317da0254007800b001201340098bed0ce2011c3398095001e02ac37d92352872018403f8063005e053c057400f8ce2003602391688017013427f806704c602aa004c0090092025c00980530fe20e8400580510f2e01cc02d804d00d2007c01c83130f3600bc0068a071022062a006c05100520bca005c051193d0026023804323f60024078804d012e005c20280530f76190400980fd2b5a0ecc1d283b901521594294400980a24dc40098005001647ec3dd863f0c820134023809900f2006c3cd80390f2e0c4c017800d001e17142598019003a02940a68008801f19043dd8013000a01449b880990f3647ec01c8313005e1e5c00d804700f2002c043805d0013002403e817f0062407a004c02f009a0144004852b015a049c047400d807200bc00d8013009a03f40c586c7010d002e02987bb002601340288445001a002c94d8005001e010c2e7400f80a20134222800f0c82007c2944027802601440134023802601440114031a036084480c401980b2010c006800b09660014010401380b2010c02880190026191c018801b08b900c602380fb009601440e280190026191c31f804d01f600cc025805100620b0201bc09b235e464c13d8fd48063011c02580fb00a21af43d1808300721f4401780b5037d006600c8051008e006cbaa804b01f601440964019803217242e3804b01f6014401b80310ac6020201bc01b008e00e40178055003200dc08980770fa202c405380b5809a12ec02f852b0daa0642058c04d084a05c4197816f1252108c1ec973080ef17242e38076814f03ec02380550096029c02881be806f029c01c802f00a203ec0258257006e060483640a780320144040c45d24e2192400b80030a5101d603a8081269d026e05a8211044e3f4202ac019009a0144020809b00aa029ca4f8051009a010437883d908460feca1d803500f24a0c2e485c7005e006c04380b1015d029e00c8051009a010404d8055084a0f742be409b809a03ec33880390f5e00bc02b864f019a50ea02bc003003617242e3808725aa062a02ac05500be0044028804d006a1b3c00c851d009603ec05c84ff00361174018809b00ae00bc0c8852b039a085425487b50bc218149f481ab1735026e026803500a21174008943b052e0a643678529021e045404d83112b11026e02880fb009600c405c8bbb0072017c008804d005e0644004852b039a08545f38c4680ab014402680410032172437880552ac23894476810f0e56006c29440778a8624d202ac6cf00a2013401a973124da03ec0258031009602e402680510072006c001802f039a0024056852b0bb6049c52084a91e0a3c041514029805e01340288009015a14ac297809a8033008401486cf004200a41d3804d008e496c00c80d509750066001805500420e9c1dc81b1035a0134073829d035e006407d8039005e053425b80a700ee) (ReplayFast.packedGroup 0 0x1000a009400d8003001e0052000c005000200443d78003056e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37731 : (runProg 6 (evenMask 217) (s37731,get4 s37731 0) p37731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 34] [12] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h56 h64 h72 h79 h80 h88 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3302 124),(R Z7162 u64 64),(R u1 Z3 1)⟩,⟨Z928,(R (R Z4233 u15 15) u79 79),Z928,Z928⟩,⟨(R u93 Z1590 93),Z5192,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6170,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z161,Z3568,Z7354,Z161⟩,⟨Z1101,Z4470,Z1101,Z1101⟩,⟨Z1845,(R (R Z5278 u15 15) u79 79),Z1845,Z1845⟩,⟨(R u113 Z2557 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3762,(R (R Z7508 u24 24) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1349,(R (R Z4904 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u39 Z2031 39),Z5527,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u39 Z2801 39),Z6533,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z570,Z4102,Z7706,Z570⟩,⟨Z1456,Z5022,Z1456,Z1456⟩,⟨(R u108 Z2275 108),Z5842,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3042,Z6768,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3341,(R Z7197 u80 80),(R u65 Z30 65)⟩,⟨Z971,Z4278,Z971,Z971⟩,⟨(R Z1655 u80 80),(R (R Z5211 u15 15) u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2466 108),Z6212,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R u72 Z184 72),Z3617,(R (R (R Z7411 u24 24) u80 80) u88 88),(R u72 Z184 72)⟩,⟨(R Z1145 u88 88),Z4534,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1863,Z5318,Z1863,Z1863⟩,⟨(R u113 Z2612 113),Z6416,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z472,Z3842,Z7582,Z472⟩,⟨Z1380,(R (R Z4927 u15 15) u79 79),Z1380,Z1380⟩,⟨(R u109 Z2110 109),Z5597,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z6569,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u108 Z606 108),Z4146,(R Z7758 u64 64),(R u108 Z606 108)⟩,⟨(R u93 Z1484 93),(R (R Z5066 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z5976,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3091 124),(R (R Z6792 u64 64) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,Z7248,(R u65 Z63 65)⟩,⟨Z999,Z4336,Z999,Z999⟩,⟨Z1749,(R (R Z5233 u15 15) u79 79),Z1749,Z1749⟩,⟨(R u113 Z2508 113),Z6280,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3674,(R Z7438 u80 80),(R Z269 u8 8)⟩,⟨Z1200,Z4587,Z1200,Z1200⟩,⟨Z1940,Z5410,Z1940,Z1940⟩,⟨(R u113 Z2708 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z500,Z3878,(R (R Z7646 u24 24) u88 88),Z500⟩,⟨Z1411,Z4954,Z1411,Z1411⟩,⟨(R u108 Z2164 108),Z5653,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2970 u60 60),Z6614,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z715,Z4188,(R Z7845 u64 64),Z715⟩,⟨Z1500,Z5110,Z1500,Z1500⟩,⟨(R u109 Z2320 109),Z6020,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R (R Z6824 u24 24) u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,(R Z7301 u80 80),(R u1 Z100 1)⟩,⟨(R Z1037 u88 88),Z4423,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1814 u103 103),(R (R Z5253 u15 15) u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2525 49),(R Z6310 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z291,Z3716,(R Z7479 u80 80),Z291⟩,⟨Z1317,Z4652,Z1317,Z1317⟩,⟨Z1971,Z5463,Z1971,Z1971⟩,⟨Z2770,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z541,Z4064,(R (R (R Z7677 u24 24) u64 64) u88 88),Z541⟩,⟨Z1440,Z4982,Z1440,Z1440⟩,⟨(R Z2212 u44 44),Z5732,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3018,Z6696,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4208 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),Z5143,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2337 45),Z6078,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3234 u64 64),Z6872,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3314 u120 120),Z7178,(R u1 Z18 1)⟩,⟨Z932,(R (R Z4246 u15 15) u79 79),Z932,Z932⟩,⟨Z1606,(R (R Z5196 u15 15) u79 79),Z1606,Z1606⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6176 u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z165,Z3575,Z7371,Z165⟩,⟨(R Z1117 u24 24),Z4494,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1850,(R (R Z5284 u15 15) u79 79),Z1850,Z1850⟩,⟨(R u49 Z2576 49),Z6364,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3767,Z7516,(R u1 Z408 1)⟩,⟨Z1354,Z4910,Z1354,Z1354⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5550,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6537,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z577,Z4119,(R Z7729 u64 64),Z577⟩,⟨Z1460,Z5037,Z1460,Z1460⟩,⟨(R u108 Z2279 108),Z5879,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 Z3079 124),Z6775,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨Z35,Z3359,(R (R Z7203 u24 24) u88 88),Z35⟩,⟨Z982,Z4294,Z982,Z982⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5216 u15 15) u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 Z2473 108),(R Z6232 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3632,(R (R (R Z7423 u24 24) u80 80) u88 88),(R u1 Z195 1)⟩,⟨Z1167,Z4552,Z1167,Z1167⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5340,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2616 113),Z6432,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z478,Z3854,Z7624,Z478⟩,⟨Z1388,(R (R Z4932 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2133,Z5606,Z2133,Z2133⟩,⟨(R u113 Z2921 113),Z6578,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z618,Z4151,Z7774,Z618⟩,⟨(R u93 Z1488 93),(R (R Z5072 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),Z5988,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6800,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3455,Z7257,(R u65 Z67 65)⟩,⟨Z1009,Z4352,Z1009,Z1009⟩,⟨Z1762,(R (R Z5237 u15 15) u79 79),Z1762,Z1762⟩,⟨(R u113 Z2512 113),Z6288,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3680,(R Z7445 u80 80),(R u72 Z276 72)⟩,⟨(R u93 Z1281 93),Z4596,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1947,Z5432,Z1947,Z1947⟩,⟨(R u113 Z2720 113),(R (R Z6470 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z504,Z3882,(R (R Z7654 u24 24) u88 88),Z504⟩,⟨Z1415,Z4960,Z1415,Z1415⟩,⟨(R u108 Z2175 108),Z5658,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z2976 124),Z6622,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4194 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1504 29),Z5122,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),Z6030,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3182 u64 64),Z6833,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3530,(R (R Z7320 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R Z1041 u88 88),Z4432,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1819,(R (R Z5259 u15 15) u79 79),Z1819,Z1819⟩,⟨(R u49 Z2529 49),(R Z6316 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3722,(R (R Z7487 u64 64) u80 80),Z300⟩,⟨Z1327,Z4666,Z1327,Z1327⟩,⟨Z1975,Z5480,Z1975,Z1975⟩,⟨Z2780,Z6497,Z2780,Z2780⟩⟩,⟨⟨Z554,Z4075,(R (R (R Z7681 u24 24) u64 64) u88 88),Z554⟩,⟨Z1444,Z4991,Z1444,Z1444⟩,⟨(R u108 Z2220 108),Z5741,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3023 u60 60),(R Z6708 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z904,(R (R Z4212 u15 15) u79 79),Z904,Z904⟩,⟨(R u93 Z1536 93),Z5150,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2357 109),(R Z6110 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3246,Z6878,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R Z7188 u80 80),(R u65 Z22 65)⟩,⟨Z941,(R (R Z4251 u15 15) u79 79),Z941,Z941⟩,⟨(R Z1629 u64 64),(R (R Z5201 u15 15) u79 79),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2435,(R (R Z6188 u24 24) u88 88),Z2435,Z2435⟩⟩,⟨⟨(R u72 Z173 72),Z3589,(R Z7398 u80 80),(R u72 Z173 72)⟩,⟨Z1128,Z4516,Z1128,Z1128⟩,⟨(R u108 Z1855 108),(R (R Z5297 u15 15) u79 79),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2588 49),Z6392,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3794,(R Z7563 u64 64),(R u65 Z446 65)⟩,⟨Z1358,Z4916,Z1358,Z1358⟩,⟨(R u56 Z2044 56),Z5579,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6548,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4124 u15 15) u79 79),Z7739,(R Z591 u44 44)⟩,⟨(R u29 Z1471 29),(R (R Z5057 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z5942,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z3083 124),(R Z6780 u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3376,(R (R Z7229 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z986,Z4320,Z986,Z986⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5222 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z6246 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R (R (R Z7428 u24 24) u80 80) u88 88),(R u65 Z227 65)⟩,⟨(R Z1173 u24 24),Z4564,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1917 109),Z5354,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2634 56),Z6442,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z488,Z3861,(R (R Z7637 u24 24) u88 88),Z488⟩,⟨Z1393,Z4939,Z1393,Z1393⟩,⟨Z2146,Z5623,Z2146,Z2146⟩,⟨(R u113 Z2934 113),Z6592,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4162,(R Z7790 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),Z5083,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),Z5993,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3100 124),Z6807,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,Z7267,(R u65 Z71 65)⟩,⟨Z1023,Z4368,Z1023,Z1023⟩,⟨(R u39 Z1771 39),(R (R Z5242 u15 15) u79 79),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2516 113),(R Z6296 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z283,Z3686,(R Z7453 u80 80),Z283⟩,⟨(R u93 Z1293 93),Z4603,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1951,Z5438,Z1951,Z1951⟩,⟨(R u56 Z2736 56),(R (R Z6476 u24 24) u88 88),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z509,Z3886,(R (R Z7662 u24 24) u88 88),Z509⟩,⟨Z1421,Z4970,Z1421,Z1421⟩,⟨Z2182,Z5696,Z2182,Z2182⟩,⟨(R u124 Z2985 124),Z6660,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z793,(R (R Z4199 u15 15) u79 79),Z793,Z793⟩,⟨(R u29 Z1508 29),Z5129,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,(R Z6042 u80 80),Z2329,Z2329⟩,⟨Z3205,(R Z6847 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3536,(R (R Z7339 u24 24) u88 88),(R u65 Z125 65)⟩,⟨(R u29 Z1056 29),Z4442,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1825,(R (R Z5266 u15 15) u79 79),Z1825,Z1825⟩,⟨(R u113 Z2549 113),(R Z6328 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3738,Z7495,(R u72 Z332 72)⟩,⟨Z1332,Z4672,Z1332,Z1332⟩,⟨(R u39 Z1987 39),Z5497,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2784 u120 120),Z6510,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z561 u79 79),Z4083,Z7688,(R Z561 u79 79)⟩,⟨(R u124 Z1448 124),Z5005,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u108 Z2225 108),Z5752,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3029 124),Z6754,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z920,(R (R Z4218 u15 15) u79 79),Z920,Z920⟩,⟨(R u29 Z1555 29),Z5163,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),(R (R Z6124 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3261,(R (R Z6947 u24 24) u88 88),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R Z7192 u80 80),(R u65 Z26 65)⟩,⟨Z967,Z4262,Z967,Z967⟩,⟨Z1639,(R (R Z5207 u15 15) u79 79),Z1639,Z1639⟩,⟨(R (R Z2458 u44 44) u64 64),Z6198,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨(R u72 Z179 72),Z3596,(R Z7406 u80 80),(R u72 Z179 72)⟩,⟨Z1141,Z4527,Z1141,Z1141⟩,⟨(R u108 Z1859 108),(R (R Z5305 u15 15) u79 79),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2602 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z459,Z3827,(R (R Z7573 u24 24) u88 88),Z459⟩,⟨Z1369,(R (R Z4923 u15 15) u79 79),Z1369,Z1369⟩,⟨(R u72 Z2074 72),Z5591,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u56 Z2846 56),Z6562,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z599,Z4138,Z7744,Z599⟩,⟨(R u29 Z1475 29),(R (R Z5061 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z5964,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 Z3087 124),(R Z6784 u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3428,(R (R (R Z7237 u24 24) u64 64) u88 88),(R u1 Z43 1)⟩,⟨Z992,Z4328,Z992,Z992⟩,⟨Z1712,(R (R Z5226 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u49 Z2502 49),Z6258,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z247,Z3651,(R (R (R Z7432 u24 24) u80 80) u88 88),Z247⟩,⟨(R Z1196 u88 88),Z4570,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1931,Z5385,Z1931,Z1931⟩,⟨(R u124 Z2669 124),(R (R Z6450 u24 24) u88 88),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z496,Z3874,(R (R Z7641 u24 24) u88 88),Z496⟩,⟨Z1407,Z4947,Z1407,Z1407⟩,⟨(R Z2159 u44 44),Z5638,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2953,(R Z6598 u64 64),Z2953,Z2953⟩⟩,⟨⟨Z693,Z4170,(R Z7807 u64 64),Z693⟩,⟨(R u93 Z1496 93),Z5097,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),Z6006,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6819 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,(R (R (R Z7295 u24 24) u80 80) u88 88),(R u1 Z90 1)⟩,⟨Z1030,Z4402,Z1030,Z1030⟩,⟨Z1789,(R (R Z5248 u15 15) u79 79),Z1789,Z1789⟩,⟨(R u113 Z2521 113),(R (R (R Z6303 u24 24) u80 80) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3710,(R Z7463 u80 80),(R u72 Z287 72)⟩,⟨Z1309,Z4616,Z1309,Z1309⟩,⟨Z1962,Z5452,Z1962,Z1962⟩,⟨(R u56 Z2750 56),(R (R Z6484 u24 24) u88 88),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z522,(R (R Z4055 u15 15) u79 79),(R (R (R Z7666 u24 24) u64 64) u88 88),Z522⟩,⟨Z1430,Z4978,Z1430,Z1430⟩,⟨Z2204,Z5718,Z2204,Z2204⟩,⟨Z2991,(R Z6672 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4203 u15 15) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),Z5137,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2333 45),(R (R Z6056 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3209,Z6859,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3543,Z7345,(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),Z4450,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R (R Z5271 u15 15) u79 79),Z1834,Z1834⟩,⟨(R u113 Z2553 113),(R Z6344 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z386 72),Z3758,(R (R Z7503 u24 24) u88 88),(R u72 Z386 72)⟩,⟨Z1342,Z4692,Z1342,Z1342⟩,⟨(R u39 Z1998 39),Z5508,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 (R u39 Z2793 39) 56),Z6524,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z565,Z4088,(R Z7696 u64 64),Z565⟩,⟨(R u124 Z1452 124),Z5011,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5806,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3034 124),Z6760,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z924,(R (R Z4227 u15 15) u79 79),Z924,Z924⟩,⟨(R u29 Z1568 29),Z5181,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2365 109),Z6138,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3294,(R (R (R Z7070 u24 24) u80 80) u88 88),Z3294,Z3294⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3303 124),(R Z7173 u80 80),(R u1 Z5 1)⟩,⟨Z929,(R (R Z4234 u15 15) u79 79),Z929,Z929⟩,⟨(R u93 Z1592 93),(R (R Z5193 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2385 45),Z6172,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z162 u8 8),Z3569,Z7356,(R Z162 u8 8)⟩,⟨Z1102,Z4472,Z1102,Z1102⟩,⟨(R u108 Z1846 108),(R (R Z5279 u15 15) u79 79),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2558 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3763,(R (R Z7509 u24 24) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1350,Z4906,Z1350,Z1350⟩,⟨(R u39 Z2032 39),Z5531,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2807 39),Z6534,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z571,Z4104,Z7707,Z571⟩,⟨(R u124 Z1457 124),Z5023,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5845,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3043,Z6769,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R Z7198 u80 80),(R u65 Z31 65)⟩,⟨Z972,Z4286,Z972,Z972⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5212 u15 15) u79 79),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u108 Z2467 108),Z6224,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u72 Z185 72),Z3618,(R Z7412 u80 80),(R u72 Z185 72)⟩,⟨Z1146,Z4546,Z1146,Z1146⟩,⟨(R u108 Z1864 108),Z5322,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2613 113),Z6420,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z475,Z3847,(R Z7587 u64 64),Z475⟩,⟨Z1381,(R (R Z4928 u15 15) u79 79),Z1381,Z1381⟩,⟨(R u109 Z2115 109),Z5599,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z6570,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u108 Z607 108),Z4147,(R Z7762 u64 64),(R u108 Z607 108)⟩,⟨(R u93 Z1485 93),(R (R Z5067 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2300 45),Z5980,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6793,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3451,Z7249,(R u65 Z64 65)⟩,⟨Z1003,Z4342,Z1003,Z1003⟩,⟨Z1759,(R (R Z5234 u15 15) u79 79),Z1759,Z1759⟩,⟨(R u113 Z2509 113),Z6282,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3675,(R Z7440 u80 80),(R Z270 u8 8)⟩,⟨Z1254,Z4588,Z1254,Z1254⟩,⟨Z1943,Z5411,Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z501,Z3879,(R (R Z7647 u24 24) u88 88),Z501⟩,⟨Z1412,Z4955,Z1412,Z1412⟩,⟨(R u108 Z2165 108),Z5654,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2972 u60 60),Z6616,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4190 u15 15) u79 79),(R Z7847 u64 64),(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),Z5117,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z6024,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3179 u64 64),(R (R (R Z6828 u24 24) u64 64) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R Z7303 u80 80),(R u1 Z102 1)⟩,⟨(R Z1038 u88 88),Z4426,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1815,(R (R Z5256 u15 15) u79 79),Z1815,Z1815⟩,⟨(R u49 Z2526 49),(R Z6312 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,Z3718,(R Z7480 u80 80),Z292⟩,⟨Z1321,Z4654,Z1321,Z1321⟩,⟨Z1972,Z5475,Z1972,Z1972⟩,⟨Z2777,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z542,Z4070,(R (R Z7678 u24 24) u88 88),Z542⟩,⟨Z1441,Z4986,Z1441,Z1441⟩,⟨(R u108 Z2217 108),Z5733,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3020 u60 60),(R Z6700 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4209 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),Z5146,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),Z6080,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3235 u64 64),(R Z6873 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,Z7179,(R u65 Z19 65)⟩,⟨Z933,(R (R Z4247 u15 15) u79 79),Z933,Z933⟩,⟨Z1618,(R (R Z5197 u15 15) u79 79),Z1618,Z1618⟩,⟨(R u109 Z2411 109),Z6180,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3577,(R Z7387 u64 64),(R Z166 u8 8)⟩,⟨(R Z1118 u24 24),Z4506,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1851,(R (R Z5292 u15 15) u79 79),Z1851,Z1851⟩,⟨(R u49 Z2577 49),Z6366,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3773,Z7552,(R u65 Z434 65)⟩,⟨Z1355,Z4911,Z1355,Z1355⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5554,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R Z2835 u120 120),Z6538,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z579,Z4120,Z7733,Z579⟩,⟨(R u29 Z1468 29),Z5041,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5886,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3080 124),Z6777,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,Z7212,(R u1 Z36 1)⟩,⟨Z983,Z4306,Z983,Z983⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5217 u15 15) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2475,(R Z6234 u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u1 Z201 1),Z3633,(R (R (R Z7424 u24 24) u80 80) u88 88),(R u1 Z201 1)⟩,⟨(R Z1170 u24 24),Z4556,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5345,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2617 113),Z6434,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z482,Z3855,(R Z7629 u64 64),Z482⟩,⟨Z1390,(R (R Z4935 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2136,Z5607,Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z6580,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4152,(R Z7775 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),Z5075,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2305 45),Z5989,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3096 124),Z6801,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,Z7259,(R u65 Z68 65)⟩,⟨Z1017,Z4362,Z1017,Z1017⟩,⟨Z1763,(R (R Z5238 u15 15) u79 79),Z1763,Z1763⟩,⟨(R u113 Z2513 113),(R Z6289 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3682,(R Z7447 u80 80),(R u72 Z277 72)⟩,⟨(R u93 Z1286 93),Z4598,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1948,Z5434,Z1948,Z1948⟩,⟨(R u113 Z2726 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z506,Z3883,(R (R Z7655 u24 24) u88 88),Z506⟩,⟨Z1416,Z4961,Z1416,Z1416⟩,⟨(R u108 Z2176 108),Z5673,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2979,Z6624,Z2979,Z2979⟩⟩,⟨⟨Z722,(R (R Z4195 u15 15) u79 79),Z722,Z722⟩,⟨(R u29 Z1505 29),Z5125,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z6034,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3183,Z6835,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,(R (R Z7332 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1042,Z4434,Z1042,Z1042⟩,⟨Z1821,(R (R Z5261 u15 15) u79 79),Z1821,Z1821⟩,⟨(R u49 Z2530 49),(R Z6318 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u39 Z319 39),Z3733,(R (R Z7488 u64 64) u80 80),(R u39 Z319 39)⟩,⟨Z1328,Z4668,Z1328,Z1328⟩,⟨Z1976,Z5488,Z1976,Z1976⟩,⟨(R Z2781 u120 120),Z6498,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z558,Z4078,(R (R Z7683 u24 24) u88 88),Z558⟩,⟨Z1445,Z4997,Z1445,Z1445⟩,⟨(R u108 Z2222 108),Z5742,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R Z3024 u60 60),Z6748,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z905,(R (R Z4214 u15 15) u79 79),Z905,Z905⟩,⟨Z1552,Z5158,Z1552,Z1552⟩,⟨(R u109 Z2358 109),(R Z6112 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3258,(R Z6880 u64 64),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R Z7189 u80 80),(R u65 Z23 65)⟩,⟨Z959,(R (R Z4252 u15 15) u79 79),Z959,Z959⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z5202 u15 15) u79 79),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨Z2444,Z6192,Z2444,Z2444⟩⟩,⟨⟨(R u72 Z174 72),Z3591,(R (R (R Z7399 u24 24) u80 80) u88 88),(R u72 Z174 72)⟩,⟨Z1131,Z4519,Z1131,Z1131⟩,⟨Z1856,(R (R Z5298 u15 15) u79 79),Z1856,Z1856⟩,⟨(R u49 Z2589 49),Z6396,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3799,(R (R Z7567 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1359,Z4919,Z1359,Z1359⟩,⟨(R u56 Z2047 56),Z5580,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2839 u103 103),Z6552,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z593,Z4126,(R Z7740 u64 64),Z593⟩,⟨(R u29 Z1472 29),(R (R Z5058 u15 15) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5947,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R (R Z6781 u24 24) u80 80) u88 88),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3382,(R (R Z7232 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z988,Z4322,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5223 u15 15) u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2493 49),(R (R Z6248 u24 24) u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R (R (R Z7429 u24 24) u80 80) u88 88),(R u65 Z233 65)⟩,⟨Z1187,Z4566,Z1187,Z1187⟩,⟨(R Z1920 u103 103),Z5356,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2647 56),Z6444,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z489,Z3866,(R (R Z7638 u24 24) u88 88),Z489⟩,⟨Z1394,Z4941,Z1394,Z1394⟩,⟨Z2156,Z5632,Z2156,Z2156⟩,⟨Z2942,Z6594,Z2942,Z2942⟩⟩,⟨⟨Z671,Z4164,Z7803,Z671⟩,⟨(R u93 Z1493 93),Z5087,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z5994,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3105,Z6812,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z87,Z3491,Z7278,Z87⟩,⟨Z1024,Z4370,Z1024,Z1024⟩,⟨(R u39 Z1782 39),(R (R Z5245 u15 15) u79 79),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2517 113),(R Z6300 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3688,(R Z7455 u80 80),(R u72 Z284 72)⟩,⟨(R u93 Z1299 93),Z4604,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1954,Z5441,Z1954,Z1954⟩,⟨(R u56 Z2745 56),(R (R Z6478 u24 24) u88 88),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z510,Z4050,(R (R Z7663 u24 24) u88 88),Z510⟩,⟨Z1424,Z4972,Z1424,Z1424⟩,⟨Z2187,Z5697,Z2187,Z2187⟩,⟨(R u124 Z2987 124),Z6666,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z796,(R (R Z4200 u15 15) u79 79),Z796,Z796⟩,⟨(R u29 Z1509 29),Z5132,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6046,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3206,Z6848,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3538,(R (R Z7341 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),Z4444,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,(R (R Z5267 u15 15) u79 79),Z1828,Z1828⟩,⟨(R u113 Z2550 113),(R Z6332 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3739,Z7496,(R (R Z352 u79 79) u103 103)⟩,⟨Z1333,Z4676,Z1333,Z1333⟩,⟨(R u39 Z1990 39),Z5498,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2785,Z6516,Z2785,Z2785⟩⟩,⟨⟨Z562,Z4084,Z7689,Z562⟩,⟨(R u124 Z1449 124),Z5006,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2241,Z5796,Z2241,Z2241⟩,⟨(R u124 Z3030 124),Z6755,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z921,(R (R Z4219 u15 15) u79 79),Z921,Z921⟩,⟨(R u29 Z1557 29),Z5172,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2362 109),Z6126,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3263,(R (R Z6973 u24 24) u88 88),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3335,(R Z7193 u80 80),(R u65 Z27 65)⟩,⟨Z968,Z4266,Z968,Z968⟩,⟨Z1645,(R (R Z5208 u15 15) u79 79),Z1645,Z1645⟩,⟨(R Z2459 u64 64),Z6200,(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨(R u72 Z180 72),Z3613,(R Z7407 u80 80),(R u72 Z180 72)⟩,⟨(R Z1142 u88 88),Z4528,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1860,(R (R Z5306 u15 15) u79 79),Z1860,Z1860⟩,⟨(R u113 Z2603 113),Z6408,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z465,Z3829,(R (R Z7575 u24 24) u88 88),Z465⟩,⟨Z1370,(R (R Z4924 u15 15) u79 79),Z1370,Z1370⟩,⟨(R (R Z2077 u103 103) u120 120),Z5592,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u56 Z2852 56),Z6564,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u108 Z600 108),Z4140,Z7746,(R u108 Z600 108)⟩,⟨(R u29 Z1476 29),(R (R Z5062 u15 15) u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 Z2290 108),Z5966,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z6785 u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3430,Z7238,(R u1 Z44 1)⟩,⟨Z993,Z4330,Z993,Z993⟩,⟨Z1723,(R (R Z5228 u15 15) u79 79),Z1723,Z1723⟩,⟨(R u49 Z2505 49),Z6260,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z255,Z3656,(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),Z255⟩,⟨(R Z1197 u88 88),Z4582,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1934,Z5388,Z1934,Z1934⟩,⟨(R u124 Z2674 124),(R (R Z6452 u24 24) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z497,Z3875,(R (R (R Z7642 u24 24) u64 64) u88 88),Z497⟩,⟨Z1408,Z4950,Z1408,Z1408⟩,⟨(R Z2160 u44 44),Z5642,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2965,(R Z6600 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z694,Z4182,(R Z7811 u64 64),Z694⟩,⟨(R u93 Z1497 93),Z5100,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),Z6008,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6820 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R Z7296 u80 80),(R u1 Z91 1)⟩,⟨Z1031,Z4418,Z1031,Z1031⟩,⟨Z1811,(R (R Z5249 u15 15) u79 79),Z1811,Z1811⟩,⟨Z2522,(R (R (R Z6304 u24 24) u80 80) u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z288 72),Z3712,(R Z7464 u80 80),(R u72 Z288 72)⟩,⟨Z1310,Z4620,Z1310,Z1310⟩,⟨Z1963,Z5457,Z1963,Z1963⟩,⟨Z2754,(R (R Z6486 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z528,(R (R Z4056 u15 15) u79 79),(R (R Z7673 u24 24) u88 88),Z528⟩,⟨(R Z1435 u60 60),Z4979,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2209,Z5719,Z2209,Z2209⟩,⟨Z2997,Z6680,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4204 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1529 93),Z5139,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2334 45),Z6062,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,Z6861,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,Z7349,(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),Z4451,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,(R (R Z5272 u15 15) u79 79),Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R (R Z6346 u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z392 72),Z3759,(R (R Z7504 u24 24) u88 88),(R u72 Z392 72)⟩,⟨Z1344,Z4702,Z1344,Z1344⟩,⟨(R u39 Z2001 39),Z5515,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6528,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z566,Z4094,Z7697,Z566⟩,⟨Z1453,Z5012,Z1453,Z1453⟩,⟨(R u108 Z2272 108),Z5809,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 Z3035 124),Z6761,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z925,(R (R Z4228 u15 15) u79 79),Z925,Z925⟩,⟨(R u93 Z1580 93),Z5182,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2381,Z6140,Z2381,Z2381⟩,⟨(R u124 Z3296 124),(R (R Z7083 u24 24) u88 88),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3306,(R (R Z7176 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z930,(R (R Z4235 u15 15) u79 79),Z930,Z930⟩,⟨(R u93 Z1594 93),(R (R Z5194 u15 15) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6173 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3570,Z7362,(R Z163 u8 8)⟩,⟨Z1114,Z4476,Z1114,Z1114⟩,⟨Z1848,(R (R Z5280 u15 15) u79 79),Z1848,Z1848⟩,⟨Z2574,Z6360,Z2574,Z2574⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3764,(R (R Z7510 u24 24) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1351,Z4907,Z1351,Z1351⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5535,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2828,Z6535,Z2828,Z2828⟩⟩,⟨⟨Z573,Z4114,(R Z7711 u64 64),Z573⟩,⟨(R u124 Z1458 124),Z5027,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u108 Z2277 108),Z5846,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3044,Z6771,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,(R Z7199 u80 80),(R u65 Z32 65)⟩,⟨Z979,Z4288,Z979,Z979⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5213 u15 15) u79 79),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2469,Z6228,Z2469,Z2469⟩⟩,⟨⟨(R u72 Z186 72),Z3619,(R Z7417 u80 80),(R u72 Z186 72)⟩,⟨(R Z1147 u88 88),Z4547,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1867,Z5325,Z1867,Z1867⟩,⟨(R u113 Z2614 113),Z6426,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z476,Z3849,Z7588,Z476⟩,⟨Z1382,(R (R Z4930 u15 15) u79 79),Z1382,Z1382⟩,⟨(R u109 Z2121 109),Z5602,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),Z6572,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u108 Z611 108),Z4148,Z7770,(R u108 Z611 108)⟩,⟨(R u93 Z1486 93),(R (R Z5068 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2301 45),(R (R Z5982 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3093 124),(R (R Z6794 u24 24) u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,Z7251,(R u65 Z65 65)⟩,⟨Z1004,Z4346,Z1004,Z1004⟩,⟨Z1760,(R (R Z5235 u15 15) u79 79),Z1760,Z1760⟩,⟨(R u113 Z2510 113),Z6284,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3677,(R (R Z7443 u64 64) u80 80),(R Z273 u8 8)⟩,⟨(R u29 Z1255 29),Z4594,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1945,Z5426,Z1945,Z1945⟩,⟨(R u113 Z2714 113),(R (R Z6462 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z502,Z3880,(R (R (R Z7651 u24 24) u64 64) u88 88),Z502⟩,⟨Z1413,Z4957,Z1413,Z1413⟩,⟨(R u108 Z2166 108),Z5656,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z2973 124),Z6618,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4192 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),Z5118,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),(R Z6026 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3180 u64 64),Z6829,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3527,(R (R Z7306 u64 64) u80 80),(R u1 Z103 1)⟩,⟨Z1039,Z4427,Z1039,Z1039⟩,⟨(R Z1817 u103 103),(R (R Z5257 u15 15) u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2527 49),(R Z6313 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z293,Z3719,(R (R Z7482 u64 64) u80 80),Z293⟩,⟨Z1322,Z4655,Z1322,Z1322⟩,⟨Z1973,Z5476,Z1973,Z1973⟩,⟨Z2778,Z6494,Z2778,Z2778⟩⟩,⟨⟨Z546,Z4072,(R (R Z7679 u24 24) u88 88),Z546⟩,⟨Z1442,Z4989,Z1442,Z1442⟩,⟨(R u108 Z2218 108),Z5736,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3021 u60 60),Z6704,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z883,(R (R Z4210 u15 15) u79 79),Z883,Z883⟩,⟨(R u93 Z1534 93),Z5147,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2339 45),Z6094,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3237,Z6875,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,Z7180,(R u65 Z20 65)⟩,⟨Z934,(R (R Z4248 u15 15) u79 79),Z934,Z934⟩,⟨(R Z1627 u24 24),(R (R Z5198 u15 15) u79 79),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2420 109),Z6184,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3581,(R Z7391 u64 64),(R Z167 u8 8)⟩,⟨(R Z1119 u24 24),Z4507,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z1853 108),(R (R Z5293 u15 15) u79 79),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2578 49),Z6368,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3774,Z7558,(R u65 Z440 65)⟩,⟨Z1356,Z4912,Z1356,Z1356⟩,⟨Z2041,Z5575,Z2041,Z2041⟩,⟨(R (R Z2836 u103 103) u120 120),Z6540,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z582,(R (R Z4122 u15 15) u79 79),Z7735,Z582⟩,⟨(R u29 Z1469 29),Z5046,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2281 108),(R (R Z5907 u24 24) u88 88),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z6778 u64 64),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3373,(R (R Z7215 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z984,Z4318,Z984,Z984⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5220 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 Z2478 108),Z6242,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R (R (R Z7425 u24 24) u80 80) u88 88),(R u65 Z221 65)⟩,⟨(R Z1171 u24 24),Z4562,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1905 109),Z5347,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,Z6436,Z2626,Z2626⟩⟩,⟨⟨Z485,Z3856,(R (R Z7634 u24 24) u88 88),Z485⟩,⟨Z1391,(R (R Z4936 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2144,Z5610,Z2144,Z2144⟩,⟨(R u113 Z2928 113),Z6586,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4155,Z7785,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z5079,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z5990,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6802,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3458,Z7260,(R u65 Z69 65)⟩,⟨Z1018,Z4364,Z1018,Z1018⟩,⟨Z1765,(R (R Z5240 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u113 Z2514 113),(R Z6290 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z281,Z3683,(R Z7448 u80 80),Z281⟩,⟨(R u93 Z1287 93),Z4599,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1949,Z5436,Z1949,Z1949⟩,⟨Z2731,(R (R Z6473 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z507,Z3884,(R (R (R Z7659 u24 24) u64 64) u88 88),Z507⟩,⟨Z1418,Z4964,Z1418,Z1418⟩,⟨(R u108 Z2177 108),Z5675,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z2983 124),(R Z6628 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z789,(R (R Z4196 u15 15) u79 79),Z789,Z789⟩,⟨(R u29 Z1506 29),Z5126,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6036,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3195,Z6840,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3533,(R (R Z7337 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),Z4435,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,(R (R Z5262 u15 15) u79 79),Z1822,Z1822⟩,⟨(R u49 Z2531 49),(R Z6320 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z3735,(R (R Z7489 u24 24) u88 88),(R (R Z321 u8 8) u15 15)⟩,⟨Z1329,Z4670,Z1329,Z1329⟩,⟨(R u39 Z1983 39),Z5489,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2782 u120 120),Z6500,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z559 u79 79),Z4080,(R (R (R Z7684 u24 24) u64 64) u88 88),(R Z559 u79 79)⟩,⟨(R u124 Z1446 124),Z5000,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2223 108),Z5745,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3026 124),(R Z6749 u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z906,(R (R Z4215 u15 15) u79 79),Z906,Z906⟩,⟨Z1553,Z5159,Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z6120,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3259,(R (R (R Z6934 u24 24) u80 80) u88 88),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,(R (R (R Z7190 u24 24) u80 80) u88 88),(R u65 Z24 65)⟩,⟨Z960,Z4254,Z960,Z960⟩,⟨(R (R Z1631 u24 24) u64 64),(R (R Z5203 u15 15) u79 79),(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6194,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z175,Z3594,(R Z7400 u80 80),Z175⟩,⟨Z1139,Z4520,Z1139,Z1139⟩,⟨Z1857,(R (R Z5301 u15 15) u79 79),Z1857,Z1857⟩,⟨(R u49 Z2590 49),(R Z6400 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3823,(R (R Z7570 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1360,(R (R Z4921 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u72 Z2069 72),Z5587,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u56 Z2841 56),Z6554,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z594,Z4130,Z7742,Z594⟩,⟨(R u29 Z1473 29),(R (R Z5059 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2286 108),Z5960,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u124 Z3085 124),(R Z6782 u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,(R (R Z7233 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z989,Z4323,Z989,Z989⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5224 u15 15) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2496 49),Z6250,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3642,(R (R (R Z7430 u24 24) u80 80) u88 88),(R u65 Z239 65)⟩,⟨Z1193,Z4567,Z1193,Z1193⟩,⟨Z1924,Z5358,Z1924,Z1924⟩,⟨(R Z2652 u60 60),(R Z6446 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z491,Z3868,(R (R Z7639 u24 24) u88 88),Z491⟩,⟨Z1395,Z4942,Z1395,Z1395⟩,⟨(R Z2157 u44 44),Z5633,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2946,Z6596,Z2946,Z2946⟩⟩,⟨⟨Z682,Z4167,Z7804,Z682⟩,⟨(R u93 Z1494 93),Z5090,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z5996,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6813,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3493,(R Z7282 u64 64),Z88⟩,⟨Z1025,Z4374,Z1025,Z1025⟩,⟨(R u39 Z1783 39),(R (R Z5246 u15 15) u79 79),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2518 113),(R (R (R Z6301 u24 24) u80 80) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3707,(R (R Z7460 u64 64) u80 80),(R u72 Z285 72)⟩,⟨Z1304,Z4614,Z1304,Z1304⟩,⟨Z1960,Z5443,Z1960,Z1960⟩,⟨(R u56 Z2748 56),(R (R Z6480 u24 24) u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z511,Z4052,(R (R Z7664 u24 24) u88 88),Z511⟩,⟨Z1425,Z4974,Z1425,Z1425⟩,⟨Z2189,Z5700,Z2189,Z2189⟩,⟨(R u124 Z2988 124),Z6668,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4201 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1510 29),Z5133,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),Z6050,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3207,(R Z6855 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,(R (R (R Z7342 u24 24) u64 64) u88 88),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),Z4446,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,(R (R Z5268 u15 15) u79 79),Z1830,Z1830⟩,⟨(R u113 Z2551 113),(R Z6336 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3741,(R (R Z7501 u24 24) u88 88),(R u72 Z380 72)⟩,⟨Z1335,Z4687,Z1335,Z1335⟩,⟨(R u39 Z1995 39),Z5501,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R Z2786 u120 120),Z6518,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z563 u79 79),Z4086,Z7691,(R Z563 u79 79)⟩,⟨Z1450,Z5007,Z1450,Z1450⟩,⟨(R u108 Z2269 108),Z5800,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3031 124),Z6756,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z922,(R (R Z4220 u15 15) u79 79),Z922,Z922⟩,⟨(R u29 Z1564 29),Z5173,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z6134,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3291 124),Z7010,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3337,(R Z7194 u80 80),(R u65 Z28 65)⟩,⟨Z969,Z4270,Z969,Z969⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5209 u15 15) u79 79),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2460 u44 44) u64 64),Z6204,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z181,Z3614,(R Z7408 u80 80),Z181⟩,⟨(R Z1143 u88 88),Z4530,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u108 Z1861 108),(R (R Z5312 u15 15) u79 79),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2604 113),Z6412,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z466,Z3830,(R (R Z7576 u24 24) u88 88),Z466⟩,⟨Z1374,(R (R Z4925 u15 15) u79 79),Z1374,Z1374⟩,⟨Z2083,Z5593,Z2083,Z2083⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z6566 u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u108 Z601 108),Z4143,(R Z7747 u64 64),(R u108 Z601 108)⟩,⟨(R u29 Z1477 29),(R (R Z5063 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z5968,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3089 124),(R Z6787 u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,Z7239,(R u1 Z45 1)⟩,⟨Z997,Z4332,Z997,Z997⟩,⟨Z1735,(R (R Z5229 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z6270,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z264,Z3671,(R Z7434 u80 80),Z264⟩,⟨(R Z1198 u88 88),Z4583,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1936,Z5403,Z1936,Z1936⟩,⟨(R Z2677 u120 120),(R (R Z6454 u24 24) u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z498,Z3876,(R (R Z7643 u24 24) u88 88),Z498⟩,⟨Z1409,Z4952,Z1409,Z1409⟩,⟨Z2161,Z5645,Z2161,Z2161⟩,⟨(R Z2968 u60 60),Z6606,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z695,Z4183,(R Z7836 u64 64),Z695⟩,⟨(R u93 Z1498 93),Z5106,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),Z6012,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6821 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R Z7297 u80 80),(R u1 Z92 1)⟩,⟨Z1035,Z4420,Z1035,Z1035⟩,⟨(R Z1812 u103 103),(R (R Z5251 u15 15) u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2523 49),(R Z6308 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3713,(R (R Z7467 u64 64) u80 80),(R u72 Z289 72)⟩,⟨Z1311,Z4650,Z1311,Z1311⟩,⟨Z1966,Z5458,Z1966,Z1966⟩,⟨Z2768,(R (R Z6488 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z533 u15 15),Z4058,(R (R Z7674 u24 24) u88 88),(R Z533 u15 15)⟩,⟨(R Z1437 u60 60),Z4980,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2210 u44 44),Z5720,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2999,Z6692,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4206 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1530 93),Z5141,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2335 45),Z6066,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3232 u64 64),(R Z6862 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3564,(R Z7352 u64 64),Z139⟩,⟨Z1091,Z4462,Z1091,Z1091⟩,⟨(R Z1839 u44 44),(R (R Z5275 u15 15) u79 79),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2555 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3760,(R (R Z7506 u24 24) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1347,Z4703,Z1347,Z1347⟩,⟨(R u39 Z2002 39),Z5516,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u56 Z2796 56),(R Z6531 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z567,Z4096,Z7699,Z567⟩,⟨(R u124 Z1454 124),Z5014,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u108 Z2273 108),Z5810,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3038,(R Z6763 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z926,(R (R Z4231 u15 15) u79 79),Z926,Z926⟩,⟨(R u93 Z1581 93),Z5185,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,Z6154,Z2382,Z2382⟩,⟨(R u124 Z3297 124),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3309 124),Z7177,(R u1 Z11 1)⟩,⟨Z931,(R (R Z4236 u15 15) u79 79),Z931,Z931⟩,⟨(R Z1604 u79 79),(R (R Z5195 u15 15) u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u45 Z2394 45),(R Z6174 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z164 u8 8),Z3572,Z7364,(R Z164 u8 8)⟩,⟨(R Z1116 u24 24),Z4486,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z1849 108),(R (R Z5283 u15 15) u79 79),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2575,Z6362,Z2575,Z2575⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3765,(R (R (R Z7511 u24 24) u64 64) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1353,Z4909,Z1353,Z1353⟩,⟨(R u39 Z2035 39),Z5537,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2831,Z6536,Z2831,Z2831⟩⟩,⟨⟨Z576,Z4116,(R Z7722 u64 64),Z576⟩,⟨(R u124 Z1459 124),Z5028,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z5856,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3051,Z6773,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,(R (R Z7201 u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z980,Z4290,Z980,Z980⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5215 u15 15) u79 79),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u108 Z2472 108),(R Z6230 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z191,Z3620,(R (R Z7422 u64 64) u80 80),Z191⟩,⟨Z1148,Z4548,Z1148,Z1148⟩,⟨Z1871,Z5335,Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z6428,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z477,Z3850,Z7618,Z477⟩,⟨Z1383,(R (R Z4931 u15 15) u79 79),Z1383,Z1383⟩,⟨(R u109 Z2122 109),Z5603,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2902 49),Z6577,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z612 u80 80),Z4150,Z7772,(R Z612 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5071 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),(R (R Z5984 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6795,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3454,Z7252,(R u65 Z66 65)⟩,⟨Z1005,Z4350,Z1005,Z1005⟩,⟨Z1761,(R (R Z5236 u15 15) u79 79),Z1761,Z1761⟩,⟨(R u113 Z2511 113),Z6286,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3679,(R Z7444 u80 80),(R u72 Z275 72)⟩,⟨(R u29 Z1260 29),Z4595,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1946,Z5429,Z1946,Z1946⟩,⟨(R u113 Z2719 113),(R (R Z6464 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z503,Z3881,(R (R Z7652 u24 24) u88 88),Z503⟩,⟨Z1414,Z4959,Z1414,Z1414⟩,⟨(R u108 Z2174 108),Z5657,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u124 Z2975 124),Z6620,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4193 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1503 29),Z5121,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),(R Z6028 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3181 u64 64),Z6831,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,(R (R Z7308 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R Z1040 u88 88),Z4430,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1818,(R (R Z5258 u15 15) u79 79),Z1818,Z1818⟩,⟨(R u49 Z2528 49),(R Z6314 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z298,Z3721,(R (R Z7485 u64 64) u80 80),Z298⟩,⟨Z1323,Z4656,Z1323,Z1323⟩,⟨Z1974,Z5479,Z1974,Z1974⟩,⟨Z2779,Z6496,Z2779,Z2779⟩⟩,⟨⟨Z548,Z4074,(R (R Z7680 u24 24) u88 88),Z548⟩,⟨(R u124 Z1443 124),Z4990,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2219 108),Z5737,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3022 u60 60),(R Z6706 u64 64),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z894,(R (R Z4211 u15 15) u79 79),Z894,Z894⟩,⟨(R u93 Z1535 93),Z5148,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),(R Z6098 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3242,(R Z6877 u64 64),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R Z7187 u64 64),(R u65 Z21 65)⟩,⟨Z936,(R (R Z4250 u15 15) u79 79),Z936,Z936⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5199 u15 15) u79 79),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z6186 u24 24) u88 88),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨(R u72 Z172 72),Z3582,(R Z7394 u64 64),(R u72 Z172 72)⟩,⟨(R Z1121 u24 24),Z4510,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1854,(R (R Z5296 u15 15) u79 79),Z1854,Z1854⟩,⟨(R u49 Z2579 49),Z6385,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3793,(R Z7560 u64 64),(R u65 Z441 65)⟩,⟨Z1357,Z4914,Z1357,Z1357⟩,⟨(R u56 Z2042 56),Z5576,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6546,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4123 u15 15) u79 79),Z7737,(R Z588 u44 44)⟩,⟨(R u29 Z1470 29),Z5049,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5939,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z3082 124),(R Z6779 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3375,Z7224,(R u1 Z38 1)⟩,⟨Z985,Z4319,Z985,Z985⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5221 u15 15) u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2485 u80 80),Z6244,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3637,(R (R (R Z7426 u24 24) u80 80) u88 88),(R u65 Z226 65)⟩,⟨(R Z1172 u24 24),Z4563,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1906 109),Z5353,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z6440,Z2628,Z2628⟩⟩,⟨⟨Z486,Z3857,(R (R Z7635 u24 24) u88 88),Z486⟩,⟨Z1392,Z4937,Z1392,Z1392⟩,⟨Z2145,Z5618,Z2145,Z2145⟩,⟨(R u113 Z2933 113),Z6588,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4156,(R Z7786 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),Z5081,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2308 45),Z5992,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R Z6806 u24 24) u88 88),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,Z7266,(R u65 Z70 65)⟩,⟨Z1019,Z4366,Z1019,Z1019⟩,⟨(R u39 Z1770 39),(R (R Z5241 u15 15) u79 79),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2515 113),(R Z6291 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z282,Z3684,(R (R Z7452 u64 64) u80 80),Z282⟩,⟨(R u93 Z1292 93),Z4602,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1950,Z5437,Z1950,Z1950⟩,⟨Z2734,(R (R Z6474 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨Z508,Z3885,(R (R Z7661 u24 24) u88 88),Z508⟩,⟨Z1419,Z4965,Z1419,Z1419⟩,⟨(R u108 Z2178 108),Z5688,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z2984 124),Z6658,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z790,(R (R Z4198 u15 15) u79 79),Z790,Z790⟩,⟨(R u29 Z1507 29),Z5127,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z6038,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3201,Z6846,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3534,(R (R Z7338 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R u29 Z1051 29),Z4436,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1824,(R (R Z5263 u15 15) u79 79),Z1824,Z1824⟩,⟨(R u49 Z2532 49),(R Z6326 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3737,Z7490,(R u72 Z329 72)⟩,⟨Z1330,Z4671,Z1330,Z1330⟩,⟨(R u39 Z1984 39),Z5494,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2783 u120 120),Z6504,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z560 u79 79),Z4082,(R (R (R Z7687 u24 24) u64 64) u88 88),(R Z560 u79 79)⟩,⟨Z1447,Z5003,Z1447,Z1447⟩,⟨(R u108 Z2224 108),Z5746,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3028 124),Z6753,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z907,(R (R Z4216 u15 15) u79 79),Z907,Z907⟩,⟨(R u29 Z1554 29),Z5160,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),(R (R Z6122 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3260,(R Z6942 u80 80),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3331,(R Z7191 u80 80),(R u65 Z25 65)⟩,⟨Z962,Z4258,Z962,Z962⟩,⟨(R (R Z1632 u24 24) u64 64),(R (R Z5206 u15 15) u79 79),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R Z2457 u44 44),Z6196,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨(R u72 Z178 72),Z3595,(R Z7405 u80 80),(R u72 Z178 72)⟩,⟨Z1140,Z4526,Z1140,Z1140⟩,⟨(R u108 Z1858 108),(R (R Z5302 u15 15) u79 79),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2591 49),(R (R Z6402 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z455,Z3826,(R (R Z7572 u24 24) u88 88),Z455⟩,⟨Z1368,(R (R Z4922 u15 15) u79 79),Z1368,Z1368⟩,⟨(R u72 Z2071 72),Z5589,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u56 Z2843 56),Z6560,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u108 Z595 108),Z4132,Z7743,(R u108 Z595 108)⟩,⟨(R u29 Z1474 29),(R (R Z5060 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z5962,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z6783 u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,(R (R Z7234 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z991,Z4326,Z991,Z991⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5225 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2497 49),Z6252,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z244,Z3649,(R (R (R Z7431 u24 24) u80 80) u88 88),Z244⟩,⟨(R Z1195 u88 88),Z4568,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1928,Z5368,Z1928,Z1928⟩,⟨(R u124 Z2663 124),(R Z6448 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z492,Z3873,(R (R Z7640 u24 24) u88 88),Z492⟩,⟨Z1406,Z4943,Z1406,Z1406⟩,⟨(R Z2158 u44 44),Z5637,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2952,(R Z6597 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z692,Z4168,Z7806,Z692⟩,⟨(R u93 Z1495 93),Z5096,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z6000,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6818 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,(R Z7289 u64 64),(R u1 Z89 1)⟩,⟨Z1029,Z4380,Z1029,Z1029⟩,⟨Z1785,(R (R Z5247 u15 15) u79 79),Z1785,Z1785⟩,⟨(R u113 Z2519 113),(R (R (R Z6302 u24 24) u80 80) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3708,(R Z7462 u80 80),(R u72 Z286 72)⟩,⟨Z1307,Z4615,Z1307,Z1307⟩,⟨Z1961,Z5449,Z1961,Z1961⟩,⟨(R u56 Z2749 56),(R (R Z6482 u24 24) u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z512,(R (R Z4054 u15 15) u79 79),(R (R Z7665 u24 24) u88 88),Z512⟩,⟨Z1427,Z4977,Z1427,Z1427⟩,⟨Z2203,Z5701,Z2203,Z2203⟩,⟨Z2990,(R Z6670 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4202 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),Z5136,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2332 45),(R (R Z6054 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3208,Z6857,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3542,Z7343,(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z4448,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,(R (R Z5270 u15 15) u79 79),Z1831,Z1831⟩,⟨(R u113 Z2552 113),(R Z6340 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z383 72),Z3756,(R (R Z7502 u24 24) u88 88),(R u72 Z383 72)⟩,⟨Z1341,Z4688,Z1341,Z1341⟩,⟨(R u39 Z1996 39),Z5502,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2787,Z6520,Z2787,Z2787⟩⟩,⟨⟨(R Z564 u79 79),Z4087,Z7695,(R Z564 u79 79)⟩,⟨Z1451,Z5010,Z1451,Z1451⟩,⟨(R u108 Z2270 108),Z5805,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3032 124),Z6758,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z923,(R (R Z4226 u15 15) u79 79),Z923,Z923⟩,⟨(R u29 Z1566 29),Z5176,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2364 109),Z6136,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3293,Z7011,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3339,(R Z7196 u80 80),(R u65 Z29 65)⟩,⟨Z970,Z4274,Z970,Z970⟩,⟨(R Z1654 u88 88),(R (R Z5210 u15 15) u79 79),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6210,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z183,Z3615,(R (R Z7410 u64 64) u80 80),Z183⟩,⟨(R Z1144 u88 88),Z4532,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u108 Z1862 108),Z5317,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2605 113),Z6414,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z471,Z3832,(R (R (R Z7577 u24 24) u64 64) u88 88),Z471⟩,⟨Z1375,(R (R Z4926 u15 15) u79 79),Z1375,Z1375⟩,⟨(R u45 Z2084 45),Z5596,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z6568 u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z605,Z4144,Z7757,Z605⟩,⟨(R u29 Z1483 29),(R (R Z5064 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),(R Z5970 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z6790 u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,Z7240,(R u65 Z62 65)⟩,⟨Z998,Z4334,Z998,Z998⟩,⟨Z1736,(R (R Z5230 u15 15) u79 79),Z1736,Z1736⟩,⟨(R u113 Z2507 113),Z6278,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,Z3672,(R Z7435 u80 80),Z267⟩,⟨(R Z1199 u88 88),Z4584,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1937,Z5407,Z1937,Z1937⟩,⟨(R u49 Z2682 49),(R (R Z6456 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z499,Z3877,(R (R Z7644 u24 24) u88 88),Z499⟩,⟨Z1410,Z4953,Z1410,Z1410⟩,⟨(R Z2162 u44 44),Z5646,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2969 u60 60),Z6608,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z696,Z4184,(R Z7839 u64 64),Z696⟩,⟨(R u93 Z1499 93),Z5108,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),Z6016,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6823 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3503,(R Z7298 u80 80),(R u1 Z99 1)⟩,⟨(R Z1036 u88 88),Z4422,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1813 u103 103),(R (R Z5252 u15 15) u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2524 49),(R Z6309 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,Z3715,(R (R Z7478 u64 64) u80 80),Z290⟩,⟨Z1316,Z4651,Z1316,Z1316⟩,⟨Z1969,Z5459,Z1969,Z1969⟩,⟨Z2769,(R (R (R Z6489 u24 24) u64 64) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z536,Z4062,(R (R Z7675 u24 24) u88 88),Z536⟩,⟨(R Z1439 u60 60),Z4981,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2211 u44 44),Z5723,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3011,Z6694,Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4207 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z5142,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z6070,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3233 u64 64),Z6869,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3566,Z7353,Z141⟩,⟨Z1095,Z4466,Z1095,Z1095⟩,⟨(R Z1844 u44 44),(R (R Z5276 u15 15) u79 79),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2556 113),Z6352,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3761,(R (R Z7507 u24 24) u88 88),(R (R u72 Z401 72) u80 80)⟩,⟨Z1348,Z4732,Z1348,Z1348⟩,⟨Z2030,Z5526,Z2030,Z2030⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6532 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z568,Z4098,(R Z7704 u64 64),Z568⟩,⟨(R u124 Z1455 124),Z5020,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5816,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3041,(R Z6764 u80 80),Z3041,Z3041⟩⟩,⟨⟨Z927,(R (R Z4232 u15 15) u79 79),Z927,Z927⟩,⟨(R u93 Z1583 93),Z5186,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),Z6156,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3300,Z7146,Z3300,Z3300⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37731 ok37731)
