import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s34606 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 9371702673355143708688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114341567) (lf 8855446060660679245876) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 1152999579059339272) (lf 16443613413) (lf 16443613413))) (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 138549740404776) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296242312) (lf 85221547294732) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 69826572574767) (lf 8560027918612425900046) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745222791) (lf 11274838056) (lf 11745222791) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 139653010145376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856315822162) (lf 882795697320525860) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204310421719) (lf 1153029267752779812) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7896026205551422750854) (lf 864785697394393132) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953542185) (lf 8855220874082240544808) (lf 35737953542185) (lf 35737953542185)) (node (lf 8523620447) (lf 1098986071620747332) (lf 8523620447) (lf 8523620447)) (node (lf 141304359002305) (lf 1098997064119550032) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 7379517363785671557136) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231151800) (lf 1130480481410842632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908967) (lf 7231952413996934955016) (lf 1908967) (lf 1908967))) (node (node (lf 900799099506311300) (lf 3285391) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154436111) (lf 109962840309806) (lf 3154436111) (lf 3154436111)) (node (lf 1513271053890756680) (lf 137998239399950) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7584194665) (lf 7969741118750436147220) (lf 7584194665) (lf 7584194665))) (node (node (lf 9731940489) (lf 13422362691) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447589) (lf 1008900880973791260) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 1107975678689460260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986815065) (lf 9076861023945032040484) (lf 7986815065) (lf 7986815065))) (node (node (lf 10551960982613777399822) (lf 1144013272338382900) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94905178124558540946620442) (lf 9372080988917983051816) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332555800657) (lf 135250333057104) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227907) (lf 9076897081329353392216) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 7046766601) (lf 12214255644) (lf 7046766601) (lf 7046766601)) (node (lf 1761481) (lf 1044920334828765192) (lf 1761481) (lf 1761481)) (node (lf 1080992019110461608) (lf 1153040260990173192) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 24740957888517) (lf 3391869) (lf 24740957888517) (lf 24740957888517)) (node (lf 3154485265) (lf 105565330604086) (lf 3154485265) (lf 3154485265)) (node (lf 64327403610181) (lf 85222083919892) (lf 64327403610181) (lf 64327403610181)) (node (lf 16309182643) (lf 1153029266813255702) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190509573) (lf 17046986878) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424767508519) (lf 1135024762163740700) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866687700) (lf 91269867880486) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056435) (lf 140748629327910) (lf 2056435) (lf 2056435))) (node (node (lf 303139) (lf 1135024762163740739) (lf 303139) (lf 303139)) (node (lf 9224227824150015983770) (lf 9298059827641410191404) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827427) (lf 127553751597160) (lf 827427) (lf 827427)) (lf 3326217))) (node (node (node (lf 1006706695) (lf 3473749) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468488) (lf 116558836432926) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333810761) (lf 738675560435449868) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104396091627) (lf 1153011673955860492) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961448974183116652550) (lf 774708755769425936) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7583637521) (lf 117661166649416) (lf 7583637521) (lf 7583637521)) (node (lf 119311307415701) (lf 85222218137622) (lf 119311307415701) (lf 119311307415701)) (node (lf 1135041812513980628) (lf 9076545771971115532324) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10256632915856606773254) (lf 1080950779504255006) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 9298167906335885885470) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728667) (lf 1130533261190987832) (lf 1728667) (lf 1728667)) (node (lf 9445872513899808129212) (lf 9076843020541638803512) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517145063557) (lf 116557896908816) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091053) (lf 9371846805035894243374) (lf 16980091053) (lf 16980091053)) (node (lf 1089999768121016482) (lf 138005084799086) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3227927)))) (node (node (node (node (lf 90119) (lf 3309863) (lf 90119) (lf 90119)) (node (lf 127005338443943) (lf 7379472327789397770256) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819226783) (lf 9371954905720602493000) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 6125057697579801018376) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740061023700435124228) (lf 3260771) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739125901) (lf 100067101294636) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906414733) (lf 1107970729880502284) (lf 15906414733) (lf 15906414733)) (node (lf 13503521126143666995246) (lf 7969741115451901263886) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9346855575561) (lf 11678277678) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 774706000279355420) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415315) (lf 90168208523300) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310323383) (lf 90167336108068) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302683) (lf 1080958479508570156) (lf 1302683) (lf 1302683)) (node (lf 106115288719541) (lf 7379508369780556333096) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523603999) (lf 140750642962500) (lf 8523603999) (lf 8523603999)) (node (lf 141304224686305) (lf 1108013059601662032) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 9298059812248247402512) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 738675560167014408) (lf 1613893) (lf 1613893)) (node (lf 1892519) (lf 1153022668803866632) (lf 1892519) (lf 1892519))) (node (node (lf 900812294115631236) (lf 3195253) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 61026049810471) (lf 131953073193006) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716473473078722576) (lf 1062934733740933134) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140753663525096) (lf 9076770943156391444500) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3422724115) (lf 14362001443) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025301) (lf 900815587817930780) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348809) (lf 828753601303609382) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852597305) (lf 828753596270444582) (lf 7852597305) (lf 7852597305))) (node (node (lf 8191210140077751713934) (lf 1080963973643788342) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548443) (lf 9297942734051098345516) (lf 1548443) (lf 1548443)) (node (lf 1585320401323098192) (lf 1044953871208480856) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3350935) (lf 9076861061328427384936) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402149) (lf 14362001436) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430052487) (lf 85221278859272) (lf 14430052487) (lf 14430052487)) (node (lf 1080992018976014504) (lf 6051171644292049518604) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9887652997286160605188) (lf 3539325) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583686697) (lf 123157516910646) (lf 7583686697) (lf 7583686697)) (node (lf 64327135043605) (lf 1062934734143586324) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 1153040261929697302) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136283269) (lf 95668450738204) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 6420223629252828135454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 1130538757541249062) (lf 778333) (lf 778333)) (node (lf 14020088513050675347516) (lf 1153029269094957112) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351843) (lf 1135039055815114819) (lf 1351843) (lf 1351843)) (node (lf 8389140541) (lf 8855401020266358947884) (lf 8389140541) (lf 8389140541)) (node (lf 942147) (lf 1130538761970434152) (lf 942147) (lf 942147)) (lf 3260685))) (node (node (node (lf 2617368583) (lf 3424599) (lf 2617368583) (lf 2617368583)) (node (lf 11745468587) (lf 138549069316126) (lf 11745468587) (lf 11745468587)) (node (lf 12101532535098593321028) (lf 828747552983023628) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15906726061) (lf 972854491232206860) (lf 15906726061) (lf 15906726061))) (node (node (lf 96216999387275) (lf 819744752043212816) (lf 96216999387275) (lf 96216999387275)) (node (lf 11216124825265393434640) (lf 139651399532616) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 134705007206549) (lf 1062934734277804054) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298262528114529304756) (lf 7969822192339821985828) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100615985488019) (lf 1144001175226966046) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 7084324435803647606824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 1130538758749208632) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544902529086) (lf 1153055657374416952) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125906229436549) (lf 138548129792016) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 9371954891426951331886) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 1130538762775740532) (lf 7047258181) (lf 7047258181)) (lf 3440925)))) (node (node (node (node (lf 286731) (lf 3211569) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 7895990169053459496976) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 9371909876321398472788) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 8560027915313891016712) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205152083120300038) (lf 3228009) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062952877763674276) (lf 117659287601196) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15839494284) (lf 738675560569667598) (lf 15839494284) (lf 15839494284)) (node (lf 1974385) (lf 1044913185855504398) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898505) (lf 12080144436) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864341) (lf 774711497837576220) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577667287) (lf 1044925283906158628) (lf 16577667287) (lf 16577667287)) (node (lf 1144050111280365750) (lf 8560262117887677497380) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10478164980977407000588) (lf 864786796906020910) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105565532897460) (lf 7896026211044618059816) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101321375) (lf 138003205521488) (lf 15101321375) (lf 15101321375)) (node (lf 1157564759124345056) (lf 1108015258624950352) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 3825541157) (lf 9371900831738748370960) (lf 3825541157) (lf 3825541157)) (node (lf 97926681115941660810297348) (lf 828747552714588168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807456308923179341512744) (lf 1153029265873731592) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5033287691) (lf 3408249) (lf 5033287691) (lf 5033287691)) (node (lf 855780147877691534) (lf 105565196386356) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 1130538755930636302) (lf 14430150867) (lf 14430150867)) (node (lf 17181843688) (lf 9076861015148939018260) (lf 17181843688) (lf 17181843688))) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 1135007169977434140) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288981) (lf 91269867634726) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338862825528) (lf 882796791798988838) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 15101075601) (lf 963875879145463872) (lf 15101075601) (lf 15101075601)) (node (lf 1564827) (lf 7822239236948668891180) (lf 1564827) (lf 1564827)) (node (lf 15101305049) (lf 118757658574936) (lf 15101305049) (lf 15101305049)) (node (lf 3514795) (lf 1108015258624966764) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 10000375941) (lf 10000375941)) (node (lf 101716168319113) (lf 17046683676) (lf 101716168319113) (lf 101716168319113)) (node (lf 126458200129670) (lf 1107970729612066824) (lf 126458200129670) (lf 126458200129670)) (node (lf 137454793089194) (lf 8707529812508821061644) (lf 137454793089194) (lf 137454793089194))) (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362444841) (lf 109964048269376) (lf 4362444841) (lf 4362444841)) (node (lf 134704738771155) (lf 1130537656821645332) (lf 134704738771155) (lf 134704738771155)) (node (lf 112434676543674628493180980) (lf 1153056754604359702) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 954862087049461892) (lf 138549404860444) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091751) (lf 8855211861385427648542) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827037) (lf 1130511270958104632) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 101162452385848) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351717) (lf 86871082516496) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 9371954890327439704108) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 1099008061853302892) (lf 1990885) (lf 1990885)) (lf 3244303))) (node (node (node (lf 11208302727) (lf 3440987) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 98967321215016) (lf 15772016811) (lf 15772016811)) (node (lf 13490495625) (lf 85221547048972) (lf 13490495625) (lf 13490495625)) (node (lf 16980517101) (lf 9076861010750892507148) (lf 16980517101) (lf 16980517101))) (node (node (lf 96217938927759) (lf 1080943082922860560) (lf 96217938927759) (lf 96217938927759)) (node (lf 3691421747) (lf 138552693194836) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406036) (lf 1130537656955863062) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800679) (lf 9076626836764408348708) (lf 8523800679) (lf 8523800679))) (node (node (lf 118208171532423) (lf 954855490918711336) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 9297933724652820332584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 138001863278660) (lf 15101305045) (lf 15101305045)) (node (lf 141304358953183) (lf 107759522152516) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 8412526037914533249156) (lf 954842291477118992) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309023) (lf 7822320306140008218676) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 140754334695542) (lf 7315693605) (lf 7315693605)) (lf 3408159)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 7379508356586416799760) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17248559295) (lf 9298240000213807661152) (lf 17248559295) (lf 17248559295)) (node (lf 7449927719) (lf 747672310303211528) (lf 7449927719) (lf 7449927719))) (node (node (lf 110510650499205) (lf 3309933) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062952877763625100) (lf 139649520484396) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192777) (lf 1130504671069667342) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 140747018715150) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957257) (lf 12886237248) (lf 5435957257) (lf 5435957257)) (node (lf 101716973740197) (lf 1008898681950502940) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134423) (lf 90170356252708) (lf 14430134423) (lf 14430134423)) (node (lf 9372058511608756486326) (lf 1044925280886259748) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302559) (lf 1144009973803499566) (lf 1302559) (lf 1302559)) (node (lf 516157) (lf 9371846801737359360040) (lf 516157) (lf 516157)) (node (lf 2089183) (lf 138004547862608) (lf 2089183) (lf 2089183)) (node (lf 1157563658807279808) (lf 1044953868188581976) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 11274616860) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490495621) (lf 85221278613512) (lf 13490495621) (lf 13490495621)) (node (lf 132506789388457) (lf 74774173319176) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 765696608578928779) (lf 3539321) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 104465350049934) (lf 123157382692916) (lf 104465350049934) (lf 104465350049934)) (node (lf 14430134419) (lf 747682760227078164) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 738672807629848598) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 1008922871206674460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441764553) (lf 1044926383417786406) (lf 119311441764553) (lf 119311441764553)) (node (lf 1024123) (lf 972868786359828518) (lf 1024123) (lf 1024123))) (node (node (lf 123158188507280) (lf 963886874261880899) (lf 123158188507280) (lf 123158188507280)) (node (lf 2056371) (lf 8855301941074556616748) (lf 2056371) (lf 2056371)) (node (lf 843877) (lf 140751984877656) (lf 843877) (lf 843877)) (lf 3211529))) (node (node (node (lf 13221666949) (lf 3342673) (lf 13221666949) (lf 13221666949)) (node (lf 828755251310133384) (lf 98966650126366) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120437257) (lf 698136016963354636) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930661) (lf 738667310071709708) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 774698310208405636) (lf 10939924496) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583834157) (lf 131954281152576) (lf 7583834157) (lf 7583834157)) (node (lf 121510599237829) (lf 747682760361295894) (lf 121510599237829) (lf 121510599237829)) (node (lf 139104664461525) (lf 7969741127546529169444) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 47830836371475) (lf 819744752982736926) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669463) (lf 8855337962174994251806) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 1130522266074546232) (lf 1827027) (lf 1827027)) (node (lf 139104664527037) (lf 9002983986652628320312) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88255274414891845003001860) (lf 98965710602256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559213) (lf 8855301942174068244526) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 1108015258960576620) (lf 1892515) (lf 1892515)) (lf 3277077))) (node (node (node (lf 1171591) (lf 3375457) (lf 1171591) (lf 1171591)) (node (lf 3020251149) (lf 116559507521576) (lf 3020251149) (lf 3020251149)) (node (lf 128107668906181) (lf 1044920335097200652) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127590573) (lf 6789140487533087719438) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671480971) (lf 548892) (lf 10671480971) (lf 10671480971)) (node (lf 16308936883) (lf 138552827412566) (lf 16308936883) (lf 16308936883)) (node (lf 1761367) (lf 747687708499165220) (lf 1761367) (lf 1761367)) (node (lf 69826975260759) (lf 8560172045895129923620) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 963857191810515078) (lf 783720904101576748) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655861) (lf 7084333443002902364200) (lf 3825655861) (lf 3825655861)) (node (lf 16980353237) (lf 1130531062973005892) (lf 16980353237) (lf 16980353237)) (node (lf 1153061709118423230) (lf 9076861041537218084932) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 30239724199943) (lf 6715371526736136437776) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523341855) (lf 8265096207105371308084) (lf 8523341855) (lf 8523341855)) (node (lf 15906709733) (lf 6789041405042750504968) (lf 15906709733) (lf 15906709733)) (lf 3195173))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 6641602564839673528336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 9298167918430513791028) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 9002677715489687502856) (lf 15906676933) (lf 15906676933))) (node (node (lf 22541129293831) (lf 3539297) (lf 22541129293831) (lf 22541129293831)) (node (lf 90673421238057828838834188) (lf 139649252048936) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1486246156182241290) (lf 137998105427980) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 69826438324271) (lf 738668411596603406) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11745353871) (lf 11544059948) (lf 11745353871) (lf 11745353871)) (node (lf 1482805) (lf 138554572243056) (lf 1482805) (lf 1482805)) (node (lf 12617996333166656897046) (lf 1130511269615927332) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 140204310421687) (lf 972867685371740196) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269787) (lf 900814494413422636) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 9297942731852075089960) (lf 4362543157) (lf 4362543157)) (node (lf 6510338079) (lf 1130537660042870852) (lf 6510338079) (lf 6510338079)) (node (lf 141304358904033) (lf 140751984590928) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 8855301925681393827856) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 698136016694919176) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 828737103596027912) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454313395251101828) (lf 3309935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449468967) (lf 116559910174766) (lf 7449468967) (lf 7449468967)) (node (lf 1513271052884049936) (lf 1130522263255973902) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 7584194641) (lf 828743700665794580) (lf 7584194641) (lf 7584194641))) (node (node (lf 79724123619464) (lf 14227767331) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702859493557) (lf 1135001672419213340) (lf 134702859493557) (lf 134702859493557)) (node (lf 1777753) (lf 1130538757407031332) (lf 1777753) (lf 1777753)) (node (lf 7986815033) (lf 9076897052742051069988) (lf 7986815033) (lf 7986815033))) (node (node (lf 10671546511) (lf 954863182198366262) (lf 10671546511) (lf 10671546511)) (node (lf 1564861) (lf 7084333445201925619756) (lf 1564861) (lf 1564861)) (node (lf 1585320401457348696) (lf 138005219033168) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260675) (lf 1153055659521900632) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 12885426204) (lf 57728185999369) (lf 57728185999369)) (node (lf 1892553) (lf 1130531058946473992) (lf 1892553) (lf 1892553)) (node (lf 8855486620552901755048) (lf 1044909887723470856) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583686701) (lf 109963377180726) (lf 7583686701) (lf 7583686701)) (node (lf 48933972254741) (lf 972862741596012564) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056519836713138) (lf 972859988790345750) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801187861) (lf 17046683715) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 1080987063388209180) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311374647496) (lf 137999850258470) (lf 119311374647496) (lf 119311374647496)) (node (lf 2056427) (lf 882806687403638840) (lf 2056427) (lf 2056427))) (node (node (lf 319523) (lf 1144031964036055126) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 9371846803936382615596) (lf 4362575925) (lf 4362575925)) (node (lf 876647) (lf 138004279443560) (lf 876647) (lf 876647)) (lf 3178765))) (node (node (node (lf 1543577607) (lf 3539285) (lf 1543577607) (lf 1543577607)) (node (lf 1044936279962452104) (lf 117658348077086) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933703852041) (lf 1130493675819008012) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177963) (lf 7969822179145682452492) (lf 16175177963) (lf 16175177963))) (node (node (lf 9961448981879765196810) (lf 783715955024183312) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 7583834129) (lf 123158724870216) (lf 7583834129) (lf 7583834129)) (node (lf 134704738771093) (lf 1130522263792844822) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980596) (lf 1153012775078117412) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10256777044238822162438) (lf 1134996726899245086) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505322663) (lf 9371954882630858309662) (lf 135802505322663) (lf 135802505322663)) (node (lf 1126021967398977690) (lf 101165472530488) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 9335178535360133824700) (lf 1153049060304551992) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229469349) (lf 117657408552976) (lf 125906229469349) (lf 125906229469349)) (node (lf 1135012671898681516) (lf 8855392014166615818286) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876069) (lf 135250333057134) (lf 1876069) (lf 1876069)) (lf 3277079)))) (node (node (node (node (lf 286727) (lf 3326247) (lf 286727) (lf 286727)) (node (lf 100616656707719) (lf 8855211853688846254096) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325167) (lf 9298239987019668127816) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 6789140484234552836104) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205138888510980100) (lf 3424615) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304812884133) (lf 105564659515436) (lf 130304812884133) (lf 130304812884133)) (node (lf 15839494340) (lf 1130538755796418572) (lf 15839494340) (lf 15839494340)) (node (lf 13503584177088541573166) (lf 1153012773601722382) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1140973581) (lf 11677491246) (lf 1140973581) (lf 1140973581)) (node (lf 64324987412501) (lf 954849988058529820) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748119) (lf 137999715794980) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310192311) (lf 1098968476817162276) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269907) (lf 1135001675037114412) (lf 1269907) (lf 1269907)) (node (lf 101717107974313) (lf 7822230227550390878248) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321431) (lf 140750642700356) (lf 15101321431) (lf 15101321431)) (node (lf 141304224686273) (lf 140753058463824) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 9371846788543219826704) (lf 31338833174537) (lf 31338833174537)) (node (lf 11953940565910847266882) (lf 1130493675550572552) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1908841) (lf 882780299124572168) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3309941) (lf 1138699) (lf 1138699)) (node (lf 61026049777679) (lf 138550143057966) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 85221681512462) (lf 1728595) (lf 1728595)) (node (lf 140753663525096) (lf 9003056024455457079316) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10134659219) (lf 14362632278) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 1008901980485435420) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288983) (lf 1130504672680280102) (lf 6510288983) (lf 6510288983)) (node (lf 7852466233) (lf 7969822193439333613606) (lf 7852466233) (lf 7852466233))) (node (node (lf 12953313425) (lf 1135007172595253302) (lf 12953313425) (lf 12953313425)) (node (lf 2056381) (lf 7822230229749414133804) (lf 2056381) (lf 2056381)) (node (lf 15101321433) (lf 1130531064315183192) (lf 15101321433) (lf 15101321433)) (node (lf 3375365) (lf 1153051262549065832) (lf 3375365) (lf 3375365)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335497) (lf 15033171996) (lf 101716168335497) (lf 101716168335497)) (node (lf 1892567) (lf 137997836992520) (lf 1892567) (lf 1892567)) (node (lf 1925227) (lf 639588118269378572) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743115) (lf 3359103) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362461201) (lf 131953610063926) (lf 4362461201) (lf 4362461201)) (node (lf 102762974726248130400632900) (lf 1130533258775068692) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566517) (lf 1153049058022850582) (lf 8389566517) (lf 8389566517))) (node (node (lf 98966046916740) (lf 100066497314844) (lf 98966046916740) (lf 98966046916740)) (node (lf 93696104730989123407855638) (lf 6715371534432717832222) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 140748629696550) (lf 761939) (lf 761939)) (node (lf 14020088513050675216444) (lf 972878680488017976) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368227) (lf 1144046257687216240) (lf 1368227) (lf 1368227)) (node (lf 4094074925) (lf 9371909854331165917228) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 140753058881640) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326221))) (node (node (node (lf 2617434119) (lf 3490135) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 139648580960286) (lf 11611234443) (lf 11611234443)) (node (lf 12101532535098123517960) (lf 1130504670935449612) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 139104396091621) (lf 1044912086343876620) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731956875) (lf 864780748316999696) (lf 9731956875) (lf 9731956875)) (node (lf 11216124835161132302352) (lf 117661971955796) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 134704470204565) (lf 1130533258909286422) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041811574325428) (lf 8560118002699601379364) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 118208171532435) (lf 774711505823563816) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 7379472340983537303592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 140749837656120) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902398014) (lf 972885277557784644) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6641602578041397330052) (lf 139647641436176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 7379517383576880857140) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 140753864188020) (lf 7047258149) (lf 7047258149)) (lf 3490077)))) (node (node (node (node (lf 548875) (lf 3244337) (lf 548875) (lf 548875)) (node (lf 6715398561535624495238) (lf 8264925050528321617936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362592313) (lf 9298167936022699835476) (lf 4362592313) (lf 4362592313)) (node (lf 7986815079) (lf 9076536749378697986056) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205152083120300036) (lf 3309929) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1062944631225090188) (lf 123156845821996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129757137633420) (lf 1130493675953225742) (lf 129757137633420) (lf 129757137633420)) (node (lf 62129856946281) (lf 140747018469390) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5435957263) (lf 12214255651) (lf 5435957263) (lf 5435957263)) (node (lf 64324987297813) (lf 783718697226534940) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384919) (lf 1130531060825522212) (lf 14564384919) (lf 14564384919)) (node (lf 1144050111280234678) (lf 972867686848200740) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10478164998020038606868) (lf 900815593925050414) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101717040857256) (lf 8855301938875533361192) (lf 101717040857256) (lf 101717040857256)) (node (lf 1827031) (lf 127553751547984) (lf 1827031) (lf 1827031)) (node (lf 1157564759124345024) (lf 140753326932048) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (node (lf 2751766537) (lf 8855401004873196158992) (lf 2751766537) (lf 2751766537)) (node (lf 11953940565910645915652) (lf 1130504670667014152) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789404873) (lf 972852292208951304) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 104465350082726) (lf 109963242962996) (lf 104465350082726) (lf 104465350082726)) (node (lf 16309199059) (lf 140754333843470) (lf 16309199059) (lf 16309199059)) (node (lf 140753663525096) (lf 1153055654958497812) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 954868679756480540) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385289) (lf 137999850012710) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338862694456) (lf 972868784883367974) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 12886196368) (lf 1080969474624847936) (lf 12886196368) (lf 12886196368)) (node (lf 2056383) (lf 8264961094718503436332) (lf 2056383) (lf 2056383)) (node (lf 17248821469) (lf 138003205701720) (lf 17248821469) (lf 17248821469)) (node (lf 3547567) (lf 9076897092324469669996) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160357) (lf 92369580261406) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 1130538755527983112) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 6125057699778824273932) (lf 1941613) (lf 1941613))) (node (node (lf 9731940485) (lf 3506559) (lf 9731940485) (lf 9731940485)) (node (lf 3020234769) (lf 116561118134336) (lf 3020234769) (lf 3020234769)) (node (lf 134704470319301) (lf 140747891441684) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 6789149506826970382372) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116560313360516) (lf 139648916504604) (lf 116560313360516) (lf 116560313360516)) (node (lf 105015777091735) (lf 9371720695450234617886) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810643) (lf 101165472284728) (lf 1810643) (lf 1810643)) (node (lf 141304224719069) (lf 140749837041720) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 29140078370853) (lf 92368640737296) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107757) (lf 7379508373079091216430) (lf 8389107757) (lf 8389107757)) (node (lf 1876131) (lf 1130537662727225452) (lf 1876131) (lf 1876131)) (lf 3326223))) (node (node (node (lf 1122439) (lf 3490139) (lf 1122439) (lf 1122439)) (node (lf 8633859947400709554314) (lf 100066832859176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638143177) (lf 137998105182220) (lf 15638143177) (lf 15638143177)) (node (lf 139104396091565) (lf 7969660050658608447502) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671497359) (lf 1134996725959720976) (lf 10671497359) (lf 10671497359)) (node (lf 92487031301390908245950482) (lf 139652204838996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9002984002601856041108) (lf 1130538756467507222) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800663) (lf 1153022670682914852) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782210711) (lf 1008898686447255592) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 9371720700947792756776) (lf 1515577) (lf 1515577)) (node (lf 1843421) (lf 972885282054144068) (lf 1843421) (lf 1843421)) (node (lf 1153061709118619870) (lf 140750642348100) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 8412526040113556504708) (lf 1143993478645252112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341879) (lf 8855337974269622157364) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 5239505895649074839560) (lf 7852564549) (lf 7852564549)) (lf 3440927)))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 7822230214356251344912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559225) (lf 9372081019704308629600) (lf 12953559225) (lf 12953559225)) (node (lf 7986798631) (lf 7969741112153366380552) (lf 7986798631) (lf 7986798631))) (node (node (lf 110512261111941) (lf 3162479) (lf 110512261111941) (lf 110512261111941)) (node (lf 1433647) (lf 98967723868206) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 882790748645785614) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211049) (lf 6789140490831622602772) (lf 7584211049) (lf 7584211049))) (node (node (lf 79724190736521) (lf 12885450816) (lf 79724190736521) (lf 79724190736521)) (node (lf 99517816152213) (lf 1134999473395925020) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577716439) (lf 137999716040740) (lf 16577716439) (lf 16577716439)) (node (lf 7986913385) (lf 9003056033251550101540) (lf 7986913385) (lf 7986913385))) (node (node (lf 10551816850382935736334) (lf 954862087988478004) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1007677) (lf 8265096200508301541416) (lf 1007677) (lf 1007677)) (node (lf 1826975) (lf 10402775120) (lf 1826975) (lf 1826975)) (node (lf 3162371) (lf 9003056061838852423768) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 11543085084) (lf 57727112224777) (lf 57727112224777)) (node (lf 15369674949) (lf 137997836746760) (lf 15369674949) (lf 15369674949)) (node (lf 128108474212521) (lf 1098953083654373384) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 131953475846196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309182611) (lf 1130494775867523092) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 7969732112650693017622) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465171) (lf 16912769148) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 1080980466318344220) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 1130531060959739942) (lf 123709622509769) (lf 123709622509769)) (node (lf 1040507) (lf 1153040263003439142) (lf 1040507) (lf 1040507))) (node (node (lf 123158188507280) (lf 1080980466318344259) (lf 123158188507280) (lf 123158188507280)) (node (lf 1400987) (lf 9298023798844391161900) (lf 1400987) (lf 1400987)) (node (lf 876645) (lf 140754334449752) (lf 876645) (lf 876645)) (lf 3227913))) (node (node (node (lf 13221798021) (lf 3342675) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468516) (lf 100066161770526) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745221) (lf 698139315498287116) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930605) (lf 7969732107153134878732) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 9664225296) (lf 1171471) (lf 1171471)) (node (lf 7583670289) (lf 138551351017536) (lf 7583670289) (lf 7583670289)) (node (lf 134705007239381) (lf 1130504671606538262) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664461493) (lf 8560036937906308562980) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30238650327047) (lf 819741998096760862) (lf 30238650327047) (lf 30238650327047)) (node (lf 100617327796375) (lf 8265096195010743402526) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056415) (lf 1044936279022436408) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131228) (lf 9076770962947600744504) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517413531813) (lf 100065222246416) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980123837) (lf 7822320302841473335342) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 1130538762238869612) (lf 1990891) (lf 1990891)) (lf 3293461))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 3020201997) (lf 117659019165736) (lf 3020201997) (lf 3020201997)) (node (lf 119310502109321) (lf 1130531059214909452) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676909) (lf 7231862345302922264590) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745222795) (lf 10940039198) (lf 11745222795) (lf 11745222795)) (node (lf 12282388627) (lf 139652339056726) (lf 12282388627) (lf 12282388627)) (node (lf 48934106587159) (lf 1130494776941264932) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826975162455) (lf 8707745998485074772004) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 963870386419851410) (lf 783720897659125804) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35737953558569) (lf 7379481348182792060968) (lf 35737953558569) (lf 35737953558569)) (node (lf 2072797) (lf 1062957274601717828) (lf 2072797) (lf 2072797)) (node (lf 1148555360443547838) (lf 1044953867785797712) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88858040197222780681601030) (lf 7084306408210998558736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 8855392017465150701620) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 639585919246123016) (lf 16443580645) (lf 16443580645)) (lf 3227941))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 6715389541134645952528) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292319) (lf 7896161332227578953792) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 6051207670890045292552) (lf 15906676901) (lf 15906676901))) (node (node (lf 40133315338247) (lf 3195235) (lf 40133315338247) (lf 40133315338247)) (node (lf 95119232770189) (lf 95669054717996) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906611397) (lf 1098963530625744908) (lf 15906611397) (lf 15906611397)) (node (lf 13503584177088541573222) (lf 9002749776382260445198) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 6420178585566483398790) (lf 11543273516) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339638579237) (lf 139654083887216) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 90165322481691) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805995245751) (lf 1044925280483409956) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 237595) (lf 963864889196724268) (lf 237595) (lf 237595)) (node (lf 3825639465) (lf 9371729708147047514152) (lf 3825639465) (lf 3825639465)) (node (lf 8523604055) (lf 1107993270875504708) (lf 8523604055) (lf 8523604055)) (node (lf 141304358904001) (lf 1062977062656868432) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 7822320286348798918672) (lf 3825541159) (lf 3825541159)) (node (lf 614467) (lf 698139315229851656) (lf 614467) (lf 614467)) (node (lf 2023655) (lf 7969822176946659196936) (lf 2023655) (lf 2023655))) (node (node (lf 900812293645844612) (lf 3342703) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449468943) (lf 117659421818926) (lf 7449468943) (lf 7449468943)) (node (lf 1513271053890756624) (lf 1044920335231418382) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584161873) (lf 9002839851673342902292) (lf 7584161873) (lf 7584161873))) (node (node (lf 1204243) (lf 14228414548) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 1144008871808172060) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 140748495478820) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986683961) (lf 1153055656032239652) (lf 7986683961) (lf 7986683961))) (node (node (lf 12819095695) (lf 963870386754863158) (lf 12819095695) (lf 12819095695)) (node (lf 1548467) (lf 7379481350381815316524) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348688) (lf 17181139024) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3318163) (lf 1153056759033544792) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335525) (lf 13422362652) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646727) (lf 1062934733338279944) (lf 1646727) (lf 1646727)) (node (lf 1049465172316979368) (lf 1153049057083326472) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887652997286160605194) (lf 3441021) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4362461225) (lf 116560447045686) (lf 4362461225) (lf 4362461225)) (node (lf 64327403610133) (lf 1044920335634071572) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 1107967979624726550) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645083369476) (lf 92369915805724) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65424633258007) (lf 1144046255204073500) (lf 65424633258007) (lf 65424633258007)) (node (lf 123159866687688) (lf 1098969578946330662) (lf 123159866687688) (lf 123159866687688)) (node (lf 2072701) (lf 7969876246530466807864) (lf 2072701) (lf 2072701))) (node (node (lf 352291) (lf 1144031961552699459) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 8265096202707324796972) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 1099005862830047336) (lf 843843) (lf 843843)) (lf 3195149))) (node (node (node (lf 2617319431) (lf 3359063) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 123155906297886) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 747682759690207244) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873069) (lf 8707691942095406694412) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961448981879765196806) (lf 783705504496336912) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11215908652483279650832) (lf 131954818023496) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 134705007206597) (lf 1044920335768289302) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513849524) (lf 7231952429390097743908) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10256777044239291965446) (lf 1134993975838007326) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968320663) (lf 6420241649148895789096) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 138001058218040) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 9076861034940148318264) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499013) (lf 123154966773776) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 8855446057362144362542) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 138005219033198) (lf 7315726437) (lf 7315726437)) (lf 3375389)))) (node (node (node (node (lf 548871) (lf 3391789) (lf 548871) (lf 548871)) (node (lf 127005875314855) (lf 7084333429808762830864) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325151) (lf 9372026963314640552008) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041038983332) (lf 738665111048454152) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 79791760605864921497911300) (lf 3178857) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 109962706092076) (lf 130303739076749) (lf 130303739076749)) (node (lf 14765555852) (lf 140747891376140) (lf 14765555852) (lf 14765555852)) (node (lf 13503584177088541540398) (lf 828740402130911246) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 44531361898509) (lf 12080021539) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638464533) (lf 1008893184392282140) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967054551) (lf 972867689868099620) (lf 14967054551) (lf 14967054551)) (node (lf 135805189939383) (lf 1107975676206120996) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269899) (lf 1144008874291871788) (lf 1269899) (lf 1269899)) (node (lf 106115288719529) (lf 9297969753449839362088) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843423) (lf 140754334285892) (lf 1843423) (lf 1843423)) (node (lf 141304224555201) (lf 129749754937424) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 7896161305839299887120) (lf 57728185999399) (lf 57728185999399)) (node (lf 11953868501719538221060) (lf 747682759421771784) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7584161865) (lf 7969876220142187741192) (lf 7584161865) (lf 7584161865))) (node (node (lf 1006739467) (lf 3162487) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 139649654702126) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 137998239645710) (lf 5839167571) (lf 5839167571)) (node (lf 16175169768) (lf 1153049057888632852) (lf 16175169768) (lf 16175169768))) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 1144009971319816220) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 882796796832153638) (lf 5973401673) (lf 5973401673)) (node (lf 7047159865) (lf 8560118003799113007142) (lf 7047159865) (lf 7047159865))) (node (node (lf 15100797073) (lf 1144014371850010678) (lf 15100797073) (lf 15100797073)) (node (lf 1564851) (lf 8264952087519248678956) (lf 1564851) (lf 1564851)) (node (lf 17248821471) (lf 1062968269717995608) (lf 17248821471) (lf 17248821471)) (node (lf 3416479) (lf 9076897090125446414440) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 3244363) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160359) (lf 16107044892) (lf 128105521160359) (lf 128105521160359)) (node (lf 1761415) (lf 1098963530357309448) (lf 1761415) (lf 1761415)) (node (lf 7449976939) (lf 1152999579327774732) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731940491) (lf 3383707) (lf 9731940491) (lf 9731940491)) (node (lf 7583834159) (lf 138550679928886) (lf 7583834159) (lf 7583834159)) (node (lf 102762974726248130400632852) (lf 85222084165652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 9076861016248450646038) (lf 7852433461) (lf 7852433461))) (node (node (lf 116558232961156) (lf 116559171977244) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107957927) (lf 9371702681051725103134) (lf 101717107957927) (lf 101717107957927)) (node (lf 778323) (lf 140754334040102) (lf 778323) (lf 778323)) (node (lf 14020088513050138345532) (lf 1044936275599687736) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1400995) (lf 1144052854756982908) (lf 1400995) (lf 1400995)) (node (lf 4094074909) (lf 8855446056262632734764) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 140754334580840) (lf 1892581) (lf 1892581)) (lf 3162383))) (node (node (node (lf 9597689991) (lf 3359067) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 94569274638376) (lf 15772000427) (lf 15772000427)) (node (lf 14564270277) (lf 882790748511567884) (lf 14564270277) (lf 14564270277)) (node (lf 16175177957) (lf 140746884251660) (lf 16175177957) (lf 16175177957))) (node (node (lf 96216999387271) (lf 963859940119330832) (lf 96216999387271) (lf 96216999387271)) (node (lf 11216124835160998084624) (lf 123159530176596) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 9003002018649834406084) (lf 85222218383382) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 828752498772082724) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 783718705078321192) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 7822194198753371848744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820701) (lf 140754334187576) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544365527102) (lf 1044942872669454404) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412526040113757855906) (lf 819734300642738192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523358271) (lf 7822239241346715402292) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 140754334679156) (lf 7852630117) (lf 7852630117)) (lf 3522845)))) (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 8486322024707362447522) (lf 8855220860888101011472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1441187619047702584) (lf 9372026969911710318676) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274535) (lf 1153011673687425032) (lf 7047274535) (lf 7047274535))) (node (node (lf 110510650499207) (lf 3342697) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062952877763674252) (lf 131952938975276) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1826959) (lf 747682759824424974) (lf 1826959) (lf 1826959)) (node (lf 62129856946257) (lf 972855592220295182) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1140957193) (lf 12215148598) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337380) (lf 900812289282998300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 1062939682415673380) (lf 135804250415255) (lf 135804250415255)) (node (lf 1112522164304265398) (lf 9002983975657512042532) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10478164998020038606860) (lf 1080959579020197934) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 105565532897448) (lf 8855337967672552390696) (lf 105565532897448) (lf 105565532897448)) (node (lf 17114587351) (lf 138004279394384) (lf 17114587351) (lf 17114587351)) (node (lf 1157564759124213952) (lf 134148204118096) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (node (lf 7046766629) (lf 9298239956233342550032) (lf 7046766629) (lf 7046766629)) (node (lf 14295834821) (lf 882790748243132424) (lf 14295834821) (lf 14295834821)) (node (lf 132506789404841) (lf 1044909887320621064) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 96218677297294) (lf 116560312827956) (lf 96218677297294) (lf 96218677297294)) (node (lf 14295916691) (lf 738675560972320788) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 6125057705276382412822) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161436819) (lf 16107044899) (lf 14161436819) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 1135012667535654940) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288969) (lf 972868789379727398) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338057388088) (lf 1044926379995037734) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 15033680016) (lf 1080969471201927232) (lf 15033680016) (lf 15033680016)) (node (lf 1466539) (lf 9297978762848117375020) (lf 1466539) (lf 1466539)) (node (lf 17248821465) (lf 1130537661385048152) (lf 17248821465) (lf 17248821465)) (node (lf 3383707) (lf 140753998102638) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 94568603549726) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852101) (lf 140747891343368) (lf 48933703852101) (lf 48933703852101)) (node (lf 68727060930667) (lf 6789140486433576091660) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11611021453) (lf 3539327) (lf 11611021453) (lf 11611021453)) (node (lf 7583670313) (lf 117660629778496) (lf 7583670313) (lf 7583670313)) (node (lf 117112149942421) (lf 140754333892628) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576181) (lf 7231871364596804927524) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 756694358199435294) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 7379481342685233922078) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 138001057972280) (lf 2056413) (lf 2056413)) (node (lf 141304224719037) (lf 8560262128882793775160) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88253503491431971867082756) (lf 94567664025616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107741) (lf 7379517380278345973806) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 1108015258624950299) (lf 1925351) (lf 1925351)) (lf 3178773))) (node (node (node (lf 10134610055) (lf 3539291) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 105564391079976) (lf 1417261) (lf 1417261)) (node (lf 14564270217) (lf 972862741059141644) (lf 14564270217) (lf 14564270217)) (node (lf 16175177901) (lf 6051207674188580175886) (lf 16175177901) (lf 16175177901))) (node (node (lf 11745239183) (lf 1144003925214478352) (lf 11745239183) (lf 11745239183)) (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 140747891458070) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 882795692287361060) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782145159) (lf 1134999476013858856) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953558581) (lf 6641611585233067819048) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 1130522266879852612) (lf 16980386013) (lf 16980386013)) (node (lf 1153061709118619838) (lf 8560262135479863541828) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1368103) (lf 7379409277394614468624) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 9298059832039456702516) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 630578719991365640) (lf 7852564517) (lf 7852564517)) (lf 3490079)))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 9297969740255699828752) (lf 1384489) (lf 1384489)) (node (lf 17248559293) (lf 129752774959212) (lf 17248559293) (lf 17248559293)) (node (lf 13208400242012188368934) (lf 8560036922513145774088) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 110512261177481) (lf 3211631) (lf 110512261177481) (lf 110512261177481)) (node (lf 3154468903) (lf 100067235512366) (lf 3154468903) (lf 3154468903)) (node (lf 62127843385361) (lf 1130511268139532302) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211025) (lf 738671708118220820) (lf 7584211025) (lf 7584211025))) (node (node (lf 9731956877) (lf 13422362659) (lf 9731956877) (lf 9731956877)) (node (lf 134702322573477) (lf 1144006672784883740) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804653068439) (lf 1098968479434702884) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986913369) (lf 9076843009546522525732) (lf 7986913369) (lf 7986913369))) (node (node (lf 10551960965571011592206) (lf 963869287243235380) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1007679) (lf 8855446054063609479208) (lf 1007679) (lf 1007679)) (node (lf 17114587295) (lf 16845226064) (lf 17114587295) (lf 17114587295)) (node (lf 3195139) (lf 9076843038133824847960) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 2483134469) (lf 2483134469)) (node (lf 3825541129) (lf 11677319196) (lf 3825541129) (lf 3825541129)) (node (lf 14295801989) (lf 972862740790706184) (lf 14295801989) (lf 14295801989)) (node (lf 132506789159081) (lf 140746615816200) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 24740957888523) (lf 3219847) (lf 24740957888523) (lf 24740957888523)) (node (lf 3154485289) (lf 138550545711156) (lf 3154485289) (lf 3154485289)) (node (lf 1089988771796639890) (lf 1130504671472320532) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16577880275) (lf 8560027923010472411158) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190509587) (lf 16912449603) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772796951) (lf 1135023662652096540) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622493385) (lf 1062940781927301158) (lf 123709622493385) (lf 123709622493385)) (node (lf 2072827) (lf 1153049059096592422) (lf 2072827) (lf 2072827))) (node (node (lf 15033958544) (lf 1135023665269669972) (lf 15033958544) (lf 15033958544)) (node (lf 2056363) (lf 7822320301741961707564) (lf 2056363) (lf 2056363)) (node (lf 942181) (lf 1062977065811017832) (lf 942181) (lf 942181)) (lf 3260681))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044928033423917192) (lf 105563719991326) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933166948361) (lf 1130484879725854732) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792429613) (lf 8560027917512914272268) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 25840603766799) (lf 711647910458277904) (lf 25840603766799) (lf 25840603766799)) (node (lf 4362412049) (lf 139650862661696) (lf 4362412049) (lf 4362412049)) (node (lf 121510599237781) (lf 882790749182656534) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664330421) (lf 747687705479266340) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47830836371463) (lf 963857187447791646) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968418983) (lf 8265105202209998159902) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826971) (lf 1130531062167699512) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345131196) (lf 1044936276002537528) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 95119098552453) (lf 105562780467216) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685058221) (lf 8855337970971087274030) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 140754334613612) (lf 1925283) (lf 1925283)) (lf 3162391))) (node (node (node (lf 1237127) (lf 3440993) (lf 1237127) (lf 1237127)) (node (lf 7315234853) (lf 123156577386536) (lf 7315234853) (lf 7315234853)) (node (lf 128106595131529) (lf 1062934733606715404) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484269) (lf 738668409583337486) (lf 16980484269) (lf 16980484269))) (node (node (lf 96217938911367) (lf 10603749406) (lf 96217938911367) (lf 96217938911367)) (node (lf 16308953267) (lf 131956428636256) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254295) (lf 828752501791981604) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975031351) (lf 9002893903664964468772) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870385950048390) (lf 810742501865848876) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543159) (lf 7895990182247599030312) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 107762542297156) (lf 1826911) (lf 1826911)) (node (lf 141304359002353) (lf 1062968266563715152) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88859811120685952419553314) (lf 7379454313390888255504) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575599) (lf 9298113875234985246772) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 7969633025762309292040) (lf 15638241477) (lf 15638241477)) (lf 3309861))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 548869) (lf 548869)) (node (lf 96218610196615) (lf 7084324422609508073488) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114325175) (lf 9298113886230101524552) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 1153003977105915912) (lf 16443547845) (lf 16443547845))) (node (node (lf 40134926016521) (lf 3228003) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739125925) (lf 98967589650476) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832672909) (lf 1130537656284774412) (lf 14832672909) (lf 14832672909)) (node (lf 110621361578709332567834670) (lf 9076536752677232869390) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1187857) (lf 11677319203) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 139654889193596) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564384979) (lf 90170356006948) (lf 14564384979) (lf 14564384979)) (node (lf 140204310323415) (lf 1062939679261327396) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 253979) (lf 1008900885470511148) (lf 253979) (lf 253979)) (node (lf 4362543145) (lf 6715425583125804515368) (lf 4362543145) (lf 4362543145)) (node (lf 6376054815) (lf 1130538759554515012) (lf 6376054815) (lf 6376054815)) (node (lf 141304358772929) (lf 127550731649104) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 8855337954478412857360) (lf 2751782921) (lf 2751782921)) (node (lf 680003) (lf 698140414741495816) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 8560117987306438590472) (lf 16577781927) (lf 16577781927))) (node (node (lf 900812294115631238) (lf 3482023) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 25841409253391) (lf 123156980039726) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716473473078722576) (lf 1130531059349127182) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419347177) (lf 9002983966861419020308) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1543675923) (lf 14227767363) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 819750793317302300) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 140754334023716) (lf 5973401685) (lf 5973401685)) (node (lf 7852597337) (lf 1153056755543883812) (lf 7852597337) (lf 7852597337))) (node (node (lf 14966579343) (lf 1080963977066709046) (lf 14966579343) (lf 14966579343)) (node (lf 1548459) (lf 8855220876281263800364) (lf 1548459) (lf 1548459)) (node (lf 1585320401457315920) (lf 17181925456) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326211) (lf 1062977062791118952) (lf 3326211) (lf 3326211)))) (node (node (node (lf 78582687194285503361908741) (lf 3408201) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 92919941079177) (lf 14227767324) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503909065) (lf 1130533257969762312) (lf 15503909065) (lf 15503909065)) (node (lf 1080992019110232232) (lf 9076861008551869251592) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9887652997285959254020) (lf 3506557) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3154452497) (lf 117659958689846) (lf 3154452497) (lf 3154452497)) (node (lf 51132995510293) (lf 1130531059751780372) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329415221) (lf 140747555340310) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117110136283283) (lf 94568939094044) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 1144052852273938460) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866671304) (lf 1130537658029604902) (lf 123159866671304) (lf 123159866671304)) (node (lf 14020088513050675347548) (lf 8560172056890246201400) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 417827) (lf 1135030262339436640) (lf 417827) (lf 417827)) (node (lf 4362575901) (lf 9371900847131911159852) (lf 4362575901) (lf 4362575901)) (node (lf 876579) (lf 1130537662458789992) (lf 876579) (lf 876579)) (lf 3244301))) (node (node (node (lf 1543626759) (lf 3408215) (lf 1543626759) (lf 1543626759)) (node (lf 3154485291) (lf 131951999451166) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 1130494775330652172) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484331) (lf 8707745985290935238668) (lf 16980484331) (lf 16980484331))) (node (node (lf 87420906365067) (lf 810737552788455440) (lf 87420906365067) (lf 87420906365067)) (node (lf 11216124835161132335144) (lf 138551887888456) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 121510330671253) (lf 1130531059885998102) (lf 121510330671253) (lf 121510330671253)) (node (lf 1103514964915290292) (lf 828752496758816804) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84023517546408279781031942) (lf 1144003926154002462) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 6641602578033813061672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389402717) (lf 1130537659237564472) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529118) (lf 9076897063737167347768) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125906229502117) (lf 131951059927056) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 9298167915131978907694) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 17181139054) (lf 7852597349) (lf 7852597349)) (lf 3391773)))) (node (node (node (node (lf 155659) (lf 3178801) (lf 155659) (lf 155659)) (node (lf 100617059360903) (lf 7379481334988652527632) (lf 100617059360903) (lf 100617059360903)) (node (lf 9371810785588483047582) (lf 9372081006510169096264) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892455) (lf 7969732104954111623176) (lf 1892455) (lf 1892455))) (node (node (lf 9740205152082650513412) (lf 3211625) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 846771849111306380) (lf 116559775957036) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15839297676) (lf 140754333827084) (lf 15839297676) (lf 15839297676)) (node (lf 13503584176538450182190) (lf 972855590743834638) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1140973577) (lf 12080930868) (lf 1140973577) (lf 1140973577)) (node (lf 64325255864357) (lf 1134993975837704220) (lf 64325255864357) (lf 64325255864357)) (node (lf 122610110881943) (lf 1130522264732368932) (lf 122610110881943) (lf 122610110881943)) (node (lf 1144050111280365782) (lf 140748494864420) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10478020865789331144716) (lf 819750800632234030) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288703145) (lf 7379517376979811090472) (lf 106115288703145) (lf 106115288703145)) (node (lf 17114603743) (lf 118757658394704) (lf 17114603743) (lf 17114603743)) (node (lf 141303419248833) (lf 1099008059235991632) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 729663413244969092) (lf 3408193) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 57727112241161) (lf 9298113855443775946768) (lf 57727112241161) (lf 57727112241161)) (node (lf 11953940559313576148996) (lf 1130494775062216712) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584161833) (lf 8560172030501967134728) (lf 7584161833) (lf 7584161833))) (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 105015105872015) (lf 100067638165556) (lf 105015105872015) (lf 105015105872015)) (node (lf 102158438002440724053245970) (lf 1130537656418992142) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17181843692) (lf 9003074038853966594068) (lf 17181843692) (lf 17181843692))) (node (node (lf 14161191059) (lf 15033172003) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 1080962874132037660) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332425) (lf 1130511269750145062) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693418338862825560) (lf 9076626837863919976486) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 15101075615) (lf 900825483422752832) (lf 15101075615) (lf 15101075615)) (node (lf 1564843) (lf 8855247897879028072492) (lf 1564843) (lf 1564843)) (node (lf 141302345474265) (lf 1130533263338471512) (lf 141302345474265) (lf 141302345474265)) (node (lf 3449251) (lf 1153056760107286632) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3260747) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 16912449564) (lf 128104447402121) (lf 128104447402121)) (node (lf 1892487) (lf 1130537656016338952) (lf 1892487) (lf 1892487)) (node (lf 15906726059) (lf 6051198665889813790732) (lf 15906726059) (lf 15906726059))) (node (node (lf 11610988683) (lf 3408255) (lf 11610988683) (lf 11610988683)) (node (lf 7583686673) (lf 139650191573046) (lf 7583686673) (lf 7583686673)) (node (lf 119311307530437) (lf 137998642298900) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329169461) (lf 1153055655092715542) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 116560313360530) (lf 117658683621404) (lf 116560313360530) (lf 116560313360530)) (node (lf 135802102669491) (lf 8264916051025648255006) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608356753915930) (lf 882806692436803640) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852565098911132447113276) (lf 1062950674377605176) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1466531) (lf 9663905808) (lf 1466531) (lf 1466531)) (node (lf 8389107765) (lf 9298167914032467279916) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 138004547879020) (lf 1925349) (lf 1925349)) (lf 3211535))) (node (node (node (lf 10134560903) (lf 3391835) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 95668786282536) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 1130511268005314572) (lf 15638012101) (lf 15638012101)) (node (lf 132507057823917) (lf 8707836057283482812428) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956871) (lf 1080953530431176720) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 131955623329876) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 137998776516630) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800691) (lf 9002839860469435924516) (lf 8523800691) (lf 8523800691))) (node (node (lf 100615985488007) (lf 819747502097350696) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 8264916056523206393896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 107762542051396) (lf 8389369885) (lf 8389369885)) (node (lf 115457101795695841518534718) (lf 1062957271447371844) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412490009117514285188) (lf 900799095143366672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309039) (lf 7822284277342989189172) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 140753998405750) (lf 7315693637) (lf 7315693637)) (lf 3359007)))) (node (node (node (node (lf 548883) (lf 3195187) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 9297942718657935556624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575609) (lf 9372026971011221946454) (lf 12953575609) (lf 12953575609)) (node (lf 7986864231) (lf 6789149491433807593480) (lf 7986864231) (lf 7986864231))) (node (node (lf 110512261111943) (lf 3244397) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707709974640019669132) (lf 138550008840236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1818766) (lf 1130494775464869902) (lf 1818766) (lf 1818766)) (node (lf 7584211053) (lf 9076861011850404134926) (lf 7584211053) (lf 7584211053))) (node (node (lf 5435957261) (lf 12214362166) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337364) (lf 963862685005709340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650899) (lf 1130533259848810532) (lf 16577650899) (lf 16577650899)) (node (lf 1144050110474928310) (lf 9076770951952484466724) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 85837127663780156267462668) (lf 1135002774548742190) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105565532881064) (lf 9298059825442386935848) (lf 105565532881064) (lf 105565532881064)) (node (lf 14967038111) (lf 129752774836304) (lf 14967038111) (lf 14967038111)) (node (lf 1157564758318907584) (lf 140753998102608) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 10603446300) (lf 31338833158153) (lf 31338833158153)) (node (lf 15369576645) (lf 1130511267736879112) (lf 15369576645) (lf 15369576645)) (node (lf 132506789388489) (lf 1062924286098538504) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476787339) (lf 3506553) (lf 11476787339) (lf 11476787339)) (node (lf 104465350082702) (lf 117659824472116) (lf 104465350082702) (lf 104465350082702)) (node (lf 16309215443) (lf 1130493676355878932) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 7231862349700968775702) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 16107462768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 1008916274136809500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509781) (lf 1130522264866586662) (lf 123709622509781) (lf 123709622509781)) (node (lf 1693417238545760312) (lf 8560262118987189125158) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 15033958558) (lf 1135017065582231619) (lf 15033958558) (lf 15033958558)) (node (lf 1466523) (lf 7822284272944942678060) (lf 1466523) (lf 1466523)) (node (lf 1153045214564942040) (lf 1130538760896692312) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178761))) (node (node (node (lf 11074183301) (lf 3244369) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160329) (lf 95668115193886) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874309) (lf 140754333794312) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478765) (lf 7231862344203410636812) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11610988677) (lf 1335363) (lf 11610988677) (lf 11610988677)) (node (lf 4362444817) (lf 123158187999296) (lf 4362444817) (lf 4362444817)) (node (lf 134704470319253) (lf 738675561106538518) (lf 134704470319253) (lf 134704470319253)) (node (lf 134706483601589) (lf 747687703466000420) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30238650327059) (lf 783713201077731358) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669479) (lf 7822239229252087496734) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 972878684984377400) (lf 1810587) (lf 1810587)) (node (lf 141304224653533) (lf 972878681964478520) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88255274378863047984037892) (lf 95667175669776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559221) (lf 7379562416274619760686) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 1108015261108060268) (lf 1990887) (lf 1990887)) (lf 3195157))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 3020251173) (lf 109962437656616) (lf 3020251173) (lf 3020251173)) (node (lf 15638012041) (lf 1130522263121756172) (lf 15638012041) (lf 15638012041)) (node (lf 16980484325) (lf 6125057700878335901710) (lf 16980484325) (lf 16980484325))) (node (node (lf 96217938911371) (lf 1335324) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170899) (lf 131955757547606) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 140754333909014) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986667575) (lf 7969876235535350530084) (lf 7986667575) (lf 7986667575))) (node (node (lf 819742003734659206) (lf 1144006675268616232) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339772813353) (lf 6715398561528040243240) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810645) (lf 1044942876092203076) (lf 1810645) (lf 1810645)) (node (lf 9445881521099733975230) (lf 1153049061109858372) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 56628003282983) (lf 6346436645261274316816) (lf 56628003282983) (lf 56628003282983)) (node (lf 8523341871) (lf 9371846808334429126708) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 7969624018563054534664) (lf 6778560549) (lf 6778560549)) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 9371756716550672252944) (lf 2751782949) (lf 2751782949)) (node (lf 17248559289) (lf 698134917183275016) (lf 17248559289) (lf 17248559289)) (node (lf 16577798375) (lf 1153012773199069192) (lf 16577798375) (lf 16577798375))) (node (node (lf 756683911430455428) (lf 3244399) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449468971) (lf 105564793733166) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192721) (lf 85221681266702) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 8560027921910960783380) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956873) (lf 13423108168) (lf 9731956873) (lf 9731956873)) (node (lf 134702322573461) (lf 819749693805658140) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577650839) (lf 1130537657895387172) (lf 16577650839) (lf 16577650839)) (node (lf 7986913337) (lf 1153049058962374692) (lf 7986913337) (lf 7986913337))) (node (node (lf 10551960982613777399830) (lf 1135006073083625524) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 417835) (lf 9298167911833444024360) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 138005084799056) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 9076861052532334362712) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (node (lf 7046897705) (lf 12080021532) (lf 7046897705) (lf 7046897705)) (node (lf 1026937276696404100) (lf 1130522262853320712) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1080992019110461640) (lf 8560262102494514708488) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 24740957921293) (lf 3375485) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362461229) (lf 139650057355316) (lf 4362461229) (lf 4362461229)) (node (lf 1744981) (lf 882790749048438804) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 738672809643114518) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004465157) (lf 17046683683) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772698647) (lf 1144030862041055260) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008925627905638600) (lf 1130533259983028262) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2089211) (lf 9076861025044543668262) (lf 2089211) (lf 2089211))) (node (node (lf 1335331) (lf 1135024764781297750) (lf 1335331) (lf 1335331)) (node (lf 2056347) (lf 8855337969871575646252) (lf 2056347) (lf 2056347)) (node (lf 827459) (lf 1130533264412213352) (lf 827459) (lf 827459)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 109961766567966) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 698140415009931276) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429734148749317144620) (lf 8707601870102859120652) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 25840603750411) (lf 756694357259911184) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583834153) (lf 116561655005256) (lf 7583834153) (lf 7583834153)) (node (lf 134704738771141) (lf 1130511268676403222) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705544077493) (lf 9002758795676143108132) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47832447049751) (lf 1080953531370700830) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418967) (lf 9371909846634584522782) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056403) (lf 1062950677531951160) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345000124) (lf 9003056044246666379320) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905692598437) (lf 109960827043856) (lf 125905692598437) (lf 125905692598437)) (node (lf 16980091061) (lf 9298059828740921819182) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 134150821412974) (lf 1990819) (lf 1990819)) (lf 3211543))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (node (lf 7315234829) (lf 131952670539816) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906121) (lf 1130533258238197772) (lf 128107668906121) (lf 128107668906121)) (node (lf 9298240007368016167084) (lf 7969732108252646506510) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671480967) (lf 11275624488) (lf 10671480967) (lf 10671480967)) (node (lf 16308920467) (lf 138553498501216) (lf 16308920467) (lf 16308920467)) (node (lf 65427317907479) (lf 1130504672546062372) (lf 65427317907479) (lf 65427317907479)) (node (lf 113039213249465437307715638) (lf 9076680879959936892964) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 963870386419851398) (lf 819749701120606252) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3825655849) (lf 8264925063722461151272) (lf 3825655849) (lf 3825655849)) (node (lf 6510338135) (lf 138001863524420) (lf 6510338135) (lf 6510338135)) (node (lf 141304359002337) (lf 118754638495824) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88859811084653856798556166) (lf 8855193839290336739344) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575583) (lf 9371900851529957670964) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 8559928836122088685576) (lf 15638241445) (lf 15638241445)) (lf 3326245))))))
set_option maxRecDepth 524288 in
private def p34606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b5c0e1861b068e080289bc62108e611442888f0d0a263ae40e5913706760d0c80c824d1dcd44de310847308a2144478685131d7213e40e591371dce093410b864705361a44784864d0c2e1a2289bc0630e3e058c7858017002a17ec31f86911e12193430b86850dde172a898c059226144d63119060a26700c401c80351d3a3bd427085fd226311e421f50ab83860cfc8558090a25f0a840ff512d824e0582895c5b50a8944a612f8a76a24f006c01284e1029944968908544a247049c74e51218b6a3c3a88fc039085d143e287850b0ac544764528688a237171c2e19119854607fa88bc67f0bb61b82172c42305d60b9434b82751e0e3c3c3a8867f0bb6445637084bf0859444e21185f3098210c2849c4712125444607a8e7ca21f1adc30385e0a21b130c218510b8a8e11042a051098c0e137c84a51078072023a882c34721ed440e01b80331cb1440643b87bea1ff01bc052436f8c4a01cc228436d86da0eb41b750fd8bf6191287dc067015a006283dc1c120f543e637082f90dc943de0e190e0a1eb0134879c073014943c60be817b003e03cc05050ef900a43b645787d0a1d7144c22850e9803e006c0bb50e7803605e2872c1ff21c742a404750e18c2a01ac10050df8386049c19f820102c6437640390db91421f8a86cc25721af11fc053433983c2052419ac339074a0cd286ac1870e7616041fc876b1f7a067a80cc07f2031434e2cc877282ff102c813417b82fe00940bd41eb8392014c0f546eb870e2ac2372c6eb0ba21b92868c60b03e5433e05980d8a19b1adc37150cb8d6e432630386e2a18f0b6c52a50c5880a102410d50c388060d9a860c12b02f10a06415889483af070401e828103ad42fe0598104a17b02cc01750bb8e7e1cf43ca47178d6e1b9a389c7130bae1c5a85cc1cb216f189c10d50b587fa40ba46ac8d510530e8441c8828904722d441150b38dee1bcc56750b189661b0a454c8bd115109ae0e6826b005d3e861a082009ecf009c2f04f5b9ece1ca43938f5a9ecf3d9c3968fa0a15f0bd41e050ad8e3e1c747aa50ab840242a641b87b6943b42a450e86c9143542a636586cd145d429e04687f98ff222f43dc4813915e204a852c63103fe428e41b888ca14322ec407509f91761eda84ec269056133466b3830d19a1426e3648b8aa133132c84bc8c510bf22d442f509588f6424e027843ea12317843a086bd0ac5230623c863e8e8f15bc3a387ad91821eb4847c87b0b451d1e2b7874691670f1c20a47af8f5e22ca846c3c90e91422e211842ea113155c2464b8f86822e3a843c1c103ad1d2639c8748a10b01bc05047478e721d1a841c9e313b6057c4e8507d8e8241f2840c4230bd2115c217507f8f8e1fea83ec6b90ac541ee18685eb0082076283cc269016e041283bc6dd0ebd41d6095814ca0e716742068778a0e315dc21a848ca0df1cfc2ca870b0eed1b4e36c86d30bc11d9e39d86f30ecd41b643f8881106941ae2c7873f0f0e41a620087788a0b141480987f28ec306142d184c50325054e2bd8760829f053c00f8152815307240268609064e09440f840a78152006c053479f80321e7c3ce50678b4a1db4832c8cb10f1418e205877aa0c3072c1aa824d0431417e2f581d68fb7101c3ba47a58f4a1f6a82ec51108a1416e26984e50ac5416617e83c0a0af15dc248505585ea0da2829c1a3020a00a40bc50518b6a06ea827c12b02f91dee39f877aa09b072402d802ea09712c42b150498aee158a3ebc8bd0fad411e446889b9176226a655ccad1956158a822d03f111d410e43b8840a083068c0bb8029020940fe45e87f8a07b1adc38a47ff86060e423d4c7a90ffd02e60c680b8a077402c21850398c520aca819c1dd005d1fbe81987ee8f6b1fbc3da88790b4940de0e5821aa06b040c15b5033919a21e2818c103205f09a415b502d8aee13ba815c1af146d40a680a85a4a04f1cfc2cc8778a04b072c314821aa04720fc3e3c8af0f8d1f6645087d8912f22bc44b50218d6e1b8280fc5730919407639e8760a03722f441e50198c520862432c8cd10c9405e3f3887a901b230c40650159f8621ea435c88110d5404e3d78868a023210443b87fca01f15ec249500d87b23fca40fc81f116a1fa23bac73f0ee9402e41e88bd111d283e17182cd141d402636583cf0e95401e40f88b51189401613482b2a007187c31f46498b9a1c42323c6470b9a1922177c28f078207441778314a0031ec44634fff8176194c7f94ffd829210f427b4fdd87a23f727fdc8cb117d3fe67e18fed879a3fb27fbc6cb15653fd60e681cf07813fce13482949fab3f5451382d7177d3fc616f82dd144d3fbe39e83e10cfa1d8a7e7c7391f9d3fb639c856f0d961d2a7f5cfd308293fa641787e791861f9a7f3c1db07ba0a3a7f2c82f103b230c40e4fe38a4e12b42664fe181ae079414b4fdf887a00ba7eec56f0cb61d327edc2f51fb309a41ee83c09faf06142b781929fab0b641718a089fa73f0c4174fd187062aca7e7c56f0e953f362fd863e9f97181c21f4837917620023d9c7b3106d3f2620583fd0f253f1e095802e9f8b12c42784fc3918623027e0c82d1f7f23343f74fbd91a61fd644087f4919723344654fbb81760a527dcc3dd05211fae46588cd10591ec63d887ea8b5306142b483c70325169e2d485490b4d3ede32883bb0ac5) (ReplayFast.packedGroup 6 0x1adc2f091531d3a130c2165153821e39f408380510cd2433a8a8d1150c42178c23984d721d611443228f0d1d7213e410e80630686023c3db88bb0fba454c0b18f070e3e049c2f78f0b1d3a3bd4271913086c7138427183631de9452628a835902f544fe19484e30dcd446e1ac83949f43070c7d05115a2c2440a872c341067e44fc78640838106438e08a8e588213193432f40838212020c88d48a38652053a274c12702c5020e31181cb0212087410c833b042e100c0418d0b1a0e08f416e810f1dce39f48308357069a02cc1568eb91e1a0f0420d84e91e06452427e883b11761f740b18125024e445401744e988e62b42084c4e91e1a1884084806500c63b5c75c906121d63b9c40ac7251e0504262748f0d020e228c76b90e51cb2440c0848e7d22f23ae4871861b038607fc40a8200a1cb45448b084e91e1a228c76b861b0386041c8bd8eb9034642fc14d90e4a1d71884875517ba2c245e630d81c3068e45de8718200a2eb16c426e85469147045472c88a322c318846858d07006200e401a8ef51d3a17f4237843f090e114426a913c9147228c8a850eb88e643aa451c1151cb2072c6858d070166125445185fd00aa11bc21f8487005e12d42b15151821e39f28a4c0b30c42452477a805508de00bc22884950972148240ac33b05364102274c815022a39648b884d71e06458476b9151038601948a284891dea13a4420917390ee202438b81fea2c320548b881151cb2043c73e81071a16341c0d38ef5229220f445e87b922c23ae4031808ea2c30d9428f9160834f069c8b55171822a396401c84891de945be2438562a2bb17f48ae48158c3e342c683810f022a39f472c881500723bd42378451090e450e24a85170ac5205640a8ed700ca450c0475161834605ea8a8ced700ca020412c916b1147023c4518ef4a27b164c2b1513989923c2a88ac0511d3941762d58544902b3c1c30f81cb102a08648b583651dea3ae401c8063011e228e3dc88bd107a452240ac1cb0c3e041c6858d07021e045473e8e59034e3bd401c9149108220f443b88bd11461ee404780631d720d9428f821b0e260a6c78487650c9a1a5c34541a78bfa11bc0d344d78c3e11cc82e41a78166072c02a843f005e121c25a85630b26069c85f8599040a1c4a172cf0509ae0b9488d82e5043a178c31187598c8219142378ef50bde452c78343638be63c2a172c5c10b720d8c2f1913d22a23c0c31082e5229e456477342e58b72170417283639dae01948b042e5a27a455c8a587bf10ee20543dc88bd107a072c2f1913d22a23c0c3108d0b1a0e18fc2378ef5007217cc78586b70bc2193c784875906ba409489c87110536145c28d840b05ca1de42b18411229a1d442b8879886bb0d741b183c08eb3178c2df875922294546310847322a144f62f185c10b723c1c2f685ef1e163bd48b5916f1e0644f4786917300ca45c476b517381221efc43b880922e2451c76b5171849a1c94773513d8c4211bc22885930c7e342c683851709cb1adc2b186af09ca44f28b7c46f09be10fc02a849122cf15cc2a344d79e0a459c26b464388de190a8b6c1cb043122b645d88aca2cf446c10e916b1dea188411e8ee720c2459c75c516b8c4211bc8b4c5fd0c89459e03184230072022c8b2c7b9085f22f441e842ea223038488851638006038288dc2271dad135e782911b09ad45562208a76a237188488d8f0d22aa3b9c8a78ed70386019430d91618122457e3df88771012451a8a7c5f9229d3e8630d8fa0a2ab4554781911b22b31c94786515781220004049511ba2aa3c0c31085f922b23b5c03280910f721f043df88bd105621dc41e88a51012455c77384e91dea11bc31f86911e12186488d82a30d114576237863ea2b318840e591591dce09348adc357043145668aa8f0322b2000403180931d721ee428f8365117a20f489c5159a2aa3c0c04887b9117a20f48abc6210bf21cac7878f0b0d4e453431f84bf08de3bd4211803908614556310847322a717e48a8d14b0c7d453e126914b0c81453635b87510dc1452e3538f0e89af3c1426b8ed700ca02448a1c7bf10ee20248a151498846447a8a3c1ff228b0a8c784514380ca070c7848619223113a621180390862444c26184e91e160ca474e5141854239f289fc51f1d7144ee0e1913784021c5e30c8f0889af3c1c89b8f030c42072c26b8ee720c2093475c821900c60cec1ab80911e1a1ee43db84fd117a22ec41e87dd02c6005c002824d0c421c7478590fd08de10bc77a44d783963c1c26b8717204944e631084510e2a11bc35b8ef50c963c2a38bcf07226e3c0c3108d0b0e4a1cac7868f0b0bf61adc2f082710ca1192e01c911289d300e42189113097e3c2c2fd871689af0cec89b8f0303961884392872b1e1e3c3478583650bf61adc75c85e100c602443dc87c10f6e22f441588bb107a22943ee864b0b8a135c0b184f92276114401c913889af1adc6858d07024a049c74e84e909ae1a1628b851b0ac5135e35b870f0ee2158c26b84bc8c97192c7868f0b0d6e17ec78786211a16341c34284f90a2e146c0b181271d3a158c274c4e9227b1d4c37046858e1e1d9478486970d0944ee31084f90a4e1144218913988de3bd289bc62108e6114428985111d723c3403180910f721f043df87b7117a20ac43b88bb110a229440487dd226e)) (q (ReplayFast.packedGroup 6 0x186c100880711421f8c40088bb0f6e114c6858d0709fa058c002812701123a7408780591cfa10fc27384d50fa312542b140158016070c03285ef1e1a186c100880111761edc7829133002a002c0e180650bde0596786861b04023c148758eb90c42020c22984510a0e164c27c9133100e22843f1880111761edc00580651a16341c0448165020e06642b18573036917be04184531e0a188400580650386221475c889d1e06117477a85ef00f239f415081fb1002201440388bb115e22843db87d10fc61f822f7c08308a63c1431088851d72002c0e185ef0fc622844039136913b002c03281c31e0a135c10c8079228207ea442c07d0a3e11423f0c08308ba3bd400580650bde01e473e810f0542458c04445ef9e0a188404184531a16341c22884f90b26145c0b1868f2245086640088bb0f6e002c0328f0509ae44cc00ac0791cfa043c044400b9dae0054706821b1e0a18840418453049a43f4785807f039608641ab8f0d0d6a085c14d85c10c8e19142f78ef50d2217e42118f091e0e185c3268689113a229445e882b110a1f4c2e5800b00221c7478190d9020e444200ac07f1e0a188410d90611d72018c0418453049a43f478581cb04320d5c78686b50676085c14d845109f245ac32386450bde3bd434885f908463c2478386170c9a1a2444e889f117a22bc44287e1002920562bb84f08437437c7818ee704362052272c06b03860a840fd8805100e22bc45087d10fc6058c8be800f01c1086e86f8f031dce456478285fb1e1e086c76b8f050c42020c22984e500e6114428f8eb900d6191431f8691043a3b9c872913b22d2447286fcf0509ca01cc26b8f0d1dce465410d8ed71e0a139403990eb1d7201ac26b8f0d0c42020c229845109f23b9c2fd90fd0c7e087486f8fa11d3a20048a988bb020e203c8a5811f2281464e19a8311155d1a3e02c843f09ce158a272cee71c1a3c148cb807d00f2464c2fd8f0b09ca020c78285fd1dea117478185f91e0e17447738eb904363b5c19f8e7d0456019431085110e1e1d9478481c30c320aac3268201230e1a3a8c9c21b1e0a188404184532325465e10d8ee71c1a3c1404191971e161c7c78684d71e06117477a825922d5465e04184531e0a188410d85fb2327096432250678b02419a10dc08308a63c14310807f1dce086c12786450bf63c2c8c9872b1e05464e782808308a6188432285fb1e163b9c26b84e58e3e3c3210dcee71c1a086c7068f0322b23c0c782808308ba3bd42298d071a16188403f84510b26457428b88150bfa072c2728663221d086e782807f1dce135c786821b0bf6465210dc08308a63c143108ee7047a01fc8758eb900c6135c7868343222a114427c821b1cfa043c04487b711761f343ee8163001e03841528f088437020c2298f050c423b9c03f90eb09ae3c3422885070b26342c6838563232a072c6858d072326086c15782ad20c63c3c26d85af0ea61b9487c879507ae0f028cac71f1e15464e26d8f0f0b5e1d4c87c836b07f6101c3ca5191882206ca8b4c6a722d1463e02780a4a273038444cc8bb0f992106457889e8cbf020c2298f050c8e1a4432285e30bf23c1c13f9139108221dc44c865ea31b428417450e38386438a8c5c04b0149462626f8542a30f202c41588a4904b17f441251398bfa3bd42f19139008610ca8c2c1a302f1460e0248e58a303047c8a9517f823e0282101ce9d22a6041c101517d821645f28a5c6910106114c782914b05d23c1c13f917d8eb239628bdc04f014145e610b913181ea029a412c4e122611c5e4668825074100562e5801502c5024622980a48107020c03c8e7d00e6383403f8ed700be089c08780910f7e21dc4048717225d4576310915ca2ef070c08782a122ae42a40fd51699e121934783512f8386089c89751618b1a16da8afc6b70e1d44e62fe85fb22723bd286fc21d049e3b5c035861b21bd454e02580a0902b1cac78540838106383440a8f04a2a3072c80c42038386048408f8e591cfa02b41508069040643bc07048158c4211dc228915121d6147c7818f0d102a3b9c12b90fd0e3a3c2a40ac62108ee11448a8851f1e1a43ac40a51518c4211dc8a8825721fa45ac32386451e163bd434885e30bf2108c78380a50062012c0248e9d1cb21324218884110ee226413f865f8cbe193478451518c4211dc6858ee722a63c0c48f872b0e4a3c2c7868f0f0bf61adc8a8863f0bc2093c3538ed71e12194415182711541454e310847709ae457c05290fd0096454a8afceb91dce3c341a1824f06da2b0a88ec80b1e1220ac30c82a3223913de025809e89e713cc2a984f6a2a73a747738f0b066a0c4455951519dce19143118ed7044a29da8a7c0490242027a871c1ff05d6428685088008eb3012409080a08b83188c127847d22d10b9602184c3024e10c40b1883b034f22ec3ee40839e0a0b940d386210106178c2e0821d0eb1170688a85c10b7217bc76b806522be023a2f7c621049a45ac77a85ef229e3c1a0d3cee7047a438c04191511e06069c75c9159222a18842e085b90a3e11442378ef50be63c2c35b871506760d9476b806522ed069e04191511e064454031808f0f721efc45e8877107a20248a98ed7034e45628a9c5c10b720cfc10041a7821e39f488a86210106178c2df81071a16341c0e581a71dea17bc2f98f071e16) (ReplayFast.packedGroup 6 0xd940be4d09869a0f02682c1c305461a6c852489fa14618c243bc04f08f643fa42ec1cb207520f643d8801918621723eec7510dc51f36303914d0ea212fc865830302891efe21185e922191a1e3138357207910c621184308403070c100421980f6072c1b290b6812718048a6400b9c1a002c0498219000a0904233915484331f34706800b01260014315825d04323ae428f85af8fba0012263c41f0365086600284670482018c2639157107a023c10c8e9c898f00143ee807f000a090423387c11056131c812829b114a225431480050e4e3c2c35b87111e121d94308869b0d0e14fe2dd8630898f00141ab87dc86c71efc00242198b5e00e477a4093800a3834005846704821f34049853f04323ae403e821b1dae0d8c40088bb0f6e20f474e904f06b21f7210dc1cb2239086629f800508ce090410d8ed70c2a0d8c4058801105622ec44a821886c7001430a81c30482451a10dc1cb20320d5c78684fd14f5024e3e680051c1a002c2338523048218ac12e807f0c52114424083631d720d5410d882b0f82413c74e8035098e024a41ec035011d086e10d800486c701fc0e5800508ce018c43b8e9d107a0d8a43bc063000a119c1208035011e20f63e0882b0437086c3eec7211e19086e452821a8f9b001400587bf8e5a3b9a26ac0fb005d0d8e02c80050482455c047810f220639f40598495005e04bc26a416184c629da058c1c32231002e7818e0d000a002c229845f1dea02c42888f0d000a1c6c7878f0b0b6a137c2a340b19e06002c229912480173834781800b06c63a740588ee7006a058229fc0652242072c76b44c780fa041c08781151cfa39640d19053016605ec0bc840306aa007c159826901b10586781800b1c1a001412088ff14ee448404787b9117a20f443b40b1806a3c0c00282410e521c8c7858f0d0d6e1444312871501623ae41b28ed700ca023c31287bf1dae072c1b29018816300148888035000a0904031808f0f6e22ec3ee87cd0f8220ac44a87b9117a20f40938f031a12341437686250f7e439476b8e7d0396406429f807f042e043c19d846d0536058c0b08ef50b0e108c2f4843101c212b426380b110d314042a78869116a21c21b1cf03001643ac77383630a223c34002871b1e163c3c44ec329083e0e5a1b1cf0321d63b9c706800504820d8c75c807d025605f419d835506b23b5c78681c30c2a01941008803117a20f443b889d0a8521de002846d1dea1f8621185e9223d0d8e002806306c63b5c3f085d70b9a189489f865f1e191f86002824122461efc046810f1cfa01e487287e1113e11b477a47bf800a185412087c10f7e20ac43b88951012439484f512380723bd4893846d0fc1448603280631dae3ae488ec3552031445630a912ea1d73c0c00290eb0a2244463918f0ca1d73c0c00287291e163c3c27185b50a81439603c800508a211b477a8f0921bf17a4308869b0c61427e8978e7ca0c30454046503b8c4e456a29fc0051a16341c39487231e163c3478786b70c4e1c3c3b88f090d362e543c1853f1e0b134426d856280170014315826304ba3834120800b1d7201ec1aa86290a264094228817b0536040c229846d033239f477a8061021e00e4072808d213e1f3244fc039000a17a4217c423085e223a1b1c07f0c521f8422983631e1a227c890910a913f001444ec4e30cbd0d8e0e5800504820d5c38990b702fe3c242da86110d360d8c2a047e19a16341c8ba84510f7b164c283856286c7001425f84e106c63bd43188423007240ea2d7c0590396342c683810f022a39f472c8077016600bc243812f2279002e7068063000a0904005845308da3bd421185e900724594047421b839600141ab90b70e260a6c3b28f090c221a6c346400b9c1a0014315826304ba002c19d807f0c52409422885930a22141c78690630436117c77a87bd0a8e342c6838f0f0b5e158a3dec00509be197e38d8f0a85030a043e0421b8dea2ba210cc7b7011e455c8b88f070bca020e35086308017018c00282411a16341c0058e9d006a049c03f862908a2164c27c850702c61f8c45087bd011e117c77a856309b2459a005c07f0c5200146858d0708a2164c28885071e1a002c22f8ef509c2151c2b9856280170014561838b071a081438d8ad115423c2c78782cd09c62b942a387890dc9001604184530436001470680731e0a095c8c58e9d22d63bd421186210cbe460c05240058016089c005806503863c14310808308a6001475c807d110a114488a90eb1e1a164c28c8f030c36117477a87e109aa17bc0ff4005800a0cec0058f050c42020c2298d0b1a0e0d1c78682191e06117477a85fd113a006c21f85770d0a1c5481e87130d7a13c42cc868e913b3c14041800500160d1c78682191e06117477a8065038618842298451222a164c28b87e109aa02248b987be89ab342c68384d48fc345140054219801601940e18f0509ae01e473e82191e120a8430c81fe802b01f487540059e0a00142fe8ef50072002c03281c3002a01e473e810f054207ec2f7c801117605963db8088802b020c78280050bfa3bd422e8f03001601940e184d702c90016005806503863c14310808308a6342c68385ef1e1a186c100880111761edc00a8f0308ba3bd40028eb900fa114488a85930a32022426ac11522de3962002c08308ba3bd400581c300ca))) (q (q (ReplayFast.packedGroup 6 0x93c03880a2a0d3072c0174e7d9cfa3bac1148ed2a0bf16e484547a1a1da1e82829c857107d3ff603988cd1ffa3bdc22b8f108f3f02b43cf50518c061242820c4eb1f953b5e76b8ef10e423baa81dc073119940ae2ce81a8a04b20fc42b86a509450d4e1a9801f00de05e4805c59b092d40268058f0a9ffb118422a8ef89f6f3c2c2f48043111e406c218435380de233403780a1014a3edc1a94fef8a562b821a9c107000a11443268d050c1e3bd41a98fdd8a8a16d43588ae486a7096c7ee83531cfe3a043908e869fbb3b6476d87211dc10d4e10e82a11e0606640bd835305722a827dbc00500de02840838121014a087468284510c1e3c1c784c5450b56125a783cf091e0e01a415081ff100a43b407080ad1cba118472d4f0f80d20a8430a81fe9e1b215c2534f0b8bd218c2784ce7f08c23a02783ced908c23b6a781c069054207fc87780e49deb1a9434e8f189dcf17e431f4ed78e4a1cb478e4eb988060da274ec0e121de07fa73ec23f044a3b6a72cc7d90031383642086889a0b18a422848cd8c421142461c0df0f3d1d862b487609183089c8bb48bd80ea43c2115c22b215522ee02890ea916b185468240838bca020a457c479231d229e03a9040914301d4829488b8e863eda444c07b1c19221e030911491030194897487f8e3642b243ac1c120bd21ce39e90768ecf16143b348718bfa2302437d02b148521b62bb8ffc832706140c9419b830e066a0d0c18703411d3e39c874e83ab07040ea41d9838207620cac1850329065e0c28196831f06140c74191830a0642215c423085510b6211842c8867108c219419f830e067a0cec187033907ee0e181fa83ff070c0ff41fd838607f23b4c73b0ed11dbe39d876e8ed71cec3b5485b8e723f7241cc73920111d2e39c874a8e9b1ce43a6476d8e761db23dfc45b0f7d1fb641c87ec904f2204413482b910221fa3d5c82b0f551e9e41587a68f9720ac3e547c190561f02425c8a71095187645a861c909322d4424481b9186206a1d0c8c307412136466884c9043233441047a391421e8a40bc8af102d215e457885685e722f417947c5917a1f123cdc8bb0f351876445861c8b9722242e54851910e172a2a7c8750a9d213e438854e909b21b42a7482790e6153a40dc86f0a9d12be42d84ae890721442414819909e120a40bc84d09050e8641383a085e7205c17947ab90360bca3d1c81905e5011e3d5804680331e8c00c47a18f4200623cdc79b00311e9e3d380189a171d4430091169a0f176c33f48a58396431244ac1c921a122163a090b083af17c40eb480b8e7e434a0a9c73d02a51f8e11c907a8fa71cfc8344137831604da361c7410d8509ce0e682728ee71cfc3b947778e7e1dda3bcc73f0ef1085e0e58216842b072c10a41f3839207ca0f8c1c903e107b60e481ec83df07240f742138396084a328c7430ca11d7e39e875e8ebb1cf43ae475b8e7a1d6a180c1cf060106a60c481a88ec71cf43b1479d87aa3f3a32fc59920c5193631288848b8f01ec89a45af880e41ba28dc73f20e5145e03f902489cb15ec7f74125876a0ebc1b4400b913220ea002c1250016001478185132249039e073802e86c716ec344400b801611d40028f0286b3092c10d4005824a001439687210e4e3b9c7868f0b0a3e0c7e312829986b240f2149c31f078108b63eb8144824b0494773800b000a08b485b8f02845b04941b1420385260e9c14c41258016049403881cb1d72001480c824b1e1a184c1018f03045a18a423a821723160294053829b22623a74018804f0092041c73e909f024e3bd472c80ad084603843e787d3117a20ac3ce88a521f6171c3448f08845b002c1018f03024a092c03881cb1d72019c73e862908ea45e2101c125001640642d741259d723b5c116806b000a1854005812508a611c477a85e91a0a3c220b3c06b038613a486e90e0824b059c781800b00d6001430a81c31a0e342c09283471e1a0dbc28d85170452158c784869b054607fc405882b112a229434485bb0c9a18c4783845b090a3bd2092c06b02ce3c0c888800b00e60014101821d21ee201c45087e309d2058c74e8125009602842728e7d01d603d4784802f05462422101d111001601cc002918b014a3a740278ef5084617a422d82e482cf002c0358073000a11d48528f0d068e08a487b880b100e20ac45088a50fc640ec78782031cfa059c8c08e9c82cf002c09381670332047c20f90508407002c00290a51e1a18541a3807308ea08a487b865f100622f43ce8203001611d403981c3024e1d648518e588cbf002c00284231dea442432f503b800a002c8528f0d0c2a3c2434d82a30de61a32116c00b1d723b5c03580052076114c1168f0308b63bd40279118a22344440055119800a002c039862b04b60292116ceb9001642941b68ed71dce0cfc002822d0c56096c539503ba0760d8c781511189f213f41b78f0ca21b013c23880a48f7f010c3df50eb8296439601480d8a077002c002903b214a3c3430990e50e363c3c7858f0921d63b5c682c2291a0943ae852847500e6072c125862908a2085c28690630b6a107c2a383970dba1e52872cee7000a002c85bd111214b11d4288836ea14700ec87d4fdb88063f6a706c12b1c19427e002869b1e1140ee00580050bce17a478591091de94066038824b10b9020e11f80829c1b) (ReplayFast.packedGroup 6 0x3c72793c04d01413c760368f1d22f63de278ec0a700da02ec78b8f1d04f63c84791c25104aa3c6c7b24f1d81422a3402682029e371cb47d44f198bee421c80884309e2f11547c84f158c4617fc789d16d042e07c47ed81ee9dff3c0477f4f0d8c1607c2780c0bb08e2123a77fc10b017601cc050804d1e42080c77ec27b13a93bee4eb89dd1df30afc4ea4ef58c1607ba776c4711cb93b7e2c984969daf20947bc4ebb80da02825c8c37306da0cfc5c84e9f808a17ac217c42f0c613a0680d908a9cff3e4434c8fb09cf7185473f8e7b0236027a73fc0491cf739c435282aa9cbb3e447bc82291d2e396e30a90a29caf114c2368f791f221a647854e538c2a08bc0ff4e4f88a611944668fa8885b010c2164e498c5203d410b4a138cea1ab2508c1cb0c522844509903681cf04ac07390c0942700bc0b4810494230814081817a85574024706409989761afc09b4097800a0aac04b8099142201c423b8e8108ea39fc0838a13013e012408b8e489423026404b82ab08a6001423a847708e239fc7408e7b1422284e125872d1cf12846038914f1c9240947064099813211dc155489d851221563278ede801702b4005485387f61082403c5a3103621ea27bc5bb1ded039617a832e8137189c10b4099855611d4155809b0132001404b8807049601c48a781130c52086c10b829b01ca025c03886290496085c8a8835104360aac2388453053600141258071229e044c0e58e5710aa092c80c87210e4e3c9c44e8f228137001404b8807049601c48a7811320320aac22984f7013e00c402786290436085c14d809b01cb393c7298e5b1d7602b47068067227220ea04dc29b0226039477a8853013620fc73a8f0c900f025c1558453000a18a45098097100e01c4314821705360aac2388453000a284408381211d3e215677c8e5d007e214e78c8ef509462154429901b1136422c2dd85b90d113a7e1558453000a1a943968ee51d3e3952508c097100e01c427b8a109cef09c42f04e57856e0ed4137802f026e28562ac8496900f025c31482ab08a6001404e88071427393c7298ee90bd21a9473b48079dae201c775872b02263c6c78f8e750d6e3c6477a87150e1e0a941028a130f062852403c72d0e4e044c3528e571cea1d942538eed10a6184415288069d6f229477740e59d6e3bfc27e89e281c7039400480e29423025c03882ab000a3b5c2388629042e0a6c5088eeb0e563c6c78f86b70e1e1dc424b4a118e5a1c9c7768ee51d36395c308869914221efa77bc2a50d113bbe2cd81a89dbf02d41394e77847e1c8c3948f171e2a1adc3878f130eca1844152868d208e18c272bced722be3bba729c47508ee3c4204bc2ab000a025c7298e571ced3b562958af69caf114c23b807308e23a0473d861504521a94785888f203638348a78e489ca7025c1558453000a395c089847700e611c476d914f1daa1a947298e9f8946414c7064e57812e0aac72b80049d0f030c811908a9caf114c23b807308e2453c08980691d0e185411486a51e1e3a7441b80ad111a3c2c72b4e87854201a477c8e5d015a00fc07087cf1132406c3e288532116030c25185b905aa3a72741c59f036d054627681509c9f11d42388ef694231d9441d880791361a32216c4c308591f762bb848a89d3167c0da431f80de027a04dc7bf013502ae42687e4813738347274097855611dc1558097013a026c10e8453000a096c18f8e811db611d42388f111df21f7474180aa825b06a40d940ab843a3b6c150811300d214fc83b8e9d1006201c0cc80ab0006406c86d91131e3604b478e8625207a0e340d9412d9d7a3b6c376834709fa276c4768a1109d200bc2018e9f025a0dc23eece8302261f72741c6191e311f7683b819920e605e218fc2ab063e1f7473b806b08a611c473d85e9116a3a0a3eec0050556096c10e845308ea11c43ee8ed91daa1a9439087271dc23b7c31286b70e1e3b743b28611054a1a348238f0a8fbb087430a90ab0c2a087439087270d4a3c3c41b888d1e1618c477f8efd1e02178c2f28625207a1adc77d838b0fb93a162cf841f03790c7e12d82ab063e001273ac52b13c50c7e10e845308ea11c4856909f1cea39fc39087271d0e0c7c74250ad9d6a3b6439087271dc20c7c76f509f8c2a427c855d0a31ded427e30a87210e4e427c851c5e90d4a18c444688371e1d427e75b8eff063e3bf283dc573091541ce77c8f11025604cc74f84c3205a2782155d0730555002e070800b08593c1e0a381369c1b00fc84045f387f610841d2836686a717cc21842aba0760aac1a98e771e0e3a040028e750d4a38327eec83704013836114861500d60dbc7438e83220a0a8c45a88050b763832784c4e1087d0aae7838353000a01cc1b784510c1e3c24155800515c229dc7ee907b0452427a83dcf1109fa3c72155cebd1d6a08a41554f099e0e00147848fdd9dea3f72784c00506a63c1c03984510c1e0874155836f1e12041c570907b213f3b6427e8ee0a0f73c0c150815f15422b0c20182b89e13044c4ef4ebf8b3610140d4453f854207fa155cebd1d6a3afc03482ab0d3207fc40288371082223429f86888f431e840704f079e123c1a74ec2a11d3941de0898f029e0f3c1c839c0711a093c1e78380049ffb187c3224f079ffa013c03988cd08a20284052860f020e08740908f06a0df)) (q (ReplayFast.packedGroup 6 0x39c4790827b05d1104e7d88091007e391c0b28eb1006a02247c8869d067b1eec42b84a31f2105960078f9100f200fc7238ddb1bae0cf40b28031006e00e47908f790bfe11bc21f88cd09ce3a1a19ec03f1c8e118c22c8ed71f3d0596048803f1c8e02343dd885702c90a0e1248f1482cb3ec47808f908163186405840af823a433a007c0911f6200fc7238e9700c2043c0078f650506059441b80af1e7e09347c8869d1e2e0234182c4a305e7215c3dd4165801e3d94141803f1c8e043c030809102c90a0e01f8e47006200dc01a8f211d62094c2ff80e3864a07c2007c03f1c8e043c0488fb1001e000c01c80351ef23ac44128f9f01c61edc8ab84631f21038e01f8e47021e0a940309138815f18644404011861e40f2007cfb11bb2375404882a5007e391c08787c300c241bc3dc87b711361eec409889901c60384008800f015e0a0c34e8f90850740fc17482eb0b860f1420985890ed6233c469880d07421fd41418305033e076419e85bd05e5170e34585c30d191f0e01f8e47021e3ec41528061012200cc05687c320df00fc0448e46a07b17d40ec50258bee422a804c2f506d53c5e01f8e4708b245ac7bc45c1811a070685481fe81233ec401f8e47012217047d490091e2e39c402981c0a013114c10e803f1c8e089c1198f3f1e42188c2ff86449e2f17047d48031007e391c113823d022a3cfc7b285c71d9a018c04587bb10ae3e4401f8e47022a3c0634e84a29cf7188443bc4730c891f0e89c87b68b8300fc1208e4688f718a410b4091807e391c04881c184663c82048c03f1c8e02441138f3e8123087401f8e471bb6375c1208fa900fe3c5201fc091007e01cc23a8758807f00fc10e85c11eca092c79f88771d9a01ac12b8fa90c2a09447908e71007a09ec43a87f7106e39ea01fc03f1f2102a623a80a4807f024401f804f08f643ca01fce71022e21dc7668f79084600fc0548e9d1d2e02b4033807310ee3b34738918b014a3ac402681271e42070413d879b8f361f0c0614e9d823e029a45dc857094521de7388091117621dc24748bb8b823d9410e825104ae092c7908fa91e7e17ac13d909f0ff6204c7c886a5022e3c0417445c1812242b474e85c1002a3b322e0c1551f2222ec73881170b8242b41b98255049e3c841018f3f06da09ec19f8a049177170404890ad08fe0dcc024906f1e7e3a7412a90851d9a0db419f88bb1ef244244128fb323263ac245dd0ad00923a7412a8f21008a17dc2e0809108fe41bc79f903d204a3c8c401903f210e41cc0ec82751d620c0c45d4e9da162170674e85c10242123a2e0d03d215a0dcc04885c110ee3cfc1b68ecd067e29ca74ed0ad049e3cfc8048107207a40940348e9d015a3c5a81ed0ad1bb6375c11882251e4240f479f50b18122435c856cfa91f22024423a823f01221ca47d991091ef2409422b86a5055639c48568f3f00e21d62856c23f01221ca47d991091ef2409422b86a5055639c40248e5b1d2e01b4851c11b0141409685190251f51428e307809108fe428c10e82310c8a17fc79050a3a15a428c79f50ad812211fc30785b91bb6375c03885c1049e40f47bc918b21fa3c840228eb11f6641cc26490ab8ffa410c21950a38c323ec284fc03d04f6421a839c043061a0762791c06b067e080273dcf0103fd397630481f0815311d4048cddb1bae3e7c0548f21009a01cc79190731f52024479f91511cf618a410b8fdb1cba07ba73dd0731f523c8c0548f21009a3e7c0f88e5d8c121c9c7d94091a13e11c48398fa901223c8c73d8e5ca13f01cc79180a91e420134052507787ba3fca839cf2300e602a4790804d08ee0292048cf2300e602a4790804d01213c8e0548f2104aa3ea47cf82511e45411e03880a4a07b095402680711e29408e2ff81eea013047c74b4fc7a07e223c3184f1b8d5a11845df4e87896244f2054c0a902423a1c0e88f9f1ce2080c13d8f1b08e23a1a78dcf91151a11847d485fd20ae424a743cf79008a17dc05481071f3e047c0908e971f2239c422a827b015a3a1a78bc1211ce13bfe02285f706b20c34776c8430f5207621acc4c3086102a67cf80a90062013c026804b00923de47908eb11ce2130c13d8359201209ec78b8f1886b3114c23b8f19046a3ea2054c0a91f3e3bb474b8359043a0c7a1acc06f06b23cfc842845308e211dc7bc8fa91f2217a430a86a50c620aac4478e71203602cc74f87bf1e423ac40e48fc686b301bc05083591eca11dc78d4eed81523e7c06d908508ee3ea47768f3f06b23c8a054ceff1ce2012403980a91f52224623b80a081533e7c77f8e71009201cc05486151e7e2244791c72d1ec92246125809e815301cc7668f231d2e019c7cf903d208e3cfc314902308a611c475b8f791f221a944488f0b047e08d43938f651e4202a47d9489182261a94448885709d2129a823ce971f3e0a8411481ff100a3ec4420869b1dee16ec29688b49ddb114c776503d9e463a5c8118f91022611044f1502380e63bfc78e8e70a01308740534f239dfe39c4024806d1e46027a73dc45300da11c423b8f791f523e441148e7a9e473e7c10e8f231e4240248118f3f049e3ea422984711cfe3de474f90258c223ec2811c4531e463c8410e847108ee3de47d48e7f0c2a3a7a804ceff1ce201b478ec04901413c061518fb09dff3e7c77f8e971e02) (q (ReplayFast.packedGroup 6 0xea41db87510dc60cbc7ef86912262471430887b922021f5c44986310bd6318465a80330f9a049c3128cd70a3e0a62898c2411902470c68c4fdf8c06062c0c6867f0bba3f7a723c5570ac2353c6c08d891c8e3612451c523234210a439687270e4244c412088a2a263155c2b08c31189a31546288e478c02024c35b8751226213ba451c72d23a2228c80d888f21be391c6cd51d38bd2422a8e8c7b920361f82451c241007217a43df8431222612fc4518c691c1a354a451c68b18b6228c64251c5a2ae1a2c8e24de78126379a8e7c18b0312144c0bc51cd90861f043454b8786822e1a23cc4790c89472e0318088a39302b408580c2a38f137c19b51c5823231c28e1c4130ffa440434551c1a07e20428dfd1bf00b6013c61451bf986a013468051bd8232045463851bb99ba353c874c35521d146e62c19174a36f0a0404651b59aa60cbc8d9c30d150d46c63118216a1430a8c30c806505d242840ff51af88ca35ba8d6c51106d546ae8d582a5054235028d5c55d0aae158464a8cab854632aa8d3c18b031a469a8d4d0a90119469e0e4802ea34b0fac20a51a3a346087c1198c2ca34733e41138c28a343155c24848738af20f7c43948818c5201fc440519f8cc619b42f0519d8c061804276519b8ace3fac3a65199904620c28cbc1cd03960ac28cac4390901464e0b58171005d463e2c0873b030a15a440d518384de0ada335c66b0cc2178236dc6d50db617828c0c5811d9a41942d1517d8bae1734373517b8ad245c2766c3f31d9945e62b49171202e168a8bbc56922e2405c2d25175834245ce3f785a2a2e30f4405f8194a2df116422b8e44a2d33dcc71884651eed0ae610282b585720ebc15a516781ea0ada8b2c07908a1458e102836ca2b71e0c8a5515987060df45f55155840a049609282b2a29b18ac397514b88161de28a3c6cb0d9a301a899c575226508563138214a28b159c41c5141897204da89fc3db203944ee03b8212a27319346828368a26f1a0489ac3f90b121db2842c139210944ce3c6901ca2630ca437148d58e761bd417888d50ed544be35e84bca25b1ef42a1512581b60ada891c5990fa507b630281eca2433fec79f511f8d021da288ec1ed0c1218143b14ecd8b023b3288cc0f5092d445e10790c2a22b19bc33285e0a1631614858511187da1daa81ec8c91e411b3e1e786cf0e9522de41588b69d63161c1fc86f31d623c82068c3e12079032e06880caa1e309a407a90f0a1f709a4878c40b056d43be0ed832ea1db1a043b640cb819600ba875c2f506654386301843ea1bb082c1b350d78b123b5a869c1f50691434641187f2a07b15d481e50c591961db285bc4b5026d218e3f6886291731ecc45c503d8f1240f2858c6f30ed542b61ea856f0ca61d3284fc1db066142163628332a0df01dc01750418d921b2c5f8503d8ce6407281dc67501aa0a527e3c0f521693ece29585a69f630fe43b58fa99f7a06827cfd07d0dcd3e464678f799f8620e27b2c3af05213cfe2b586c90e953c86364879c9e2f3fec3a54f1590be132a784c3fd056d3c0637e876a9daf0fcc766c6f50ed5065e0a181969d633fec3b54e9781e20ada435c86b11a53a060aa86ed06d539fe10282b09ce317dc84f4e5788ee40ea321c5fd0c85393e83987f922ad391e08c91569bb700dc08a90a70825376630a85eb1baf1a94318435389920d4a6eac30303b128ce05d84909187014c0f741c38f6e069c41b87b903863c8c19f81270b8a07ec461912c942311b421f49ff861a07522dec60b0b791a3611985f506261a3235dc6bb06012206305805b1e25203603d835522d91a360ec87fd2202022227bc46d1e11104e2f5909e8123023474087b8807f20bc20a400f9f6202440078fa9082639c427b803f1e4213662f586110d363f1c84f403f9f62003c7d4869b007e3e7c3469101112613dc7d8800f1f5218440488f0b0c623de42f185e700b63ecc26f8e57087d00fe34687b7106e3ec4048803f1c8e136479f80650161136626c868d2202224c27b8fb1001e3ea430880911e1618c47bc85e30bce1cb402d8fb31eca0c9c12281f08f87091410d468d89ee104c7388091007e391c345c11522ad170e289846d1a0916f602d843e89ef003c7d4803f09ee391a209c00f1f5200fc723841309ef11947c844139f62003c7d48611012200fc72384f71e4217ac34d863111264404209915689ef16f4048803f1c8e170c74b8061011e170c74b8fb1001e3ea430880910f6e440444d88930d3613dc31845c3823a014c05985bd1f62003c7d48f910d3201e43088091007e391c08c86ad13fe289c2208a330b863e7c72b88932202023403180651d9a284479f45c382321a648ab87bb10ae14ac25345bd807e391c6ed8dd70002000c01b8039006a3c847bc8eb11f2216f42e18e971f62024401f8e47054a038487687bb22ad170e0598079209a04bc24387d08b7b00fc08c8e4689cf224c880915689b3003c73f8fa8801f00fc723800f082704647c8433d8bee0d620b2c0592081003e0488fb1007e391c7c8869d001e018c76680151f3e118c19e9156801f3ec40078f910d3a01e43108091007e391c6ed8dd702ca3ac401a80890f6e1eec41b81a7102602c479f841308a6393c231845909f23e7c7bc80150a0e17f476687d1024e058c26c833b087e40dc02a805b0536) (ReplayFast.packedGroup 6 0x48a62fc08b01de316e0c481b298b3089c1208d38983f1f348e082e8975f08f46944a2b854646340584a0b8116282c03c8c22944339640a24a0b81b60d8a502c5f90c4218fa501c1890369203e4078a03237a307a501c80f022e045461c480f811601b44078c59022e327a407c10b022631c2345c0450bee39c4808908a8117155c045880f03961a2a45dc6a70c81203e1b1829906c6047c04547c399f20a84648468b891a062c0c6804f005d190e027848c86c7157424b429987760ec40c681890566041213cc7c50185086e07a81228127188c320408b81260eec0c583a9031a0d8c10d8c411b26370434e8279209a0a3c63c818d03164134688827b0466072c0178059198a46f46c980310116118c6d485c319ca018c8e5868d0f7237143e2903f09be03240ea8143151d022e63c818d03164134688827b0466072c0178059198a46f46c980310312022c67291c50f7240fc4ff90e91ab509e6049821b1b26370434e8c41237a06340c58363039600bc0188d7708b209e40458ce484f306340c581cb005e00c463c8d930532344422c91bd0f86356c11e8278853311647ef82988437155c10d848c8117018c25182f30115171e2e38d7308b2363a2e3c45d08c635ba182c5891f6109e618291c4843746842fc818d03160d8c0e5802f07760ea42ae904d08de01641478d05092e190c8de85c704f2086c68e880f151a09ec002868b1a321eec34e88ba901f0ea41db832f18c2316c634830d1565086e2ae8561049a086c7fe852084f306340c581cb005e0164237904d0c5215741d884d70ef609e4126847884f3062406d862903060ea41db832f113640dc07a89f513de282450c8a2b14420f34178873b07f216240d087f1074209dc13c8c608b8f46841b183a9077606340c5904d051e190c8de846f1a0a13e40e5802f00b200c431485c718e2318462d8463046631d426b80151912317c031812723961a343db8c85034e43f40b1824d068631a22e3c55d092e06340c581cb005e0164826803107520edc4078005198209ec50185c72369280e1198ce123961ee481f89ff22d609346a9480f831a062c0e5802f00b241341d483b708c6203c28b847b049a0cbc44d8d0d1986355c13d91b291370ec41db84d7002a0daa407c18d0316413407a880f1dfa3462407c46f031a062c0e5802f00b241342fc86290d3a203c13d8d250d4e18fa407c5f914161a9c40789f7046611e4686480f87520ec41db824d040a0cbc2108a051406281c1ba8d6a8c8706340c581cb005e016482684290c52307c61c8c49237e1a7413d889b101e190a44dcc2507520edc1268c31065e0c345d7880f8d4e31521b1c18b031a319460f8c39185a045c6368c490546186434e9089209a30a401e827b05d22044407903f11360d8c8434c6d8316155c0c68c6c98cb062c2ab818d18ca31b66ed91a298cb155c2468c6d19b2319403291bd031606348268c8d1902023485480b098db33646328c71237a062c0c6845918da413464685ef190133668de8e470c4246840c5818d0066352c2299089209a33b46988cf908c609ec69a8825002a32e466c806323961a343dc8d45207e3f3426f81d5060619c43724ceda37a352c723803300ca44c46cd84631b62135c00a80891bc633b43db861b068e3f72898c033237a17ba881cd3108b234b22f7c0650bde02c26a5c5571a9612327efd0112049352e8de8e470c4246841dd818b07520634826846f051e3f7c0328d4a9fbf06340c5904d0bf23f7c6a5cd311a8233e434e827b177e1a9c6a54fdf806602343dd88570f6e20dc058863f0d22128c6cd4e47812631e46208d931a7237040328227022a00cc0c5818d0d3a0a8c05888051012204c88082e9011a09ec22c8d11209a35da706c23d1ab5379e8748ce49a430afc1668a0a9a3b08cc11e8cfc99af10840db4c8d806e00cc6304299846639c2049c0930316063414c904d0827104c22f91ae882730e422b8c348533024c0c48299183e31246148c390d3609ec11a841308c2045c3fd8c3d10260bb420881b70b6a315214cc4670482117c23291bd1ade363c63891031b36001434d827b08261fec3fe881322020ba41518d310b86472c67041619b62437c6b940938532090404991bd02c231d463886a5191a318401b830519ad05862ab818d0316376c14c809302c234846f341618532058412080931a1a00143528d190c220aac680846d15c9058614c80931a3a09040c5818d02c2363c6f38d0d209a35cc8e68e0c9bcf090426c8db082c3024c14c8d1d0d22090431581891a421ac46f38d19000a18441558d0108da16d40db841f02c1379e0c58557031a376e826848c9a4309046ed84d900c6473c6764d1da37a1a441208c75191a31842f5803719ae440444986310c22320266bc08d00c6335a646c241031606340e4904d005e31b40188c8d2396335e8e78c5e991b440444990df1901228e8db8f0a85330a6484447cd846a104a14ccc1f0316063414c46878a221a1a049c18b031a228c0498c1f186a0a668268c29046a136462440938482148c8d083bb03160ea40c6872d0e4e1c84723904d051e0a640498c851a3a13646ef42998482322469084d91bc5024e0c6818b209a090414c8093191a349426c8de6853306340c5904d04820a6464691c31a490a6627586b7031a062c82686030482))))) (q (q (q (ReplayFast.packedGroup 6 0x15842ab84ef00621ffc2168d008fff11240c187ff13fe004413a8d811b12228e3538d0a910f35cc6868d570bee393a3ffc5f720e51fe64ec8143139d1f8e00d844907760ec4126847b056e39244e947bf810a006c045805300a232d402a8cbf006211248ab87b920364092346c7c122ad1a1e6b78cc1000a354c77f8d8e8b8f006c2fc83a90aba0edc26b801508e614fc24b832f1136145c07a89df023233040028da119c2354c1acc30d06862faa175c08502c2006c045805300a2015401884490aba34b465c8cf90bee34c408c91570f72406c81f83590862076469a814308e627bc0d3c11d092d02160b0801b0116014c028805505d6021488181610036022c029805100aa00c40c185f9089211642e38cc1000a005429f85f719c2354c8e587f920e5021622c81830bf211246988cc1010a116422988cd09f2171c00284d7002a17dc6d08ce1024e14fc6a9907306861fdc0d381628a7f093473d42eb8036022c02a8d2d05d604646b742eb8036022c02980551a02014465f816108a600c422485c7119a13e431084d7002a361466e80632396049c34687b71b02069c87e8163049a0d0c6a741618102060c60e81610912104c0b08c1d030612246bb84591b2505860b087e31a72019460e82eb1aee00e422487bf00f21a1c652808d0f721edc80d883720be14fa3dfc161183a062c0c687bf1a220724029802e8f7f30743f181611a7201943df47e382c230741758d7708920624646805100a6331468885f70d0e393c3f18d5b00c6379a3f1c161183a0bac6bb8c8d00a634442fb8039089202423dfc2eb1aee17dc01c844901221a1e08c8d9285d712240c14161983a060c0b082eb0072317a175cc1d02c20bac3438c8d00aa35ba343c16105d61ffc224818b031a1a1c82680051b3634c42f587be8d0f34b434380651936043c04691ab0fc51ffe224805f00fe01e46988c9f021e46a444347e38f6e440441b88931ca631123dfc06511691a1e04082991b36041c308869b1a62019445142eb82c23074224818305d6223c80d8c6c89cf050c52242eba1be366a0b0cc1d089231c446f801b00aa01440298c5902321a943f185e909ce437c7858d19199a184c7278de31ac60d5c85c829b02c220fc42188130f520bac0ec84110ffd058686f83530f7e377c34381608fc706246808cbf0bd635f43088631111e224c81f91010fc6472c8dd4c59823211248ab8c1d11be014c02a84492202224c62c8c792202224c2248c4498f3112488088931bb131666808cf90bd21a9430a863091bf31c460e84490306062c0c68c8d0912046446f8c79011a1ee43db901b106e42046808d2d0392221c017807918b131e60c5818d00be019401781c919f1237e60e8c7102323234040844903a2097463c808d00c2237c0464c798306122422487b92202406c44990811bb234b246fc18b031a017c032802f192a047446f4c71983a02040c18031007200dc01a8c8d0912340465f860511820a340f9832504c131b68e98c5f891235ba62cc4891935311669c8d4121be34b260ec08b00f20d8a254d0290e9911260c1821d089212a462c8c1d118231e260ec24104663442254c449095208745058c41118208d46144baf84823832224c4a9043a3074460808b1416112403f8bae8893311430f821d0bf23074460808b003607c42ae83b11ffa22ec62f8779071211243894c458c42307410e88c10116006c81185f903e207241db8561188a31b419386c30bc219943204baf844e2eba636c3b10aba08742fc83a90aae062432086a70b6e335a622c21d0bf221da460c05311813076254821d2346188c60e88bb18a9307625491a3043a08cc3118d25117717e445d48c18c0a0a340f747bb8236022a254c4a9098f006c024808a895301cc10e809f04ef048404541fb8312131a0c1c1831b2d070e3e387ba8307060c6388c7d03860eec1d48291024208aa0c1cc450306230465480610222070c68a803718e231f4636805508a611942318dbd1b5a17f427b843f1992137c3468dd0830731c463e8c6d00aa0eec0e18d15046623046548061022200dc60e8183076202343dc87b70f7640fc41b881310ae32242548c8d1a7a0ac4787853f054236f42dc81fb05d60ba423781d905e20f141f3827716521c5c2b487e5032932360c5818d039601fc0174c8998da1a44352915d1b7931b62ab848a96fb0a441154b498bee011485390869183070c6388c7d07760ea4148811d0457155c0c680d900aa122a0e1cc7118fa062c0c681c900a600bc2ab848b00fa33a403c8ca900e6311402f81c3191a34f41dd83b1031208ac15882a1044e2d245bd844916fa057c460422b9952044467481c3191a34f46388c7d00a608746368dbd0c2a08ac6af82a1110e1a94402880910264404174808d04ea00d444a8325199131b66748ca91a7a0eec1d883b708de094c1588d5f06ce0a8419f8bd48387323469e8c8900be330c622846508b2118c6368dbd1af636b46748079104a32a46648111006a336410e82532396070c6af4cd98bfe39ea661c0731911323603f8c888487090c8ab4c8998e231f4642c053234d3206110808c98f301fc0454c7181764682636c46508c636f400a8dac98d316240d048a38826228c6b74c658ade0f543a64c619f82105223dc07f08f506e60c481b898bf022c62f8c5b00e6) (ReplayFast.packedGroup 6 0x3c3e385877a8ed31bd488f42a985521da2780c6630ca13bf60ed82029deb19d41014eed83c20cba740d16b091d39fe2cc84969cef19c40a94e7181b6125a72dc6751b8130e61d683b5187139666388e539f7a067a727cc711d02067a724c59b1c19391e2a984929c1b040c24b4de7839e355a6f1d12518d1377e05d88a29bb715442484dd98e8609b41e04dd181b63b7a698c5891a610d0e1a18d149b8b0be41974d7781fe35da6e0c0bb20ad0e7e2b7874c85530e7c15483489b7b0fd40d044d5820213526d8c18b05ee3f6207ec56f07aa36840c940f781fa03da6d6c70b06d536a606e83f51a213686800879c842f01ec10b4d9b8dc20cca6cbc37d1591363e1da82b29b0b1b143994d81886a123a6bec38714f935ee1ee83b506360a3a6bbc0f9005d35ce05d88ae9adf0ed41d383bb1a8135ae1da83a7066103de07b802e9ac70be43614d5f86620ccc02b81ee9ab7102c8184d5785ee00ba44fc3d30ade227c6724d538d8a0cda68cc7091a31353e137802e9a97081c07e82b48457155c11584909a8b102c39f87090e0635067fa8e77078134f602990ce9a7301dc8b64d3585f20f02698c0dd034134b62e885cd0e290a5e14b83369a430f746904d29816e09ca690c29106330c641e04d1d8b3a10343bd4d198e061782680c5771a0134563d984149a23161c0d04d0d87d60682685c4050781341613686509a0310d42454cfd82be33b62c3819e99d3078c1314ce58ade45c2670c85b0ade40048b84297876a0a5a66ec64f078133660ed826299af09a41484ccd8e76419a2f7c2270bdd33261e4919a998b08d46ec42ab88ae0aaa661c4571cb517d61fb90ec885b323421642778bea09da660c2cb1a4132fe01a91ca88f317f423c4cb987ba427a26cc23509b132d603a9184995314d47f744af884e12ba3d5c1c70f551e8e0e387a2902f109440b4483884a120a40cc425103131c62c48c7098b30fcc62c4ca58b1a125a64fc58d184922be1ea88ae993715cc24846cf808a4092325c56b0d9d0d4e22e864a8087010c1a944f780de430202cc05909ed170e03e85c2992b08a47874c919eb61c6c39187211eb131262cd8c489913016c77a4c7d87b644ca63cc07f1a09225602d889498ef0fe47df88cb0b1231c40cf86ed02aa148263ac589117e3efc46581a1054a44d2638c3f90ed531b61ea856f0fce3f0c0c990850f39317e10290c298b316147804c518b1e101c3bb4c4d8ada45c21a1c5891f7e232c0cf83430ed531262048103035131162c085a2987b41442464c3985ee237a61ac7850fa530b62bf85690b4530a663b8c750ac5309e0b98ebe984b15cc2db45058a0a067a510c0ad00762882611c5830b4a21e47df90b501b6068260ec57b17d719f42484b8b8b4641943b54a0b880639fa4ffc59d081a1dda4f7c3b5074a076c14848df85660adc059906e916b0f2479f48af8ade0652451c195113f1fb4464874c8fff1ffc24b489b8cfa054a443c7b503411ffe03c90be8fc7102c3ba47c3881a40aa3dfc4850ac51eee0328e528d0f01c412788ae89cf395c2c985fd2126131e2bb904a885b17f4237807f087e2334209c5771d0d0d8e037904e853314443894277862607620c1c4c903030c4c5c54085913e07fa018c36300f2104c14c8277010a31240c08c3d141611240c185570ac230e4646803100aa01440298c35184a13bc6148455098617dc78c84310fc609d480d8c4d111e437c62088a318a9104e0428277023a282a1acc06d0f7509de1ac807304ed0d66263818b031a01cc8348073053201cc04584c703061ffc1ac84530912063406c827508920eec0c583b10562104c21687c311c600ba216c44906b2114c0c184c700e6022c3ff8489031a036413a8413085a062c17584771aee35bc01786a511dd104e3df82eb0d0d0d66263833c85d717dc175433d80e602820c0c18100e611d44434181810a112419e845308e611b461c8c41186a0604646803113de406c840418188da30d42398c410bd230e43528453185a185472d8f0b1846223441b8079185a1854229818b0312312445a82a300d607f42208c270676060219ec085067a282c08e8362867b0cf40428a0b030612241ac841318810d6650585f90c420d64216863e86b317e4505801b00a2014c26b8c511852309400a8c27075215741db8497053214fc618889b065e0d0c1868aae867b0214505818307520edc2738c410bf20054613836300f2047426b829918a2323429f833d00a230c444d8c29184a0cbc1ac44e7810a060c5058c39091230d4224862b0d4a139c64688df185a047472d8c2289cf139c4f7c88f21be312246fc085141611240c18c8d11bd139e81f901b0bd200c402880530862309461484e703b1237e21687ff04ba2e52443c75901151ffe0c6828d01b10bae02282ea8fc70d4c1898eec8f7f35bc0898c9a8d0f00140898c908b8f01142fb9086885b063433a80d8810b1574042808b00f2125a0b0c079053102160428c8d06c601e40b0433d84922302175d08b2022421a042c01b0116157404281f5092e058608e8298810b0bac04281610c42006c045805300a2015422481830b8e0cf408c8687049a22ec6d2433d8306058400d808b00a2014c04282eb0b8e015401884490f7e1f8c44391570f72406c81f842d1a9e0cf467e442d8036022c02a805100a6)) (q (ReplayFast.packedGroup 6 0x7c012809ea17b15bc1ea90bd115d47de14a82911cbb014c72e51f5846a08cc71351f380a6014419751cda39a20b28f8c63d04c547b6465911089ef13dc7ad51bd87be357c3b151b5a0ea07ba590c33300ae0cc227bc4f7164146ae0258258a32f16241fc819e98d30f7c36e85790ec51c561fc8c6889ef46f41fe84f70f160f7c38a8420892715dc249516d95da14cc57151179196435a6cbcd9715ad38362ce8e0c912317fc2fd833489ef13dc44850dd82060ad2834c0db056913de38a84f69837454415a4715871e306a2eac5db0baa1c5229cc539096210d481650678c0219fa0f4c1e9066922464488a9305ae2b5a808c26f01713ea60e681cb05653bb62a884969b8b083c88b80750569352e26a8d4a9a9f16543bd4d35a26a0fe42c48fa89837224454982d314f907be19791d903dd1dbe37e876e976712c429c8b9b8aee10d42764b438baa19fa4e3c73b07e2061c7df88cb18d20d1406d871704ca0ada407c16f02d200ba27bc107037a46f4448880f138e47cc1fe82f5040a0da462f83d708421e4439f87030e121c2c15982b51ade068c0f191d909ee09624e3c80f05ea0f5c8de83fd08421e148da82d31686271c5cf8c1b040a317c8b68b611a6a40440d1816906660cc450580571a9d2d0e1eb91bd07fa0bd408381b51a6a0ccc198805703922ecc17a8b431736051c07b8d4b856a460c107802e97670bd408381b5176646f269ac6c5176741a45a1cc5f03460ae2407c80f164330648da434587e616246388345033d203e8da82d316420f5c8de83fd08421e145a1880f020e06d408183fd07ae465c15b82b523060ed41de8d6b0666015c53e8d4b0412078c0178d41025604bc0d490670d852e6e3648b9a96430f5c8de83fd08421b143c28b2115fe1b146d08a4a964346f44488b2102162ecc72491aa9687041c44891bd07fa2d0c5b791f098330b6c57e4bd18e8234d25b7c05100a60cd25a1c0bb07ae46f444881070d8a2dbc59082db168637145e88c189b8b0ed413780d900a23bb260cc3d707fa108460c826304b21a9c31a863903960adc32890cf00a237142f04c1987fa078486782b697a30ff402491f0968730646d08b4296432f3c86e8b2096df22445e88b6f20d347b45cf4bd185a62a4a5d9cbd120d22eca8f9d1f316de0b6c5ce51f385a60b845e651f1a19e460c06c51ef8fce45c28f6cda1163147ae35b86490dc136b620681731b5947a624484f4a3cf1bcc85884ad23cb21ac28051e38972158a8f0c33323b241f437051df8392073c19851dd9ff640aa461d1d911860cba8edcfc31e7d393e2c483f91f7e232c72751d9865e182419951d7880a0da28eac07d02f9404620290109a170bd46854d5f866218146af51d188420ffc0da51cf8af619c43b151cd919631c28e5c65320ad20860a38d7685530fbc465882105521c5a8e2c1470665470e24891c18916015486750bfa17e006c86751bf9fa61e728dec89123772a9c1608a92a36f189438851b591222a4a8d9c7b111a536866d08ce4a35f10043c28420a17b1fb485e4b6387ea0fdc5b151a78802469a8d5cb4f017e2c328d4c6070915469e3c29026a3433fa420a519b8dee35f625685058b0e1412448c8911eb52f966be8ad6912322441ee8be503b6466c134867d0521466e44883dd17ca0e3c0ed8f6515fa0b3c5534f658f1619cc7b2842097cb466c5f24d218e7a0f7469082910aae0c9c3b1519b820e3ef40da4be597ca29f23b4c3ef0ed12f965f2889107ba46363c58e76a30b035c147502587ba079481242138046084a8b6c58907f20bd41b48fc11cb31bb40aa8e588d571e2c33986aa97cb0b1c1708be4a26708f412082271e5944c63798304a0530f547eb4891a05222441ff89eea23f19d43575103a22a43b632885e09ca70fe42c48e532269310672282351c29224644889ee98631d043a185e0975f2ebc620823f186122467ef8890a0df387c1148e449f830bd41b348919f82224456b4f5987aa3d62448d06f112143a683c83c0a0df0e3c83748a387aa15bc45150dd9b4222ba85ec8c90e9d42a6024809e91233f044488ad6a0bf35dc77749ef820e06d2448caff112227bc5254fdd986608fc6214ddf87ba417a448c47b112132e6370833091232bfc083906f036a27bc4488b2a93df076c1ee83d513de32e419786c502721e748008fd693df15bc1ea83b513de3f9c3298dde912341bc0ed82591fba096c1ee8421031222448548cb9065e37642fd90bd004a009c036814d0f861b5c3c886350bc142f608380a10c7a42e61678afca153073c1da82f713de3f9c35387910f8601b485e489183b609647ee825b020e01bc44850a7821e388a84fc641210b187c3bd5073a0f242fc14a506f954e0b1c53e50698dea0c127eec1db07ba012c0248fdca0cf165c389505f83ce17ec19850518c3e1c4281ec3d51fae1fb481e504f803a0412825c4bd0ac540d62c383f918b2057c729503187ea34c2815c3f7216140a67e08ad6a04b01241474215842a1dd2811c7410bc13ef608190b49a631a046988fbd226940460b790dc9f8310447e04ffd810e315a7f7c5850be906ee08381ba9fbf09a47ef4fc1820e3f0413481bb1fbf102481a4fdd9fce0ed41974fc185962a9a787c593080e3c3a7d8c01b04253d6e08381bc9eb33f5c3ce8d538272354a78cc3c90e95) (q (ReplayFast.packedGroup 6 0x88479b52678a6a29da602c52b0a623012932c6ad091e18f48b5526388a2175c25e416182c21f4292ec07500ee3f0292dc785245b167c0de48d58ace3c62411c8d51045355e7fa8d57078128b65168441144b14c429a8a24945b14ac2988a2c96d3043c0898e329047496c411922d16d1496e5d18b7905a6283279cc2a505423ce287cd1f316de43e430085fb0d593d5e2eb85cd0dc132e60e481cf19713d162988a609973177c2e98cb89cc722d41e48fea85573cac7ab8e631e963d547a28619055548ce1fa91b8a45b0af416089faa16f14ac5485007858e2a7a6cdc3330d6e366a72dc1a31aee0bdc85b4d9ba3b2366a6f1c2cb05ba29ba595c82b0b4d235650388d513ad281e16582d7150927de2bf850091ab0afc16289f690470b1c15e8a06869b3efc13484031bc50d2606a905683db07b457e834902fe396c53e41ed90460d3457e81ed24b60d2472d83fd01ea09a48a882b0869b0d2453e41ed869a2ae20f5cc8903da07ac247434da4b60fec46a873d07b61084411834915fa29f4595834d1cb70b24553434d81ea0d32595c557245a112246acafd24b6208c52581ab14ca2c0446a8aa724222bfa46ac5890bea233c7e1923290472bf41a48a7d05aa2a4a3b4c21105690e7e1ea87e71f8622bc1cf80bb200d0d26891834885df1b34177434995722c04595925b15fa06ac92e8e5b24c60d2455383fd24ae292a1a4c58905e20fcc1b98a4b079a1bd43b488d5060a234415388230691498e0d58a649cb70e345644b2b9656496c72d8ab916020f6c21083fd07ca06ac57e925d0e7629942c48aa70bea233c46888d310461fd438a8ac905e2292c37a8379079a0d2415383a09cb72bf455c81ab1cb60e8c1d383d924c62c0457f8a651f7a22fc525885b1525396e21083fd16022bfc53285891cb617d45534e5b87660ec446788d31f861fd4564864b19fa396c5765263952649861618aa6a4b70aa44f24b2b855248a41fd83a5074e0f6c1ec89e503562cac5f4c20501ea0ac25f3cffb0e992cae57e8be714ca2a4c1618be91656393c92d4be797ce0b0c5e743178d8a0c5a1a6c26907820d3415852418c121b8a5fccbf92482300a5fcc6cb17f1413e036904f014107ce30281f2a4bf00a401281048d7f073c016802702f20dc2180c6bf06010d2e1f8834a832f0f342b68196a4bb06140c38b0ca4b722fc42d5257879a434a154cafd05c20aa2909c2231c691dbe1f9876e979b100c9094b9d973a074c5e64bf98d922fe292ac1731891490e1e4874ca43312dc2b150918c4a42428ccc26707960e8218bc139062d3966201820507f2162462f8e5906d1226e1f0889aa30b0bc41f3920323320d2260cc1dd2309207e1f083c085df0f3440f920685533d6c4f78c1905de356c15442ef85de0aa460c90b98f020f6444d42ef94fa0aa460c90b914960bbc4f750078ca6080a177c4f71572490c57f8aa70e7e0f64200818924320bbc1328739079a061456483ef05e220a492a42ef879a1b2c919900705dd490e05d9257248549662cc8d190ef542e61548c1907b248a455387852171495e3f69255919248ca929cfff105d494636084b90601493e1ba9202a49b0f8433e91f709c948461fe83d924210c561788314a49708142019004a49312ec36152479d26043c71e42a985523d6a922c74105fe0f02154c2a913dd3ef67df8de2855330647de82a8a48722bc57f52418d9a304a91fc3c324611dbe2c2876e85530aa44f7523d8fce481a91dd2072002192a91cc6750d6534567eb8d14a46f07240e5825a85530aa47ad480f87fe0e4c21042a994fa30641549237101d207e0a1881ea46f0f6420f889aa01f077406b8202901f2a9c1ff83d908421e2c85c44d383121cf42cd857b0ac6139433e84b509a6203c80742a989ee2ae41548a4a901f035c067880f20bd396e2098af485530aa460c879115fe3fb446387b1240e22bc72d8aeca46b185410042a9949630641ec922907fe10841b98b01079a061456482f1154e0aa445f92339fda2bfa154c73b0dea0aa2918c3ed245f0e0c20a521b905a232c85850d38dea434a60ccc1915250aee7df871501b60aea8ddc63d0d65306660c8f5aa1a70fcc1bc82f1030e1624638830511aa234406d82651046434c1584c19a43646ec3c58c18a377041c0da921b237630641ed91fb14fa437412686b0a45b194c89f522b84ca07d4158522987f60e3421052278c421782907c6c5241d48962bd86710921470e2bd86712385488e3be851aa4431adc8be8710824b100c102838d24421fd44698c710dda0492910c38d07f2162438a819f243f036c0aa921da43a282a0cec19d02aa363c62f521d876a317a7ebc3d51fad472e05d91caa4372bfc5258a9309ee480455c521986f22b2290bc7850a35485610782b083e30d6c158405384d23fcc14880530bfe07c2909cfbf1c9e0ed46f1521184d23ffc3f88de2a41f074418a520d9fda3fec858520b8bfe080a34ac6950e9948263f688c91fd9481e1e6856d0286064a902c82f24070f9c20a4fff87aa15bc3f38fc31ffd378e1fc8de299fb0fc467e52018d9636828ffc6c91b413ffe4578fff0e993e462b78f9121ad43463f381929e1b016c7864fd78fce3f0c7eb83110f390d2e0af8587069643440cf46bb8d7604c462451fd8bf61b8a8fdc3fd0841207e40f8316a3f3) (ReplayFast.packedGroup 6 0x26c795859f016a0174329803111121d5c353826303c2098412f80eb01de0f5c8858de7005e12d40a3811d1e0e0ccc2e184db0919222602e8653006202d4795859f11121d5e3ca90bb22160f7c3a887570fa23a1c8ef84b30a8a110c335488980ba1a9c04d80b501ea03cc06d85231e560f5c3c5847b1116106441082f520aa357c288862522bd208658d831d969a2c5c4fc83f922e90176795859f250e026c35680b501d603bc2cf83d7063a18d493a863d0c72151c2a284b121da0054783802f23e6017218ec3d701361ab405a80eb01de167c239910b246605842e98891029200ba05ac0b508e63b7c89540b581361ab40919281142a3cac2cf910b16de097c1308ce904c601fc31481e1016a1e541ef87510cd60be46b181b7066614444448eb6816b194c01883d708320c7405a8821005d02d605a918321f20f025b7c09b0b3e442c35681231dda3cac460928d0f2a0f7c3a88161237a477c72d8b6f05ea06dc76f91d520bd4a3604d859f22161ab4329803102464a041eb841902c23fd406680d3082600bc2228544a5170f440ca4b4d8b02160c5a6444f9aae2f442278f66a51346840ca51e18bfa47825afc5810b0615fc5af52878f2a31a4885409b813613a27ddc7e7115e02ec1ee8295076a31b26decc6d115e0ed47dd48b387d622ca66ec0dd1b792c9e8c08b26963f3b5c58f431d8dae0c7466e85e0a50b49d43225283821e042c0898df4a503156c24b4df38232045c6f9525b80fa11428e2c02300360362881c6290bc143b60e78e8e9e6f14d45744e8f876a0be48764dfd9e6e277a110c23b04423cd25b4cb691d1e04646fe4ed98bc209b48814e8f96d23a3a70dced91c7e08a470d4d6f877a35ba862d0c510f144ce2c091109cb70eb41d183309697145c6138c788137166c04d8496825f04bc0a64a25839244ca500c3ed199927e65a591811699026e2cf809b036920866f391c482c3007c17b814703dd026e50085230b3e3cac0b088210346069407f810303123a143568e5b0ca6026c4458fc10cea19c433187951a520a641eb8bd1163627e492d8545144a104c6aa8d950e46368a92dc67520e2110c92d4a019042068c0d280ff01f2040c0c48e8502c23cac2cf86ad1cb6026c4458fc10aee19d4338866d0cc61e54694926f07ae2f449338a011bce433c0f78d5f09d61232500cb1b004221b42f086c50896280272dd2751cb6098a93dc2a31539208674281610d4e208287cc2f5206d20863ee927b087a49d44104e5b83c220864108e5a89b3119426c4fdd8a6a277a6efc4b51e0d221617c88849a17117c7b546378312342a142cfdd047a09046ae4161850a05842cf922d0f16106420f81b514260f7408180f901fe068c6ef81db0c72096431b85169bbf284c310867507ba3a0432290f91bce377a919c6210c89478602a843ea32b0f1c0ca5133839a0a427aac5bd091d3cde29489e29c4b194c0184b158c52467a512c49b172e2c5444f8b6a813744ec04d900885570aac11e823f1c7d0aae71282411ea90a1674281610b3e280c0de81b507ae1e2c20c810301fe068c65c82ab050a2894353866304c234a43148bd1233d2896356848f0c6a18e42de8637206e096231bc2f51f820dac124902106610a16742859f037a0f5c3c582ab036a040c2cd8419140605842a38a2505090aae87c90ce850b11ec65c86911d021a9c33686631a522f448cf86e10896357c1428485055618dc4e98f371c2f38cc08a8e688c6f08fc31b4a25a4ce385c512504b8c9a0da2811c5fb0bfe0cc279bc1191bef045c6fb4ed9844e090479b4e17858e0b4c5424b1d8bfa10fa0b0cf2b0b3e058431e8b1d03b61ab41318673071e1e52707caf10a4a2be25d0d0150e952c760b0863d0d5a194c0188443163a0f5c1c7927504c2198c8cf8b7317a20ab46944b7387f60ff428b4b1d8b3e3cac0b0863d0d5a19c43ca4b17970a48cc5a649eda30227b2589c3df0db61d8a500cb1313f328048c089f896272c742c085a310f221ec4658fc3162645e43ce8b7096272c4c8158b16963b2c745d08da116e52e2e2c08b8a911744cc31b8229047e385a31bd1331c3a089471342eb8af6122a142c2f720950586220844300f212542cf81bd036a280c1eb878b083e106407c81a322160c8465c81610d5a12048ca84851bce284c8cf907d1abd0586081847b1972442c07c844300f2114c353863722d64a046f3905f02c215546ab848f219e09d41428ed91116274c08c800505d63daa445ce2d05d6383a0b0ccb9092a478409781611116408a940d0f91d01412e1dc82f920953b6676c8e1b043e383a76cc233044e3b628e3c3f907e22b3a02ec14903c2471c02e425f8392072c12f527f87a22a5a93ac1c924e901760a481e100b949f6069802ea4f745ac3ee4f0785ee3c1a58dc5670ad22c6a93cc6df0661221636b8884a4ef01dc939432d991213bc19684eca4df10d4240401d803a006c082525ba33e00848674e819d021ab2795d25b0b3249bc24b4b3d8ace15a42b28b3c85573d547128f2b045e0aaa93ac1cb04b149ce2cc8517013649c6203877aa4df03cc2cf8785036d2c8e1e383c507922c8a936c073009a028a8b9c58322e6067a935c531148d0c86295853115d50c661908318a4d329cc1be8a749e233c4493482230476386a934ce0f045e3b62788cf111c7e)))) (q (q (ReplayFast.packedGroup 6 0x3d5a5f1c065112644045f14c3189be1b825f1c45f220d20ee00082610c42072400082610bfe30c21b1c73d0e7e16d43c842558e821cfc828425189c61b82100c60b00b107fe6b687231be107e60fc8d7508ae36420fcc45b08c235c20a8c7210e5a35a2095c5e71b3d010e036917e800300040398453009a45fc940400184a2091c12a83b3077200046ae8043214a44ac6e4404384aa091c128800121f2087441d88371aba34ec3a183bd077e156c1d9855503920acc6e18619054607f4021834121223722021cdc31af236ac2aa855f0c0a18246df8dc709da130434b86ad17c5000641d883704a2091c10e90c5111e406c000812b0c2a010c0a8806b1e4602c46b2415199b6338c0a88cf30e860efc2ad85550392189484891870c0a182466f8ceb22ea33c2021c6150086336c8528cf302a30d040fe82a319dd010e30a8f23220a42946b44001843a091c12890c5111e406c000860f0c2a010a000c21d107620dc3a0873f000204ac64a81ff04020a6c19d81510c4a147c38c4151867609440a888bd1931054610e883b106e3e8445e8cb08257091c1288d2b043a4314447901b03f22f52021c3b90766091c12881f906d201343a187410aaa157c0e491870bc234bc30481e31a8e010c65d83630256144c0a841f98e860efc2ad8555039218948529091230e34dc30286091a5e34fc8ba8d4680030874123825110764314447901b106e1d0c3a083bf0ab6155439f81c9000207e431290a50a3e193484891870e320274304833b194634dc69791131a8d328e64a81fd053622846518c9d222632ba8efc5150e1d07e61dc83b3048e09441b483bd03f20acc45ec11f114d07e645e824704a220ec41b83bd07660ac40fc91df192a32c41a08c98a3bf325c6998113154202744eb41f983f2463245ec24704a220ec41b88bd231a32546588723193146366958bd58e46352245ec3b90766091c1288369077a22f4159918d17a922f612388bd1a920a8c6f248bd87720ecc123825106d222f489c518d813a229a89cc7230e42356245ec4750a2622f241dc88d10760944123821d218a44e28c3c7430e82072430585e0a2eb17b48ba513984aa091c1288743077e156c2aa81c921f235e489c8dc9212242942f186091b56371c8bac4c1085544e612a824704a235741d983b90dda44ae1b48d3b06820ef41d982b324f6370a87ccd3b1aba1d0c1de83bf0ab60ecc2aa83b90392182c23890911b920da41a082b31b860a8c5ea50c58e860efc2ad8555039243e43059091218a1ca439687231b6e44246f450c59ad2431438d8d592212359a87cd0f91a56354430a90611e1543e63a183bf0ab615540e490f9212244ac3918d86a257437c3918de4a1f3181430480830c2a1ca46a34083810643b63948dd2a18b1c846b450618d4a355282fc5e90bce360a6afc3db1abd028e038824b0145404613e9086810b01a411482a10c2a02120f8c3b503e131d61f6856718e933363408ccc910f127c06e88869f8b0f4c32d84a8910f160c2b388869e730f647ff4f078fce3f0c41587618ec21e7277bc37d240539761938e5c9ddb0c341878eb29d6f461c77b45ef806617ba751c033044e4182640c03719013a56032822701193a3e1898ea2980314946164b9d973a3002744c3d71cb61082740caef15fa14bc5724e3f8aee13b2716c0d50405357e3c6875e99d315c429b8fc4852f0f740ed8296998718bc1bf873698eb0f246228b8b10f6220c7e187b318473c6438f84149723280c2094b6f87b646325a6c569139d2d1e33386508db319dc36c876296630fe48584b2d878648ba593c7810b5d2c962bf852b0b452c7e1e68192962f01dc8d84b1587ee2e2a50ac229198509de020827693f303ec80848df85fe4922448c3bb0062194c1d48294911300dc002410d87f2308a005c10d001521567d488de904305545c840e780ea039a172c42305c912a62b384a8863b01f489c405d80ba0c72347c3c72511017620f805c8137062c922405d8136017434788210d4e215408e8efc90ab026c347811d10421a9c740482194260172347c09b00ba0354091466387d231d22bec581218a168a26dc51324b510b6574852915f5017602e831d8136097e2cf81b70323166c079849680bb10b432980310d4e026c0c880f503561e2c1eb805d1e5610643318d2917a2113c12f844324de32e48cf425f9116098458d80db07ae499c12f831d1041113e0e58b14863b415428f8fc0855738b422b8e3e84bf098406d8ca90556097c7e0831c885b026c0c8842d023a4992216c09b0d5a18840c8849501de0f5c08e86ad1d02022c248848f24ea18e42a985550aee1a3c74785bd065d097e65a812b003e0bdc0f7419187ae017404d9281024610640c886530d4e00c406680d30cc619b42448edf089e120463c82b510a9064604d81231dda0f5c356862104be18f431c90ed23e6064421f848a8323026c09183d70d5a188402e878b1dda2854940841904be18e487691f30c7a02ec0d58f2b092e122c76f857d085a32a492d82b506ce22242d184db10f61b143f384f1027206444488f391d120a8c74a4891964e2cb2444c5670ad22cc45a38b41206a2c3a26dc5a310f61f9c26d819518da49fa26dc5a310f63f0c43c88cb09b61d5c5989181168d1d5e1e9874a89b72c7c592425f8d5a02d68b5848a80bb) (ReplayFast.packedGroup 6 0x8040078d910f92461c0008f0d0c0a35541938d9f0e4e1c742f246058e4a1cb42f2cda30c3e36521a0cd6d0e5a3732146c729199e36d2100c00f051a08046cf428d995e1f22100c28d0f92000478683ab07721b141008332851b00d40078da6848747746324151a27205446db40e387aa3fac632400f801e1f24238868c801f1f241a0828d03921f243058cf301c633c43e491870d4a000478683410392182c12081190ab615543a183bf2122038c19387bb0c1e322413a842904860194007808d2202224c2f2846d145618121a0c0010f923c340718327189e32ec4468c4281c71f2430580010e860efc2ad83b30aaa0ee40e480e3186632ec6799091188630bc1b4812b98a60d0409540e38f92461c31487c9051a04643dd80010c560a1407188c10c5604643e491870c1e000464482750c16090c3a183bf0ab615540e490910d4a31ac62e86931aca361c695469397aa01943918a2b1bc9038e00087c9191209d46b08d3f0d2601945158dce806b16d466f400f8c561f243058001006a3174460800f19961c8c0718d6098bb1f243058001006631740718c6a8f771f2430580010392194c6f08cbb1cba310c34f8c43077a0ecc6798c2f0d5a312c15982290f75397600087c91912194c1de83ab052a00043e48c8908e203549364de18ca639746f04c6b98f6322c3918c6a9cbb32ec3564de18f9237841464ceb80ca04641138cea9bc3378404086530f92461c315869f08861f243058243000215542af85bd172a12441428e5d01c620526f0c7c908da194c3e480011912090c2aa849101aa32ec35681190d46289a140c22f0c2a046435282809b0f0a8c2e04cdb80e602a2667c7270e5a359a2e0c227022a01942e04c999b461c8c6aa48598e361c9c6d18dd71b2120ee1fb856717152016114823f1a551f863a0873f0c4e0d5c38840e380ae038a3ecc71b1bd91f260008555091a230424544a38fb21f22121c45304861a3425147bb85462e02346c00121e9090e1218cbb0d1a35e4146ccbb0392182c6798d3b00023224113828c8d1b090c23284670d1a461c3f087230e3632643dd8d9e8fc3156c0e485550e860efc30590911b451a363a0873f1aea1a343f08d868d1b1c8c38d8d510f76360a302c743077e156c2aa81c91afe182c2de909109be16e66f2871b1bc1128e0e48243186e182c2ad85550e860efc8488c531976310c61d84530b7a118461f84df0e36313a095cc4b185e0ef41d982b3045204aa124c69b045201a451542438486115c22f8453000243d461d4243800232ec66d8c4308a643d2095c2a316ed020e8a891ad18f10006000812b0492020c31491870486128c66d8c428947117c6674243986e35e42328d70810707240958cf30c12020c12282491b2a35543948d9e810704ac0e480830c1233ca041c8050106087408c86a309461a3442c4083907616e4402812b048a3a543028d61010604641214e9582560724679c7430e82440a41dc12b04921d0c3a081c91b7e18a467945b9900a04ac12282490e861d040e4860f230e16e441d8cf31b7d20ee0958249048a20143079187039216e43a18741107633ce30285e0907743b46b045b98d4616e46a88d790e52360a121c8932202090a2dcc5b90072422c41f88570232128a402c12b048a092400087430e8207246218c330c5217843048729189d04ae41d8805025633cc69b87bb1a8e375c38d8d489baf1d0439f87e099e71d0c1df855b0aaa07243908d49212218243938d4699e3156c0e4860b0aaa1d0c1df90911a921eec38d8d4699df1d0439f91b68bcf30ec2308c3e8257000409588050bce22346274ccf88ae30ea446c727187e1d0439f871b18a61f8631285110e1d179e3dd883a8bcb182c3a183bf0ab615540e48ccf0bce36d484887211bd10c966c187271ae904ae1928837111a202488088050c2a20ec10e81c90f761f843058ccf00ca17942f3812b1ba611947518489190d333e66784651bad333e3a183bf0ab615546cf90910e36368a3f0c83b0f760c9441b888d1006406c402821d20be1f84232845f1ae11f8630a86310fc21a946b8432580ca201410e832508ca2f8e0588d9c8f771d0439e8cee864b20ec3a0873d19de087440283250f762f8c032821d064a02c46bf47bba0be087403280b10c2a18c46bf80390f760b3c74a87b92036474a192c065100a185441d821d01623674352811919e20c9c1928de1199e179c01a82818c620a0474a4cf180ca02c43058743077e156c2aa81c919e242446f24cf180ca02c43a0873d0e3649046f04cef864e490266fc41f2175201666f883b04a600046218d3b00ca08746ca81191b861cf439f8619054602c434e90e3100a104442b84a70b3e1e546e64cdf9076094c0008c4319be338e66d8d7899bf114c6718cde99d71a5c5154ce38b7a20ec1298d3b0002310c10e85550abe0a3444a832707160c94278851302f615140d18ca499bf182c41d82531a761d0c1de83bf0ab60ecc2aa83b90392339c84883711b920acc6e1834724f5336e22c8d94851b09d40328dc319b631ec1468dbf1b2a1a5c08c8a2a99b7370c13a8065022a28ac34e8d94997707242ff8cb18e861d049134c5d806600d462e4caf8c161d0439e8c308d27182c3a183bf0ab615540e490910e463794349800e994718841304c998e7a1c6c89c8d6709be)) (q (ReplayFast.packedGroup 6 0x23c6dd808d0082373431080150bfa33dc29f85e11a9a0dc41a38914812301cc3ac40418002349c2f5808d011e36ec0358df10aaa024467b81810082335402c84e10c061244893875918ae053c01b8dd483031fdc41b91050e3635346f681678396181c67940418002349c02087410e7a076413b8303219237b2048c08f1b7602340358df10a2646243ec408d8302315c0b380011a4e36342fb8045011e36ec6d38119011a373400a8cf700c60242046c18118ae369c08c81670002349c6c685f7008a023c6dd806b1be2184c14086a51e1635344498c792202144c046806319ed06060b38d8d00e60004693868b0eb2323a0b3cd8d02ce373422b8da682cf36340b38c5708b2369a0b3c6211b1a04440008d27075615541dc855f00e6095c8c590fd19aa0cdc6f684f50305023e0478d8d02ce11546d3416780d637c43908dcd0c421d0c3a081ff0bf61c746f6408f80d6023c3108180811f01ac6f8808f02cd06066f881678e423732047c1110e861d042fe85e1123e45ac12b818080d7023c6e6825502ce01ac0fa41ff923e17820fac1110e821cf453b838b23fa37b47fb8ae680d7059c3268cf70222023c6e687e11a9a01ac39f87410c4a1c3c27c82550676375c6dd821d23de45ac3228cd51b1a178c17241678222023c6e687e11a9a375c6dd86250002349c0fa821f02cd07d63a1874100e63d9c62b85fd08ba36320b3cdd71b76059c0c0cc5708c6369a0b3c111011e37346eb8dbb0c4a000469383ab0aaa0ee42af825722d643f48c58d8d09da37b466a833719760602047cdd71b762e5c0008d270222023c62b90191a9a088c1b784f90bd6193467b8dd71b761cf43938cef1bda0cec87b81671006335480d81650652363437284bf0861023e3268cf70222375c6dd80011a4e00dc11d806308ce023c3db88370fc233bc6a6833b246904460888d6d03ea09546f8871f0e4a37b41288dba83eb35b4000874107561cf439f83b91b9a0d0439481ff1b7637b438891eb0b9a489a088c68718f204446e6834103fe14446dd41118d0e072c6798629022235b40008d2703ea315c11b803707660ee42fd85fd1bda363400887fd20860d4c6dd84d709b60daa343c3b307720da4326836682230ecc1dc811100fe01f41b3411180fe04446778df0822335b40008d2703ea315c11b80371a9a017c7d088092202022403c8cb30222369a0fac0731ada07d44109231245e000469382310756155439e83b90abe09446f6833123be1a1c127918b171a13d484d51df8e820ecc39f83b906d20d9c30f91de84a300043a083ab0e7a0ee412852318002349c3a0873d06060c3c8fe8deca45f20840fa800107561d0439e83b9245e09462fd825123f948be12a8df11ada1c7c6f65227a19a138c197482183ea42940ff8dcc83eb07d46a681cb19e6208412785f90d5e191a410c1f51a9a20846dd8dcd172f11846d34821839633cc6dd83410002349c6b6823107561cf41dc824f0bf6408c5cb8ded0d962e220fad22707660ee40fa836719de33dc0fa8dbb0002349c6b682310ab6157c6f8852109fa233412d8820a44f36ec6b6864d0e4a37c290dc5cd0e1d2e3e1d983b90dda0da45c751ef843a00046938233043e315c3498d4ca3bb451c8208bf4a0670a5414880b32065476e1348a0b08060f0462f803100ea194c8c38290a3a7100c13482f51fb636c40c6889123e600bc92e92149a9f10046a751c9876a0e9c1974c1f846a09ec60f51b78c0612328d6c0cd24f929c653a838314e130166028ad6a30f321404550e7803e439a600cab718022ae28bfc3c71ded41b62b48c4520da22028bac49f0b4d40be0788409205d3a5e2048e968ee7163c3b94881878e2202804c3fb201145be1c49054a27316042fa512b893e33361fb8ccca21f0ff480247d38f021f4a804c3892011441e3648756a207107c1314f2da3de21ea73ece7d046208d410f8f2c8eeb10043ba50f981ea0ad287ac3d323b543be2c09178a1db1eb43a650e3800209f40025051877a414270ec233043e08d470e50c587560ef4000828ea13b3b4c1138e0aa11703c4613425184a20cba429c3d710a5398613e8e60885f17a40228235085d2f9e5f39134a0ff0474045505f81b602ec091505180020a42808d16f22d140061e8827f032932ee2608cba9fd700041de83ab052135f61f8815f1af93fa620881b69fc7074c04b4fd3a0da10527abcf2b204d181611a86049e2700047894f238ada1b347f14eb787c219cc3ae4ea3a40e218c2664e958f0207b266bc67319ad39763c588729bcb3f4c8d24de187da3782429c38910a5361e1eb8d869bc30f0c90d923086970bc41bc86f7069536de7f481929b0f0bd41c483329ac30bd41c48d5f87f60d9a695d0170b4d34261fb857c99e30fb45c54cdf90f6332e7e1864a9977130c7594caf8aea163c3bf85b6992b3fec45a4c6b87fa427262ec5f12021314e2ba8c4f8b1616da595cb2b118d1f263e4902897ab0bd41ee90ee911b07140e383a0910f0fd4443488187da10523e4d00118c91eee362813901f916ee05d88a286a30d4468440858c22021464a85bb1d6d1a4e038918a8c6317ac318468d87a6196c2b3874c83af09ec01e81d70c1f41fc8e4460584623d322f2d01d0aea06da218c04508610c9e2ba8d5e84031894887400f80b6000464688808003) (q (ReplayFast.packedGroup 6 0x31e23184591b5600d46bc40b58e820ecc39f83b9010b193431283670e2101ae63d84891b7d017e0008235045233ea01bc001046a090461540358e821cf43038c308067179c23284671b21002603580410e861cf402f80610066013c01b86530c06122433f8691010a02d42ad85550abe002463d8c7308c230a46eb910919161c6c6434009877a0ecc1598001019600240028d1308c208da004c0a3007a09ec01a8d951a76045c1518a2b05d2002413c8810806b0dcc39e80350f9a1fec40987c70fee20dc308827b007a0a8c0588ba903fa0b9c00483e701c6031a065cdc31b3a11846d98dd7221216e2042c03300e601ac02f803709121d0c030873d0c0619fc019804f016a032c1de83b305661a44050811f010a04dc5d2827b0082107c5eb873f17c21cf45ef837302222d5459483f9030315bc3474137854a018c64b40858002344c67d80851925044620f81ad2175032e0008dc31b3a346c6418d430f9a411466240b58496411a051c235043e34ea01bc03300e6017c01b8032806b34cc23080351a6d00de02780372501018e2ad85550abe0a846554037a146028a019c05f00d601040008033006e02d40318d1304fa36fa05ac001185609f46234063808201ac02f8033006e018c35280b508ca046435681a680c7438c6cc40378002032c0888005187608d401b806310e90446065803300c21a9408880351e3630fa088c6a508ca1ab45df40cb806600046898d951b7e310c35185f1023208cc01b90870ff6204c42b82ed082212942cf90ba816b00cc051c5550921023600080a3011a345a051c27d04f631fa031c7f7106e018c69981cb19e6181c065406380ca2f8a019c06100021d0c3a0873d0c06122433f8691089e09740318033000a30ec6398d9d1a6604541518c1e80670ef41d982b3014608a401940a3800230bc67d8d4309b2319a019c0010c2a028c05a8c2b1a36318c23282a30066170205ac5eb04f607d461040a396d62d9423282a31895018e0008d131b2a310c63d8dc31a76387408c827b2141018600083bd07560a3c244905080bf01ac00087410306028c6898d951af202d413a81111886116408c82331692017c030806300ca329c6738d3b06aa072c31490371b86445407a869d144d04461de83ab0002024414740b580d6028c6bc8d95008202d403580a30082044401a80011a2608cc621821d043e34ec3498cc700e235e41de83b30aaa157c6d584ef09862ef413d82bd18f62f6c0e082b6822301ac0518d790002344c2fb8045030601043a085550e7a157c01a8dab02221b3c42187a903b20c0c3718dc709da130418187410e7a1ba460386cb1b8d04460358dab0002344c2fb80450aaa1cf42af8601233a371c88988430f52451c0ec40a38306000405180051ae23674308869b085e00040028d7108be30ec03981110f9a31cc02481808223000400285f7008a1d0439e87fd208621646cf86010dc212fc21940cb9b3e1c6c08840a38306010406580a3026d070602490a28147115c00081ff1a3608d40e080490242028c0508d4300da285465641ff800207fc111822919f640646918721046f00d468742238c22115c35280010446347c01a87271a1d088e00087410e7a180437086e3097e0ca47db8cb683ff184422b86a5085d04de2aa8137091907060008d1b0d16320a09bc0410306032c22b86a5026e312c0008c2b0c2210ba09bc0410306032c08c806b026e115c35281c1034f289c2ad81a683831d04227413788ae00042ad825d026e33ec61782350232069c4fe413788ae17a400083bd076608a41598b7b0546346c62580450501032e0008d030bd6032c13d8c6f026e34bc0e08c3703eb119401b82808383012403981818142046c9404137839633cc30080350649032e0008d030bd608d435287410e7a1cfc0c080cb186e119408c8037050221d469787fb039618a4679881310ae445430082ed181630342538d830e4e31d2065c3bd075600040c0828f009235fc0658d2f00e60284083811b04923272065c0490772157c0e5824b0d2601c405190ff026e032a0c0c0011a0608d435281c1186e06041de83b316d6092c6bf8d2f05660a8c5d241c18002340c232803710ea40fc6bf888f0c2218c20c1c5550915060601a81f88223368c3f08d32816b115401a8daa80d701043a187410aaa01ac0e58623049a178445d81f4811b09fc631406b8082188403588bb0aaa02d2035c03500020ef41d583b30e7a1cfc12b806b05660a440888c4b1b6636746e7808d08c61a8c4c18181177d044600081c10306343c69b8c3f022236ba0e0c001000a34cc6cc827d05461a5c0e0418380021a740c18c2f1856311c151827d03832e9c4bc81808307087400084630232060c69f8d170546186403281c11901060e2aa8183196207d62fe848a830700044c1899304fa0a8c67d41818c7232c2088c27d19d5023e10f8233185d02360008d1b04fa373a035c6a7083e1e4a020c0011a4e010403582351b9901ae02091ef19aa08740358df10222000469383ab0ab60ecc2aa873f0772157c31090fd1bda0cdc189808d1b1a13d42648bff17e21c746dd80150dea2fb41b8807f2362446486c8ffd1435023666a80011a4e37b418983b907560cdc3a187410aaa157c2fe84790bc236ec27884c5133501060358df102221d0c3a083b30772) (ReplayFast.packedGroup 6 0x5f219dc2d705c62622194c1cb039e3ae2192c1d312050c6e1cf920480d71f9c7e1806a85db0f9c1f4898e85d3072c0e78d5e85cf0fac1f6896685cb1614888839f119d0a662b88c4e851b0084015889b01b10a1e487837512310a162ec81cb0bbe073c1b3836d080e1c3a140c97d0d96262a13cc90f0d9624ea138c70b0cbd095616981cb039a0b74163898112f20ff415942518cc209443bc8551203a0e9c3284251875e1942127cd190fb507961029054822b4a0c6f98dfb022a392a028c3fd07ae09a402881e5076e224412a832e83cb07941fe826907ae093c06780d704a2355a0f2c24f07fa3f6413483d7051e07941388de701f60ada13bcf3910f509c685a8077221d0146134824f07ae0ff40288d7b11220f02028c3fd04d201447dc83d7049e0c6c1e08255990a094603c807f056108fe1288255047e08f4708425584a23bac1208e0a84a308c48fa405187fa093c32980311fb20f5c7fa80511871093e1eb83b90e7a1d040008331049e414430086e107ae0ee4000832f07fa0ef4127828f23e6051c42a424f87ae0ee4000832f06621d0c3a0873d07fa1084127878f20ce094437084eb0fb909463a183b907ae0004198873d07fa1084127878f20ce15548d4424f87ae0ee4000832f077a0ff412780af056d093e1eb873d0e7e0ff4210879107ae0ee4000832f02720cc43a0873d049e012c0a486e120461804142826304a1093e1eb83b900020cbc19887410e7a093c0a386e120461804356424f87fa093c1de81b5056e3ea407b4251811a2dc45b6903d1621093e2ad91188497149c8cd424998c2067a11dc7390ad6206a11cc271168d08de2bf816484471b342664217897205ac29042018e0e1c042f041ffa1621fac44041fd8ad231120fcc58319b907d62c085650f5a192a0ecc58f0f0e10043bb41d7878e36dc44041d58efe0f7c3af41c18ada050c75141a7850e0a2c1e040b1844e02c20b2c5650b4504de0d0812ba052288445740cb8fca22fc03540838ade1a3c03180e280d722bc63280638176194c64d40419f7e1c5401ec0db194900d6256857f0a0500ce039847108a2104c849400987721cfc1d98009006601ac01a864d06ce0a6201ac0350196002401e806b0c56000412d80411d3a018c2328c9880c70004315825b07720ecc1b4812b1865010669984651d3a30ba01ac0cb00d600cc01e862b0012010400083bd0766096c15880350106018c64b82a51a85020e3768009007a01ac40280330a46010400083ab0e7a1cfc1dc8b851706020c0b2833116ea1b2c09b4083801200f403588050e7a2e0c39f8b850dda032c01985230082020c3948137822216d45bf41118ace16045c585a307322e82041cd5108ae355201ac3bd07660ac4000862b04b62014291873d0e7e0ee41b48083006a46342da811116fe2e145c18b770ace4602088c2a1193a115c65040cb80d600f431580090002096c004803d00d60442063c5670b0243b2057c051015d020e04187290e4637a2041cd670e3635a2035c041001200f4019862918f201fc1dc83b309b6020c288836b0a2e18ac03581cb19e6031c3018001077a15542af8263056e03d48a984f50b6a442a063c001077a0ecc3068263056e013c07a80a080d7072c67986010d5a0d8a019c03d00121d0c01981cb00d60544100813680d7031c01981cb007a002400080cb1a1e35646ba823919e601ac44790df1b6501ae0008d0f008a356411c85eb207e171c0ec806b0c0209f46d740cb807a002400080cb0e5a33fa0b3c11301c1032e063803d0012032c8308d51046a35943088e9e81971cb401e40c7801200f401980c70d8a04da063c0c708c2072c6798d9f0c0e07e2063cdb502ce07e2019c03d018e00cc06541839ff631c20b2c165065e432a09bc28d199e3562088c80514ed032e004803d100a18ac0009129018f0024000803d0c56096c40280c700de029402781f914ed031e004803d07660ee41b38cef02a102d63a085550e7a157c37186e50c0e13ba035cd59061e36d201ec03d00d6002405a85fd0bf2060a05accb10bb24a12042c001010a33fc68f8311196d0216668830f062632f2035c03d077a0ecc03580850c46093c10b80a7023e0ada042c00900d60ecc1dc904b077a156c1d982b3117a125a035c0410122155403583630d4e1242035c0090ab60ecc1dc806b04aa0d9c127847b2232029a035c55f0ab6148472b40618d4e19fa01ec00900020eac1dc806b00c2096c0388085007a0cbc3ac80011a260ef41d58c7b051e09ec543403d810a01ac000806104b601c46898d5d0462012c0008d130142047c0908ca718f600f413d860f03a90216035800100c2096c03892371a263574118830f061a371c663804b0142047c0908ca718f6075c67986011b7d018603580011a2635741188061010a2e2418680b5198d0216042806a816b012c879406180d600046898d5d00e60214030830d2316331a042c07300020eac1dc918b065d01860008d131aba08c43a083b30e7e0ee40308d79016a021469d8d5d07660ee46e48369170d02d61d983b918f2365422a8dab0a26020a035c0011a26357411883ab0772310c13180b50662371c1878b8919c601860008d1300c22d9c13e827b00d502d600082631886344c6ae82311b2a046406389fd019634ec05a8b8f1b91032e2ad911908f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4143c287120509f6020882c811b0d4c13e808d11b206b4498408d811a1cf413e818905da0f7c7fa83e5039e072419b813906760a041c5831f06e60ecc1e28415105e1f9c2d488f685db0a040058391063e10c42cf827d05020dcc00581bd00d20bb423e83e301e6309a23ec569128e0afc4a443e3964a24aa176c8830f6610541f48908811b167c13e81890502002c010802d05da0e440a583e3080a0cec7fa8795011a240a176c27d0016167c0de8069063e0a041b9838b05da2c8c0c48415105a20d4465882b09c6252c4a8847d1d9a159c4a98b250e7e104c4a744e39206105441787e709c6038c49d44e38ad2400226dc53102c913661f583e712b109f618f828106e6002c48188fb078a0fac8d2882d105e1f9c13e81b711ee16cc26c893b01c6135c45744d98efe01044a0427d92060f1447d91a5105e1f9c1f5800b036e23dc2b9827d127615bc80080e284fb002c3ad867104f9135e3298a32853314dc14c44c98ace168a261d029094f04e4674447d929a398c4a8406983960734204806888630f0c1e2897c885f0d4c46c43bd817e063a1d9c97f128e26341f383c70dea10540eb882d0a9247b21bbc5750f1245821b4c00908250d4e18f82d712050cee39f840d1fe90c7e005891885d30d4c49242bd88163ea2140c28124ea48dc005891f013a18f40a642a5854a1052140d2750042009c22980a1023e002c48c828112050a9645c8734850f0afc484428183960afc15a890884fb24dc48c82d9120505360a6833b11c20b64477414d91d626cc16d898080c30a1c48a400b801610044a0800b00c20ff40a6838f11fe242415e890282a3072c0e4896d0dea0dfc797821f1de105360e4800b074601840e783310d8a05441ff83e5029a23ec2c486f50ed6233c7e1893b120623dc1e98fce829b01840e4800b0746073c1978331004200b436e814c82a3002c1fd891481470f4c32d84990951018600583ff11f6018400584011281018600580a300160fec0a8891507ca243c39d818700c105462c4800b07ca072c46787f10342036c1f2876d08320212051c3fd1211021615282a31d15018617891991205017e29e91608017002c02f802d0042052c0308085011b174c2ef873d0dc615542af81c91a4e37b413d827d05d2323c8f48ddc810b00b4010814b0ba6177c39e86e3083e0214487406180be174c2ef800b0e7a1b8c2ee82811bda01843c7867f1312374c3518d9e80c3072402f85d30bbe002c39e86e30502347c0e58d47043e25ac4c5873f131a37b4004897d130e1e442b385810c7a20e491b88bf071a232c76b897e80bf017c00583ab0e7a17742e981cf0392028c1c7927508420cc419780610d8a04e4192808d131603f44a340a380be002c1d585550e7a17742e981cf0392028c2108331065e32e403084eb0915028e02f800b0712028c00581510e7e25020a8c5df0e7e176438881cb039205446a6821f1a4d054639e85dd0ba6072c0e681c900c20acc0a88d1b19f6348c15186f5131d05460e5821f1a9234fc37a827d12fd028e1c480a280bf002c1d5873d00be0c7c1b4838902a10da64ba81cf03920cc419786c5027203f44a2431f871e48da0a8c73f12ee0eac39e85d90bbe073c0e4871112de1bd40518dc906620cbc65c84e302a1028e4b785df0e7e176438889770dea107c6f8405f8396072402f80a31a25002e0e681cf00160f6c1e0855700620ecc3298c7d0ec62dbc18f8c6906d20ddc013808b017606240e581c9234609744a2895512e225cc4b585830a6215b42d1901725150da62ec85d30c823f341c7809d24e90c7e00581cd039e0f6c1e08b6f0aae00c432987630bb2174c2ef86e7063e3f3421a82ea863f07340e7800b07b60f040188653004e022c0a981c9083e0c94881823f11fd002e005831f039a009c0e7841b06d1002e18f837700160f5c4c585d30bbe1b8c14083d712fa251c0e4841d01fa3da479281391dd9002e18f800b06ef073401381cf06d30f04192808a8017107418f800b064a072413f8e60864b0084015812101b10c7e18f841b07ae49d41de88fe863f0c7c00585d3039607342ef81cf03920f0421091a311fe0e3c37181c91a4a37ac13e8280863f07340e7841d0782107c0e481cb234649d447f42e984aa267c36689bc84ab1b2c364899a801700c47fa8255001501a607882b080170f5c0e58021004e07241b4821d0836107473e890f085e0ba408f8121014a114c23f847d070a00b4010814b064a072c0e480051cf23a6c7698e551dca3ba415080690076130c00542e9843a00840e488e1063e074c17488e906ee3bca217c3d706d20ef6487841b03960724192909d044a08f47044369877a23fc1eb85d30bbe107437188f7127610bc1b48930885f06c446c4369839210bc4708369217a09ec792442f813a06ac48f827911f614d42c18746877b072c0e4842f11fd09560188ff504aa23fc1de81cb039210be20d8258877b041c0108027013e0ef420d9236877b0f5c0e483bd022e001413d8902877b095c10e80210056041c06c85dd0ba6009c01681c90142052c229863d08fe11f433f8e671cbe39947378eff1ca10ece010802700560364045436f839a073c1ec8a251c4a0f021b4c8f30d96239a1b1c67d07c228921aac3ff07b63fd21a9c90f028623da1a0c1cb004e00b40e7817923ae) (ReplayFast.packedGroup 6 0x3c5c598436f896214dc290436d881201821b1c57b0ec50d86130804d04b50d6e038804d0c123c4a1acc36106b60f02056c067015a1e821aac2fb228102c603f80b08387070c0614353882631e2194c4b320910c66101830d9e1a123a183c60500090b9e1c1802a84630f0c11841cf8806073a01ac5250069069e00081a684970fc4125428382863c8a0f8c3ad03e102c6000828280bf15c402f406580ca02c2128c77d04a1085e2cb8216857b0f648fd42a187f645ba14fc57b0db10a761d78d6e8397072c679428d8cd23412143c00119f50a060008c2a84f30004689423186ea46120ffc40509a5073e7d48d4a839b101c92c41c980020c620dfc407204d0696209818d031611348d6802f087a42220a8c5950fa5053617e86c28297126c24f8b94826f3ecc8328b30810b1df473b406390563eca01fc44106d100ae7e985a2804f035477a40219206072c0e681cf0392008401383d9144a0a3c3298031007e0694030841707f610640318069023a00aa034c0851d320a847a0406387b22894329803100c607340e4828f0bb2177c4cc88e3131e048493a871102a1018e0e681cf0e7e10041e0403f927607340e483d9051e02ec5128653114623da013c021120607340e48027144a080c7dc83e11232243c05d803f05960fa406a88f711e615bc1c1868e807f23dc4cb856f115e1fb44648838804f00844818919004e00fa030c73d103d00fe48482cd126d009e484867312760fa447b83c7030a194c0e581c90e72319407188bf118e0dcc3d881372052243c183830d0e2e0a7414f8edc8043008448189190396443a010c903004210440e4802707c2335c0a640278042104403181bc804323dc0e483c70042009c01f91a5105e0e7c1b1893a807f01a44aa8363078e07240e6806912c60c6c4ac802d88062fa2013c3c700d2072416f81ff12be06e415e896305ce0e7c01f402180d2008447f81ff11f500861b981c9039a01a420885d303960084013802d039e49d404e8009046201840a58a0b23b60ca486183e1037e046c1ac90cd02f2145427984b1040614743df423186e6073c1ee91db050107fe87881ff05be072411889cb12a646940dc882f073e2732118c1cb03920dec1128231070226b467d8cf91fb626820ffc2df039607247d481ff0746100c1b9837b044a08c45128e7d134e1a9c77141ff876646920ddc61b1e0506e61f08cd6834b09e4083873d06a60f840d28ff506de06e20d2c28706a60f840e483e5034a07fc20b83fd1eca0a320d2c1bb08120d540d289b3059626521aac35307c219cc512428786a60f84143827913dd069617182cf132100ae013802b034a04121a0c05d09ed075e2b681430706075a0ddc27903750a3649b8941121234c447d427984f203441a94279820e0d041468278829b0d8c0a64341820e1e2413c802100560d8c06c4279839a072413c814d07c20a3a13cc1cd03920f6c147800a83ff062439e8354837f07fc47b4063837e018c13c428186fa245213cc28106d9018e49d806311ee174c010802d0bbe09e449d81bf026e23da12ac0bb203d06fe03188f70ba6008401685df037e1b8c0a58ce903ff095449d41bf91ee018c1b983c703fe24ec47d83eb234a398c0bb882f124a1b140df41ff91ee0dcc49d81ad11b20b5c48183dd03fe0a1c4a042e9829633a2142c6c5094d09e6371814b19d209520dfc7e7098504de1ee834080c724ec47b8063026e10bc09b8937035a0b8c46c4137805a009c0bc83c7037e235c49588fb07d6161c1428279234a398c1248303105a20bc0ac815d1f7e1f9c09b428586e60df4142891484f315bc1e382e9119209e43a542e9878e1ecc8d288fa84ab095417480fc83cb0e2c0f2436d92060b4447f4341839e0724172c3310f760cba0ffc3ed078e073c0e4856f02ee354c0eb406391ee018c2ef85d90e1e072c0ff837306820db20ffc94107da0b940ff89be85cb25041f685df0bb21c3c1e381cb039e07242b782e502ee075c36286cb0272267419b83a307ba1afc4c282d7035a23b2172c3ed03fd018e47b83c7039e072403189cd138626b423e83e722fe05dc416882f0d8a1b2c7df87e7134233f4814896702720cdc1ee898d19ca06b447a406387da0b94440882d105e232c3f390b1137e038c03188ae85cb0dcc0e4837d070e26ac4d2896f0de60b94140447d86fa26b2218c44100110cee2c7833a885f1e0c28d440f8b1e456a1d9c82d1f7e0f8a1c8c3c90706379441c433b8f06309218fd01516490bb6295917282ef46fc20a408d811a1b1414083730016174c2ef81770dc60e2c48c893b122a23dc59191bf24050a1e0c4833a82ef0c7c1408287071605dc176800b036e24ac4878de112820c9620383238efe409a143c177063e0bb40468281001613641c886dd11f6245449589250497057c1254177863e0bb439e808d05020dcc00581b702ee0ecc1c583230bca194c0188ff500160c942058286864b13640e5840e82ef002c1768281011a06dc2c5831f0e7a0dcc2ec81cb004e00b42ef87550efe16d41738325071605dc38885210ac23fd4207c40f11ee0f1c20a882d1f7e250447d83e3a0d21c52192c2ed001602340db85b50f12162c2ba873d0ba6072c0108027005a177c0e486e7029612c4277915d04ba0c9404585628767174c2ef82990dcd0bb60058919085e)) (q (ReplayFast.packedGroup 6 0x39dc33883a91e0a1d6a061c187084e109439c856f0196184442689270b0e14dc49640598f061e2402c88f88113001c2918c9f11f224e43c1878900b3250c49e80178082032a003c8f9000e070c1e381d500120fac009882d008208ec4a140139dee0b6420a837307060b3449e8917120a244448583e10ab9001e348862d0b6a003424e85b10386004c25f8006802716d42d881d50846004c2458a051eed004e2da85b103aa00248ae8dcb225900362118f7322ba3e2a003c3c70a4605143f380c301121524316869107d6108c00b8013001a001c070846b108a3efc0d082cd02ce1f3c1168058828b20bc0cd40e18a460f1c34883eb01c206843f987af09fe0162070c3c70d22005c009800d000e01640a280e10fa9016602c818e8113152429183c70c5a1a441f581d508460e0c8d2882d106620c47df884b0f5e0684234846b0e6e127404485e700b302ec80f8c3d22ba0164756408986061a44211800d000e0c4c2518089043a191c2df8f768947004c00687b701c3226416680e081870f1c316869103aa108c009800d000e128c417883310621f9c42587af03264654234846b0176127480f84ff06060e0c39b83130b7e087404487b90f8a0b6406145bf8c8e3c3478f44ff8b92005c00680070b7e05143eb87a50f7222ac04486d1070e1cda251c3c707d6005c009800705b21054171838303361f9c0c99195028a128c061419b87d60b3420a838707063bdc31685c90846004c00680070b8a16fc46787f1108e22c4234846b0d3a022489a87b90f6e22a444c88ad0da2038439781a1033613fc37f41c38c5a0fac2118013001a001c16c8613193e148c041806b070e211c171846908d61a8c04481c31145184e34884110e8a1e4c16c81990c2606ca36cc00900151b4e00487bc8d9f15cc3388789244a0bac3ad80551f951b0e27e8c708d7f040c65246938dda1402345c61112791a1e4dd8611139119ae027833c8c1f06b446d43b187620c8a302cf7b22ba3daa11dccaf127907560ea88fd035a19ac30781d50c0a23744b2857522c208ec0ea878905c62582302c8db0b2219ac34385750b6e1e2430246878c1e24f2330c3ed0cc102be24680af091519ae307823b0a4614ec33583ed0cc224b2335c1d5127a250c47e840d0645070636681c08cc3109c2c286f323ca42c230cc7e71ae51816302823a8c1f23e42dd823b11b618640ea88fd1286062439f8927116a1b2491d88c91b42244448287b3059645fc30745bb9a02194c2dd90708c3308ec22088f9125a15bc1f681850e72109c21285851036233c858460d8ade108c21386c9099508ee48d81af047517c62b78423084e3c8436490988477075447e40af8ea219f427980af2015075611d81d5195e250c11d860d0f1a246c2f888db0c1a08ec020882d0f1223e449c82d9120a0b3406a844501161cf491f917f12222414307c90b1fb6245a306c23b0aea07548b045f1847615d40ea91610f1a1e2449c82e3123513161e491a4847717c449e823b08221314493860d0b0e24b4307805e8c1b24f42f8823b0c1a1862262c739030e109c212856b098a213445f88b4898b0fac2c48587128624b4731837d1e1e245a11dc661123606c446d88f90476161c30a423b87aa15ac39c8187084e109411d884d0fe21f9445f8cdd205245c4457890b098a241405d874f0ca64032330c9270c36017c48d86318f0e250a30dc5890e72061c213842511f215bc42680ca8c330f2439c8187084e1094426882d117e46943958f188be317c430ac4411259184621184270d9215ac84c88b48c1f246c2c581d5096218444a187831272183c16c8613920a0b34878890a8c2324f448d83c90eca31dc3c9882d234a3bdc91f8373070e245c488890105ea18f472c890b05960afc46d8905013a3362307c2e311b517c649e85f10c1b15bc47c460585c624e22f4c5e910d62cc22f8c1870b0e1ce421384251036209c4178867118e140437686f31286076448d83c907d6308a0eac1870a4614ec29e892d124e161c125891703aa24f42b585f083ab161c0c384270c0a140443381d50ada23e2302c6ed0de6250c3bf8c508be3108c21384250e721b2478a884e83ab1094213823b127a15d440084230be2132c39d86c50d9a250c0ea89108bef0f5c85741df83be18e413145f1884a109c40d45eb880645522f4c54b0a921bcc28045e7a342063a2f2c3d50951178633384c28bbf0df41bc8ab08bbb01e446645d988060e348aa45d387f6317c1028d8e8b8f0fb41e48c750ace1054392872b1e2e44ca2e0c5671952168a2dcc22704663b821a3cf3b068e3b222d4c0f1056915c624f9176834b2acc522814315bd002e00581a4849f002c1274201801608022aec00b23a5156e00590328aaf002c8d64555801632c22a8c00b1db114fe0058b128a3b002c84841cd801607320ffc00b03fd135600584d48a2b002c6bb40f7801603da27ac00b1a3113c6005911489db002c8c944eb801619aa271c00b233d136600586da81cf002c07344d380161b4a261c00b0bc100be005802e896703cc0de408d8466387a010c2271c29002e01084b30015008648c808d05a20082046c8ff011a12ce13a8020894f3cac28d447d8ca6228a217c3b10aba1de220bd16920223e2c22f8e3c8767160c1cf43af882248b21d1cfbf01950e7e24f8fc486f7) (ReplayFast.packedGroup 6 0x2bac1b785bb0b810dbe43c887b11961f9c7e18ed7205220e43ce8ac702720dbc55b45e78b7632a22dfc5691681153e06d8e7e8a933ffc43d431387120c4a0cec2050572036c0ce44ff85822a92279c6dd10da0b9628a900a82fb0f740ed82f505c904c6098817c89933cfc80a84da896704c463581f102fb01ec0be44a38ce6166c39e818909ca15ec91282eb20fa181c82d80d70aa2110c21f446b8bca11a634b8a00884f16ec6fe442580ce037c1a2c7e706890f964168879117e1054264872b11a90e763c3817e868b001c1ea856f20520654093803b0f350c7e1fc873b030e3efc46583450e2d0c4e1eb82f518da004a152c2f507163962142c3c91dae1fac77b423b8ade1f9445f900118c907560cc81b48113001c36580671fda03f44638127027e1ec40b188af0f3e1f7a009c7f1119e31c48cb86ed02aa4022003c00709fe001c2a48312800f022430d840d06263d5c189839d0afe0a1411d89b10026186c04480070f3207542f3423b86260e742bf892d11f20c4c30d8089081a16fc1f286110e160a942d388830f6645fc11d42a58c36004c044840d0b7e1c2c47c83130dda0f9430883c70e7e062411d837d07ce3d5c664831f054a1a7c478800b0d0d0f96009893c873b004c47c83130ad20614213842509e6201a1cdc2011a39004e30d8089244624e41f280130c36022470684e5059a0b644bd423b8c361cfc04481890826268a009c8f9062615a421384690b4610940c288070736220c3d9839d0e8a186c39f8089244608ec00989388477186c044922311f20c4c2b4842708d2168c43c8865050a26d411d89af1a3a110437689f7136111a630d8089050a0c4c2bf84691362488c4da823b088226ba234c3130afe11ac234892c88d723e41e386c50c36022418985691dee0df41f388310d1e1ebc05d87330dda27fc3a98751092111a648b8089050a001c211c4b3184d0f96142891a84770c4c211862d093208ec23442858c26250c23584a311f20a1449e83d50e720c4c2b48185084e10941f2854f104e1fb446388af23961d321f2c73f08d60f94251446b88d6022604488fc88d717c418988f9050a24f430981ab11b6249c235849f0b4e20f430645f1862623e42b48427084a0a1449e8739030a201c04486130be225a43078189082616ec00445f1862623e42b48427084a0a1449e8739030a201c39f83e5862615fc044892d11fa062420942858c26250c04487d30b3a23f2044c8f9062615a41f2808909e60a12044c089094513ce39c893c8113022439c85f0811323e40c28425084e0c4c2b48583104e231c04484f30d8a1e742f8c3e512790226189858307ca04e4044893c89e723e41f286150a4613cc47c8185084a109c18985690b06209c46383e50be2194c6328435102a26dc2588529138117c647c83130ad2160c2128427030a153c3f68dc103290f962f883e50c36054448d461b8c26250a2f8c199000e3fa2251c4a306250f9647c83130ad217c41f282850332184c00385411b7206dc3c089428be3066430988f9062615a400384ff050a06dc2f8894289ff13fc18945f18af2108c3c085f11b16137c6dc461587aa24f2309c8f9062615a421384250e7606142c088070a6a24848c7887b164a1852307c3130afe16044e2460581764892044c8f9030a109c21280888be30f6c3c0875e8bd30f1c0af858704910bbe178837905dd179e25987c28b9310f407084968b8b1c743a545bf8b321dea276c59709da06a22a4c5350882248227fc52b1259128e298892688d7250c8d3893887cb14ac29889b886df1b146c3431f8e7e159c3a282e3063e20bc4188fc30f5e490c329836f08261a1a1b7c36f1e561bb4354862b0e690dbe795880a863f0f242ca8ef7082a0f943bd870b1eae26a2189c00712650a162138425030e160c403423b8b4e212443e422d81ea3b7a0eac51f13fd070e3038a108337159c18f883881c303848244167905645d2070c4b50a2901662cc87d2800f001c02c891a81571dfc0bf405980b241ac4a1405991f202ac02c81d5035e059c47e81850bd203820c7c1391b0d016602c892c82cf14b449040e18e76109c21285850de621a202cc05901c2236a0a2c78d113503860d880aa80b3016429b892700b2148c47c85f111f2051449e8861109602ac02c852303aa2dbc21189211272127407041458ada02ac02c85230846109c26586c5064e24f2070c62d08d102be22680a080b30164055c0071235016602c8c9e811340a42b780aa80b318c40d7878d127a186c47e400d9f861f9c81482850f39001e0ea892102ce001c2da81ad0d7e0034003852303aa0164367808880b3001c0d681890b6a16c42c681d50012158c19484cf203e122c33a84e3238a18843ac8416801b24e4316800d093a0b344724007993e001c47e860f015e016407087890111038602c8423127218b424e8604815f041c0ea8009000e104407088f9028a1dfc057895d12d214b433040af8b1a16cc0ea800911f205140c480af209210f425a85151949059e00388fc828b10440ea8009020e0384003893d00d620bc165917f028a25744ad89570a5a19844b4865f194a1c248b241458d7e242a070cc5b0825030e2c5836e81131a2c49340598a66249a003c007127202242b9858d03aa002402c8c2511f2030c07082990d9e24f2070c543127a))) (q (q (ReplayFast.packedGroup 6 0x19d418c84130a2a053c2a3809906aa450417f8649042d03fe9168075014e1e0403a8edf24ee48b43c2864701fe052c20f888a81ff01d476f9277245a107c07f8225106503fe20f81a301fe0cfc9398224867f499c288875f0a2e1d7c761833f14e5156e6138fb109d9154623d82248603429c74641dd9c6a043c74840759dbe01d40ee8441209d077676f8075245a106474281a30aa2156c220806d0142077402482030cde0c022adc5511dbe01d40368e85088202840ee804904061a9c28b884e8aa33b7c0d1922d0b3e01d403684191d0a0f642a8886706cf0774024828f04060ed46d683670f22083433c88688aa301d47428edf08820dae03680a10092145c225880280eb11042cf887500e90c062a8836b089621820efca03007d01de258866080eb3b7c9168e850b3e0f6450183590cea3fac807830100ea06d40ef863d00ee33642ad814f06a9077e2a383d906b219d47f58a03060201d480781df01310c061ac83010a8e18f45094301914e0d6433a900f1fd6077c501841907b20c0404cc0ff0fc20d044028217029e02621acc44106b2280c0da80090ebe1e442bd867d201e1e6a1acc4410fe501d603a81a320f241cc1ac86a704c1207e0ed91c91fcd0c060ef925f06820c0440f88210c6a01dc83c43018b261484226830121d121d60048b9089df12c419e804f009613ba2a8c44b0e0a1542436ca3d115e2aaa435ce850fe521a61da826d06d61c14261414d896e05323f9c5170fe502be02480ae90cf1104050486185fa15420b6c16d06a9200e0ee884f1dce080a3f9cca304b10536382814c84b309843f982588ab709ac2ad47cf840619ec4018d4e844b1f3c11e822490b3042c74948578e821ee47f5485595de2c0c55d923b149921463dc881080ef01dc0368260909f077412d484d984e06d23b0c7f11f7e1f9c7e188790ec1212e0d181b490672c6c4194849908e3e1434d8f8c908f1a5c3508f86908b035c06781b5083213b2421c1db1ad63f9a420c59f106a0b3c7404037806e310a41ece41044e3cea41acaa30a5e2a82112c2251c3108a670c82291c6920ce53781f914a520c638887b89043157c92883c0815f1104057481f896e494440dcdd9098520561e783cd1669116e233845b1c55204e1ea88cf1e0e234a408c3dd1fc120263ef84d4900b112c2a8443b8dbe10ea2a6c2e305960b745c044db8a9a136a29fc57b0a7d200e14682008ff73c842988b2a8ff310f406b848e8ebf1c2c68e46e787c2154c25b875f0dce40723f9c5ff0c7d14462888d1c86db09a41b6474f90f6220c3d9874e8633035c80783188fd73efc73887148fc314543d247df8316478a3edc4b70f711e963d280cf005d1f663fc89e0867f3ccc19f8f4a8fab0fac59647cf9c46089c79445df8f9e177c3ea47d782ea05b401747d587062aba3e7c5df15811f361678ad88ccb1994337839a86870fb443c834311051f1e50e8fa28f8b0bd41b847b98cf619a426147a58f4a00ba3dbc5670aca28ba3dac5070fa1042e089810b1cd9133636484cc8f5b072414747a98c962bca3d3c2e3160910ee21d8e3e8f4b09ac05c47a185960b8c554479b8f3614523cfc2cf16f11e6e25c87d08f2b0f0c92746e78cf21b9a3bdc53115e51de61658aac811b02347714777871e47423b6c60f113617060b1860f0f1a2bd44f181630c1e1e043c585c114922a443b6849f182e3b54877476da2ee1aee2c08afa8b83058c20f85c100a21064307878d07b606d450182690e7a0f0435d924b24991aee35d84e48b83278c0b1860f0f1617023b5c32115e91c7e31986b082c72b54307871f037a03440b1475987062ada3aac02508a104c609882b08be30a3426141638be2278a00cc16321b600623a9c13323a91c7e4f1871f15a91d468e6917e86370df418d474f87923f5c8d240ad8bda02b23a3c3cd03291cde2e88d068e5f194c72341098d8212f2056c0ad0211172639f859d0b911ca63c2914a8e4f102c7ab47218fce36f224dc49b22ed1ad631783850e6d1a1e1e984c883f3160c3da81f88c1f183c57c46238d5e188c358460f93c60dbc34383c90d6a2bec1f682cb154a183c53180410fca20b420a82e305ba2bdc53d85f10cea492c5248ac7115e0dd405d9077156d1ad64f186b5081e1c7e1718af68d6b278c1658aa48d131ad4344471d8ad6490a344c68910821ba2388c74120b102b644b86e8800f001c056412b800e04aa00cc00700311bfe00387a68dd3001c42845cb800e172a370c6c918211a1e1b789e315aa1b84374878f0db61a1a374caf714921ba452481af14c648441ce8afa8dd3338454846e398f20ad2370cad506de278c5528a490dc206bc53180dd234e2bec1d187148dc3278c2e0c5c115491b6e64f84730d611b4687281788d0f163434346cf899e4122354c38d24520e9462f468b9936438480f46238ca600c42fc83d9057a09a485a910f0cca09343118d3909861d041a84687892e1774358461b9936186c80f466180121f42318c1171c99186e00e90e08c2b101c309c783204d184621484ca86df0dbc0da89e315aa0b2c552860f9fbe17c616b8a9086df2bd40da89e315f217c41b78a49242e2bdc6708d5b1521063e0c790288be317c41b7460d8fce3f0c303c8af239631922f8c9e3154a469c2e0c2cf15ed0dbe57d8af9149216042b383d50992) (ReplayFast.packedGroup 6 0x223a454c3cf07aa28fa266c4ad0999229e1f68c952161226637a8ac6867b1a045f3426d84da0cf456c426d859a09b244bc5dd092d224e3798a90911f1bcc55248758de62922435c6f315f10e0651c8381147d131692984c4908706640d9412f964204ba3ddc1db1fce210c3dd91c890d30b5c4f548678ca61aba129c78b04a52186790812a88472b5c6f0842315e9216615f8aa68edf33f4340876e90ab092c57a484f95ae2bf416c8a928a031bcc2568500909b0b3c52b484785862a62422c2bf15511f3e16c87ce8ea31bd43a8484181ea306a41ecf6d1ef6117471a483385c629d2414c2e313bd20865218ad302862ac2375ca71070a1baa40dc81b153e1e844eb481b859a0b3c4ee4815835e299a407c1af14d5201616789ea90070b8454047f3824e04aa0bbc6cb070605da3e7c2e313a91f1e16d8a8a8df706b453340c382aa030a37ccb07206a2b321afc35f1a89093e2e6824e8def15e436e91bc8d2b16043f287e70fda232c43d88c9226a1a542d2450587e21bdc28245cb8e760fdc58a88290df21bec2e5476f8fea234c3b747b787163f022d4c59d20c603c42d483650f851d8e148920f0ec518de1ee86368eef1e04429476d87ae05ec87382f5071248a48da475f81ea0ae23aecfc30fce3d62355c26f0d55172e3d185ca8b8f1ebc6c2407ba0120a84873807b218207ba030c0610967040c2598c48812b03bc04a81228b8b1bcc58a423d871208f21f2c3c907da160463a85c707ca20bc4658fc30b8a44ca394c0f50d5a02c415a4723a516030400340899fda22fc7df919701121c52390cf2d0b4d1c161698a388ba70e342e946e7960a27ac16d8a988dbf110429046b3871e47ea355c403215d1a860768207056919ce1e483c7161d094e1ed91fb07fa09a475b81b90ce61a848fb82530d651a863398d20874f0e9c8b346798b2a1ca2337c38900a119ae603920717e9199624f8b2b0d1905ce0b990088cc31104573464988822912319c531151d18c631c86b28c4706ac53441e98a6a297a0a4c6df029207a22fbc535154117a62cf8e808b9313646b1455d85822a622adc3f714ad148629a853115bd14462988aa289e30fc42f44217883e08fa109c217020e084a263c6a3108d11fe3c7862288e306242e442378a4a08da1cdc3fb0bed0d6e123835a86531d041944393878620521b8c01d0ed90dae238866a86d309a450540b1991a02c20f2c40303c905de1e3817684930fac124436787ba15721aac7f106a3374438a434185963be219ec2bf15290bfe54282d915510a5629a8441154109b61618a8a847b0f7402641e787ba199411e829503ce09b41cd423d8cca080a112cecd1511085e10b8bd905b62e8a10bc2cf05822ee2109c2e319820b5c5d341bb940e2a2c1608a9e8223164c10b8f9e815f450c68e407584b63c9c130401d86820072036d18113b501367e182fe803b13a4220801d03120da200ec59f036a01d491680af07fe167c00e806d10a6044451689d30882151c053883c803b167c0da859f015e48b400e807507b2053c3ec804d0ce63adc1aa8213037648a487e86aa837701d42cf922d003a0f64057814f145a1f6419e804d0ce63adc10985470dce165c0cc880f2442087475485210a2e229c75081bb1ce5084e1ec83ff0842280c8dd839302e608944264111a276084a057c0af0a22044402e801c822348b400e878b00ea287437280af067a167c20f89d306a21f640a781110a8e3a9423f823d1c050d666488f9a822328b43db89eb0dca1f640a78a1d1d4a3aac3918b150222285a057c01d0b3e442c916878b00ea107c1a881db00ba02bc03884410142012c8e49024815f01d4916878b06a201741ac86a7015e3bf21a8ca2d06a10d66516841f04b6076c1a8c6e50fb2053c50e8ea6867b48b48d3801d80ea00744eb82c913cd0bfe85687208427309c109855a803b01d400e89d284b31a04684404d8dca2874759401d8882007444d8075001248b42cf8a0300da104c7ee859f0a8e0132036c3d90eed013637287c6803b1104026922d0b3e0964036801d1d760e341ac406d87b20fec1c681a306b201b41b380a084b30134435922d083e0daa026c4410b3e213428b859f245a3a1412c82ff009a0cf217fc25b08963f342728791108a1f3a12cc44b04b10bf612082271e7905ae12082331e3d052e134821110ae0d4203ac07502d6040c274407589d201d488f807505fa052a0b8c6a11f25052e22082ff03120024209814b02e10bf62208075223e167c004859300ea48b450184c707b2226c3bb8171093e21520b8c59f0a8e21047c1416b89d248b403a859307fe06a40b581710f4a035c085422587b20ffc210880f0d621abc58b85f90c66089417e84f0844b1c14386822485fb0bf41b8455187f61c4228ad2470232044c700410b821618c442c45118882029a1aad01d0eba15e48be430f861e3a3a03ac0750683167c7ef81b4867f083c63542ff85c20b1c55442178e7a085a112c34f1035085e2bc8e8683f728e45408f2114f103fe2fc920a80eb110403a4099896e1efa03ac593245a01d4053800901321e2c32380ff029619f460e84e50af6122c06b8fcb20b607ec5d740ffa45a026407f8075014e1e2c20f855124ce169c43c88cb14fe29bc89c8a828133167c03a8edf014e03fc3c884e90b3e0d0400481890346)) (q (ReplayFast.packedGroup 6 0x1bcc41d41f3859e2aea03ac26100de01d20f3c25b06c207ca02ec87b046d00d602e88dd03f606ac52185690b962a2c0f38ad5164a21e4432840d084605540b4803515a5172e0d584a704cf0b0c56c41e78b3e079c13345c58c1a21ea0b4c73f0312104c0b4426784a221520fdc5cb00ba17140fd89cf169a0dc42bf801d0b3a39d42d1887b0fce3f0c13387d313d1099e2ce873f03123c844578c6513c202ec329904908e2391a0fdc5cb0b8a01740fd84a70b3a1f4c1678b0283f7159c1b8859d0e7e06240fd904908e2099c592863310f50a5e2b3849f0bca1694329887b0c32391a0fdc7450ace0dc42bf801d0642168c43d87e71f86099c45790290f3a319405d81390d8a194c14b82c703f5099e25382668b97017425385cb0bd2279a2e5c5c500ba1b9c3c084a70b962a5c16d8b028b97167439f81890b3e159c2e5803f209211c41b78b250a5621ec32e86338fce3f0c37e45cb8b9618cc298866524d5078e0f192788dfb22bc63280bb0e5d1b9e28d805c8b971b9c54b8a4f0b962c0a373c65d0dce1b243fd8da1093e2a52373ca8f0ccb3384577465d9476199452646118a462e6c65445e9858627522f3ca4d22f22a522e2c05d11ba129c3e689dc89d72b6c5699107151505ce29584ea80bb237402e81730356290a279c581099105ce02e88dd148605cc4e78b6f04cf0b3c5264173831229442c08173003a28ec52783d3007e13245234173949e21d445e883a82533c84562405d83220172056c5810ad2168c43d8fc30afa1cec0c283d5018e1d2c44680ac80bb01740b9812913d60b3c58241298ad20fdc0948267064215f458a86810de60dc45e44267825215a413386dd10e613942e090b70b89099e2b4860f0bce1712094c3f70b0215a4094832104cd04a62b4812910e617042e2859b03121cf482484b50a4613ca094c3f70b0215a430785e70afa04a48bc86811469179e30785290bce37f42dd89e88bcf15a48958b030b762b920b9c189007e00740b986e68b97127c695917a82e700742b483f702e618cc2be8681152905ce1fb85810ad2099c0b98a2c84cf45e42be868113cd05ce2b4912b088217a202ec05d0ad205cc133860f0b9615fc58383d50bce30b443d87e71f8622bc3a680bb0ca6415c2648af28c0b340424b85dd0d5901762cd84a300b9179e29285290bce0c8433a859b031216ec3fc8605092d179e3088a8e8b97183c26bc56911c5099e2cd827500ba183c2bf8267160e135c473852515e5135e1e885690aee12bc616887b0fce3f0c94584d70e9912be29485bb15d1099e2cd827500ba183c25785e7064204a61fb873b04ce0f442b48185185a15f458a80c710f221ec44186830dfa197438b87e7111a172c09481928bcf183c2bf8e0f11c912be2cd827500ba183c2b484af0bce1712302c00901c112be16089e882e7166c46e8189003a017401f84af0c662a642b48581162a4604376860507aa13245d88173176d18165dd8173176912be0c4859b007e007402e84af160e27ac8ff8af2895f099c1e884f90ad2061439d858107ee1b7c2be8b152302168c8bc86830dde21e443d87170fce06540c980bd0c0a1e8c3d58819100e12bc26489e891cf45e44f548e5a2f227a2471c52b0b89009e06a86751eaa009a27ac3df09e923862958aa491bb06441d748bd8a56292242cc37d159521563cc89ff081a108c220864c909f076c01348018a561d4e65483210b762be2391c2d9147505a6206873f0aee05a43a9463189322b9a0f3c0d503cd18462dd8a8c8c0b061409487170e761ce45834493817611c424944f58dba21cc8e7879689d71bcc5c5405d87be39dc912805d092e116e02490ce861b035433a830d004d11561a483290f710f9e39b84bc85d742b41a442ab85560b46168845b10790b4622a846108c638ba155c2ab1c6505e603e8178834f0f8436e8c690662194c01881a681e303c4128c0d5183905be06a8bea81e305bc5b78ad707ce0b4452583ed02de03c41ef91cf0d8a15ec3388c6916de2bb42b682eb15ea13ac6cb825089d7309c08e849085d7149c25690b1119e200430882ea87cf05bc5b781b685a305bc07883df010a2c02128c6050d1d093e07491828463164c3ef855681e305bc5b78a9315722b5c0db824f02de292c56482f107ce06141e5922316021cec91f86f510b220b411880f1081248ac38b424f82de2dbc56b8a93049e0b4453e424f836e0944127442381e63bba128c4231571093e0b78b010efa094412781b713fe1c0c27a84eb0c6105be57e87230356213a0b4c40d01e63bbc45e816f02d2155a391ca9314ca213c93083fd11ba215439e8ac914961bd41e8903518e20c144e38af511a61f943fa919702ae24bc14d810700162bb42b6872290ab215458048dd909e21549308b01024a0b5453e485594ca237442788e10f0221cc5648aed02a22152470c8dd0eee213a46ece95036d236e46b8d5691b31b745d948d78af6233246ac0f12015233621e848c8ea7166c0c480f31dde1d4c2b148bd88e2123200cc13d003122e62cc9118847308e426148638cce19dc27a453f8cee14fa3b1c81d074209943b14375876a0ada141c19710c60a0a18ac37506291d8e1f08762838f12b429381c0838b07140e387168ab70fe42ad48b18d960f3c1bd48ad946e057c52048ab87aa0f4c51d488f8d02) (q (ReplayFast.packedGroup 6 0x1b5403d870f0422358487391b480f70bd41eb807a83df439c0f7412f89b20be42e4812f0665153e2828303045a008a29fc5cd0b9e14fa2a5c593101114162cf80690369111e64484e10669108e868887a87df154c248416b82d6310217ec2fd20dd0d1e069864285db1c7c139c4e30d5d091e1e88569032506f60c881bc83c307848d591c883f71cfc39e879082630ed4098412996de183a034c3031c92008a026c3d70d65008e223804d0afe054c01a806907f60bd41c481290046214c3c581fb02b60fd412384bf164a21e443d8fbf1c9e1f9c0cf8d11127e2944583815d02b204aa123c24710f221ec727868283f729a40fd8a6a8047167c011879110a5069e29584f4804713e42cf827300460e2417a83fb034d09ce27c850507ea15fc190827310f20a8e11b8c2d148d09ce1c482f507f63efc4328e4f033e2bcc0aa84ad0d264022094c04d088e01a43bb815b02521fbc592415b8ace056a094c153009a111c03480350eee09cc1fa854f1a2102b65348c6d146d01a6223804d02a600d41768069015a0fd437c8567025102b652d8a6914d60fbc2114069815a13e4389817b0b3e39743c58541064201a47d2823710f2232c28b8f3b068e0a8c3b38ace80d301a453040ad8a0a02b42b4852b07ea15fc2d1917310f2057c4658acb1fde2b3a282ca6714d628dc29586e685db111c02c8504825304a425f85bf02be0bb2282c04d02a600d413983f5025212fc2df8cfd02be3efc43c8fb3164a152c2d085048b7f244c5668a410a56159c32e412989f20c841238b3d22e621ec456815f1f8604a456642738afe16fc5348a37164a0f5443d84c90fce3f0c3038a60848f08dc2bf84f90642168c2b38af0841b15dc07780eb0aae2334017420b8e7e16642b1402387120bd42bb83d70e7a31a436e829f237a194c3338d870662082c6b090c1004609cc018839a84170fec1eb820b048e0834261918717a206d444e8d29024514462b482158aca291a0adc569149d02b65288a4d0ede2902034cac5206a2bca026c035088e02b40268a6316de469c0ad85830a221d4c2d1887910f61f9c7e18af900d222bc632879d0176194c3708ddb0fd5056e0568a4880d31d4c306908e809b054c01a8447015a056c57b866514c6013452485110ea6096457d404d8a220fd42008a490ea646e406d804d07120e3c20f821500d101362c185110b4621ec1eb804d15f11996128837082b7054c0568a9105862bda0a8cfc306a902b60568151088e056c33283bf0dbe2dbc59e85930b06168c43c887b0fd61a0e7e18b0715e63c8452846658b2a30d20adc15302b60efc36f8dd10b970fd42c181a123721fd42b4856511a62cfc89b8b3a82b705bc36f85930fa605bc59e83f502b507a634a819282a300d427440ad888e054c01a8151015a19920c7cf4503e607a2056c151234e1bf41df8a6b1e8a0fdc2c08b6f0b7e1a4458a8d092302168c37886ef0d0621ec22087e71f86172c0c780ad1611063e1e9875709921b14585818f16ad1bf65b78a688ccb00d45b791a70b3e0074501803f09e729545348a6109e629aa0a8c4e914ce19940a885bf146e295453480d511221bf401f8a531e8a298412c86c91e4229ac4628f0f0f5e330c52d46fd871e1eea0b7c73f001505462bd866502a205bc5a841518cca15ec0a8873d0b263b7c3ef80ef01d6155c017849111ae19f47a28b0916a61b9e2b482588ccb0b0c533465d87aa160c8dc91730b46405c05e463387aa1d822fbc0bb20e117a652f852f14c1172e01383708b7f159c2b48b0e8a23159c2df433d8cb60f4c19e41f9893e07e227ac56907ea160c8b991b90b46019c06f887b1f8613d21dfc03f077e002a27ac85b0689124e2b4856516750a5634e86a317cd02f603387f30325021604284f480330f4494580bd032600ec00c4153953600d452b8153155a156c51e856902e62a9414a815b9ba246e20a9ca3d02a617dc28888e10b7623645554153947a15a401a8a570b06111c1eb85a310f6056c54e82f5071231b4555878121722c9c43981530eda124a0adc569006a295c2c185a310f63f0c3f388791f7e241c1f88cfd22e646e4552815702b616543e988611555129e24c862d1ef5124e4319008888f00d4741439985b22a121b7c3df1ced07ce2bb84351766111c36b84e3091500d646e803503e606ac54f4361916e1cd20f9c035153607cc1b0803506de0f5c4eb8aad1552160424f8a3d0ad245dc2d28a8510f221ec1b888cb0fce05cc7668399153a065417a8389017631b460e8aaa86df2aa44eb849f0b3a1f4c5558a3d0ff633845518a8506e215fc7d985e510f6194c3f3849310d90d862538361035607ca1b0c03503e62a6c5b78aab0b3e2dbc2e5836f0afe159c55688e1147a0d8433a8c2d230221ec54e83891f75172e5b781891556007455688ab0b0200fc2648aa289e70f4c279436193ae28f48bc8a8483e700d446e8a9e806b07cc0d5803511ba2ac20f9c03513b200d446e83611562469c0f94361806a23742e5837106c2287c5a688e286c30dc41b08abf07ee17a48958569147d17a630c8b2e86c30dc42f483608c3315a40b945cb806a172c55f89d90b022aec5438571147d172e01a88dd0b9617a65b78ab08b9727640c4859f157e2a1c51f83610b020dbc8bc803f0dbd108e2b3817286c32afc55e81fb8a56) (ReplayFast.packedGroup 6 0x10ee0cd89e88847066c52743e58a0a27621f1c57f0d7508be78884fd1c0a3af41178eb48727470c24b437ba2e2481c5e343758fce1d1a1b0cd410d5e17e43584097823e025a118c57b0e7a489422682308547071c577420998f243e20b4c19b041207cc0b48b03117206ac55582cd15b505a627c82a302d20c82151c57b081a06242bf80f3041605a477784ab02aa140c809887d05450cb606a867d07c23fca104c1ab04120cb456d420983e6167c3cb84f911360dec10488d506c1082615f83e283e707cc5b7815b0412006451f8abd115200642bf8392841307cc8d3819b03e62dbc58381f316de056c0b983f90c4507ce104801906ea2afc558857f147e15a41e381f3157a0e4e2648b250b8a2ad21bac01904122ac41f68619147d08262cf81b71c920822196cde107bd08261969223072613e41b683752446056c104432d89f20d8419683e39486135c56e432d87d237841968a5086f70dec54543df83362c1a1dac2d9150d0e7e0fd8aee84cf2a2c1338a9e86f72a446f08a9886eb066c56d436d954a066c5554361954a0d7e54f8de115590ce61e6887b1a2a220a104c3e904110cb61e68569041104be097882e804f19d41a4802684030f242b38583040211a4254432b8ad6133218ac691103503162cd80c485f30f0c18a42d18a460b42176c30d03d50b9e290916c82af15dc0ab42b983120db2011c30300450676205819c81c306243cd40c98ad211aa062c18901c1000e064800301890ade45880899f220222137c68d04de049a0f4c7e703d1050614f843508861904240413d8b06204c31983d50aca01ec2fa86950e2a465c09e8141000e22ba149c3cd05250a565fe839f17f50a4e2b28143048d09be0f188be848f160c21185a284730fe48dc84fd060900ae2c0802a841315fc29582e682a3054432542018ace0a520fdccdf046d00ae1f6802a83e719c43be86ae83c3233c3f8887b03c2168a093c5830ad2168c12c80c190f23efc8cb887b0fce15a41e882472516030409381c59f7e061c074c73b07f2071407441e98bee4a2a0f1cfbf119607863619196838302ec3a341a1a40e1f9c43d853109b607020c7c52915a90586364837a82af062c25a820a8293127c5a24147917e231c7df87b1028d04be3f3812e828f067c097cfbf0e72061c0d081c5017904ae32980310f7d03b626a82b681d3465c003871481cf169c2d1849f0925033626787be810b0634355406989be111a033c32b0525013644c8afa8033013400c8303004601a42cf83dd04d20ff402881b501aa22443d6402d94c614a452f4019803200b42cf80cd010a019c40088bc80cf033400c8523005a0c0c01184b103e610ec0338f370b2a418c380870704020a747804067805a006406681f30b3e0214033815b0a6a2b441f28ae680cf033400c802d0606008c0338679186a1e14654855905da1b5c30840678b3e00b40668085003214ac03387531491019e034802d003214ac07385350606008c1fe83d70b3e033404285770a4612c40f98f3715ce019c56182f5054a004c196875d1489019e2b3891d097e0c0c01180671489039e0c78a62819b0064056c6df0641019e1ea86f5138e435418287e5017900662cf8069036e00b4181802300ce02b42c1859f003202141eb91af0f0a0dcc3f186ed019a18ac0ad83610b4503363c286b080cf167c03481b7015a167c0168019010a019c0ad838905ea0c0c01183d70b06168c43c887b179a2c1c6368a5080cf167c042815b0b3e021425f83030b06168c43d87e7238e45cc8dc8067019a46040ab8b07127e04ac52840cd92262b3432e8a40815b167c0168019010a01a41818023015a1c9c53540ad80d229a42b38581230201342d18a5b07ae21ec17a8389015902161ef8b6f01090066016869100d20c0c011829b019a00643938b3d09e62d7c0c385a301d221ec39d83f91f8615f45c5861710d6224c1e980c70e96223432b85ed0d110066016830300461c9c27c80cd167a01a4181802309e6160c2d1887b1f8603a407384eb167a160c2d188791f7e465c38a806707f221ec3f38b2300560d0c1b98bcd0031039e066806909e6160c0748b3d01cd03a65838a990d0e2bca073c3030046160c2d188791f7e0ff47de83e3055a3b7a00cca41158a244c00c8a88819b00b45b7804c80f7159c1ea81e8809b01a4741402d805a0c0c01180690b3e01340db840307ae0e24210404d8b3e01a40db802d0a0a0c0c011804d108100b6282802d0b3e07ec0348303004606dc09780cd01ce0bd420f83fd07ae01ec10281e50f6e0ae40f1835f017303b483f407b85ea0ff41eb80b902c201ec38187091b8a155c045802f02923502073c59f0606008c282802d00d206dc09780cd05ea107c1fe83d70f221b7437b90eb067208143db80e70569033620f83fd07ae3c3c0a340b984de03a406680b8825f141401680690606008c2cf81b707ae0ff420f854f117207ec3c88713053e04bc44282090ded051e0fd879118d21b743298031025e1bdc59083330782051c13786a1005d04be634865300620ed41ba80e901da047446d402d8a0a0c0c01188b90a9e141403483030046167c3cb879107ae0ff420f857b01ea04bc17c8769005a08140f287b722be078483a90ea825f03d429f8713183608242eb85db025d082687c820904710be617a83d7237a))))) (q (q (q (ReplayFast.packedGroup 6 0x7a60318003006a28f40118aa28253000c0d5812882e7018c0a88aa905c62a7a0aeca8505ae2a7a0a8c063000606444eb412980c6275a062c48b1a0210f406240f3952e126c573406382a2041c079805d07ee000c01a818900c6057401f81730c3204a20b9ca4916de108a0aec10702ba18641b88b6f088e1b2c91d8da1151d0576523856524d605cc0fa837114920574223406382a201741fb8003006a06240f480630ad244ac01f817315ed018e001803500ba05440f48189149a44e424f803f11a6018c52441e9852e144489541e1949e481c578415181e601741fb8003006a06240d58b4d02a200fc0b989e282a3273c1e68b4d06061f644f0819324761f944f488cb22722dbc4f340f38b3e3d6c0018191000600d402e80f307ee06244e789dd24760ce40fe89e1007e109a079c00301e6064400182cd13d2279c251834081e700d44ee816901e63b7c56a40c58012031206fc19b0ef6169c24f8c1503422d1202ec19b00ba29440cd8003006a48ec579874503120f7c01f8afa80bb000c01a818903362c1c39e815101be2b7402e8a9905ae27ac0b4841315f5037e0a8819b160e1cf4528800303122dbc58281e11532037c0cd857108260f8a0f0c0030356066c5838a510ad2000c01a8371164a0c8443d415183362944001803503422bca06fc1ab13d50176001819b0b3e226c25187968047017490340038006295c06f800309d2008c0a88a370ad2238c0a9c3bf14c5054652c8a6102a229a40fd81f514c611042f4415194c2296451b92070fca1f9c465887b227208dc533823114c5037e06f800389d2000c0a88259147a07a42b38107077e054c5528aa904de07845428fc305d5054e0f98aa502a60efc1aa8ccb154509660a8800309d22aac51e81e90ad2054c0838251077e2a1455281f303c22aa43f381270e8e14a405d9071154107a60a98aa308760a4c55284411069054622a800389d207a412c8003004605441df82a703e624a40448ab6854f159c1fa81730ace2bdc6668499080105462c18023054e07cc0a88ab5156e18cc1a8415183e648ec0a842a78046041c1538abb156a243409e42a7a4760a9c0a8c9230111000e12c81e909d2008c00181f306120544185c3bf14910c260118a3e8007159c51f8003149a2924666844109322912001c107000629320a8ca4702a22922153c10700060e7a12cc1e909d2008c12c81f3008e066c55f8afb24762bcc2dd86d884b307a42748023008e041c0cd8abf160a24fc91d84f515e612bc2dd86d915f507a62748259054e07a418481f306160d161df8af8861707cc5b7825104622a4415f8ad4861313a412c82a703d2008c0f9834504622bac0d08ab683d30c2c184856903d22be458184410c6233320f4c569077e094457b8a912272333424c88cf03d22b82185c02306120c2c1a2caf915e22af491e8354861715ec39e80230336167c185844d0b263b7c3ef80db01d6155c01785cb0e2a12343fa843911a644dc740430b95ee2bac55b91392366481a184c56907ea05ca153c4e903360a9c58384e903e608c40cd8afa854f066c5828b0704a2211a12cc4e904b207cc5278231149109662748a4d149e09441618a3a84730ecc52c41fb94c207ec52c41e18b0607820fbc19b07bd05768e18ede82b3066c2b48565167d037e0cd8a6a808f066c52840038ace07ec1e7873b07ea160c0c385f50d020cf46668259119e234446988cb1ca62f9c24c84fd09f63f0c446815d02b208e432c86550d3e209c3a580df0906205c36383450f821f2c37f883f0dd2000c215861d054e07dc1d0915706160c24023445583362ab221dc52505250ece91d8a6080bb1f9c02e43218fce1d1c05d8c1c852f29340d08aee83f31f3c4f382d71529055e0ab820d1cfd066e0fc8191033648b20fcce830337066c45c84e91c1a066a0d3c26907b240344488830833701640d381ab052e00740d3819b03f200d4167836c83f3069c01a8297003a10ec307419b852e007430781a7006a469c0cd8b02834f167c0fc81a702a628f491d8aa3036a0a5c39f80d51122054c209836c834f167c4f783b303f2008c14b815b034e0dc406a8891064228fc52c890d156e13d4298803f15690c8639f9145118e20ac190846b0826298a190c5830b4a168c24c845508d20c8222ac73f0826100652485bb15c1069e0cd8a3f14b224340d343b383f2008c14b91a70e7e2aec52689e72476035457788910336104c57b41f982b6008c14b91a708022c0c5558a69157a07e44f480d5112203542cc859f088e00fc838845519522b9c2a29085094d0a5e1d991a709260a5c5548a3d150a33840d589d6852f0ecc0d583b3006a124c254859d03121cfc2648a3b13aa48ec5478471007e4124307857f052d13261d9803509260b0c254d1a7152a293490081ab13cd124e1d991a716062a5c16d81ab13d10ece8d384a90926054c5548a3d15562a141b683b32476275c0b78aa28953006452c8a6914aa299c51b846b03363384531816f13a1124e0ad80190b060fd424988a9095228fc5438abb10b613240a344a98032124c45484a9152a28ec443923b03362754547816f152112a62c182c3149a13240cd86cb15de2bdc6d0816f13cd124e0ad859900322c0c55e844703f227a40ab820d092d11ae51b81a114c111a62c186df0b45111e52781a115e1) (ReplayFast.packedGroup 6 0x2bec0738ac70356495c53140e7808e001c654800300562dbc056852b03362bec19690b70af60f6c29181ab14c604940a0911d14f603d47f140c7808e001c030d26b0a560c2a023c02b000e031c5b7804700c21604295837102761b7c2c08371027613a40c4803e80c3000c0cd8f370a560dc403040478a560dc451d83cb117a011c9358a4105e23b341bc8535119e07a452240c780562dbc39e8007018e1604073837101ee15ec09d80e90dbd04fe22082e68277278c76a8571216d03de39e800724d615e445e80e9896213a40c485970ac5039e2958006818f00ac00380030336011c79b80e70a56018603085831c9229aa030c4410336278c5e585711da900ae12f922c80471f940e04007818e15a403085810b4621ec3f392070e8e21e41e681850e76001c0158023000603a409d83f305e21c5c1328e9701ed04ee0d58a5a81d3031c2b480610056460456085df20d9031e01180070006235451b40618046001c001819b11aa29aa003c02b0046041c00380c700c2041c06383f90b06000c520815b149e168c8dc83cf10f20d0c06d831f1486099478440c78b06061c001829b0ad20f3412385a3027e04ec43c887b018e0dd2030c023000e00ac001832d148228ec1e5806114860ff48694061a06a2924001832d14760f2c2c18343077e059452340078056008c2c1810700060a6c0cd80470ad20f3412385a3027e04ec43d893f238e1f9c8dc9173000e1d1a015c02300060a6c08380610b0200ac0c28569079a168c43c887b0fce1d1c9038b1f027e04ec06380e9035603de05d8a6102a613e407a90710dc503a6001829b0046041c0308581005606142b483cd0b4621e443d87e70e8e2c7c09f813b018e220c3d980e902d2422c56a875920d903a691f8a5c818f3efc074406d81aa4032015c06100da008c030802b148e0c2c001832d147607cc0c88a4d146e031c521812505aa28e2063c1f3149a000c1968722805701842c08023000615940b2802b10fa290c3d78b6f149a1b3435a8a39024a06ac51b40618046011c063806103362c1c07b85690006066c0f98c2d03222c1443d8a6b0fce3f0c3a7874718ca216c56e80bb0ca6403454c4061808e018401140c7818e008c0238061033603de1df8afa818f008c023857b00060cb42b48c2d10f61f9c3a380bb03362a6427c800301ea1234091827b112a025a030c0030292066c5798afb0526422c53540238046031c07b858100c215a42d1887b1f8620e42c085690b4621e446589e9159a45e462c8371152d01b62c08a4f0ace01b207bc023008e054407b40c7804648b40638060826f000c1b883d90a9230b2063c569026e031c0a8c1f706e2066c4f59201153104de2b48003080603dc2c085a310f61f9c3a389e9017602fc54b81a70422443a07bc19b160d01860308567008e031e2c0806d8b463de443d40618046293a01dc03b020631aa01dc26907b2154410887b91fd6031a011c0f70b02008c916803b0ad2168c43c887b11961f9c3a380bb00da45e411280030cfa403201dc03b00c216045208ecd16de234c0b385e680c3000c1fe859f003a09a45018061036900ee5a689ec804703dc2c08023245a04dc2b483cd0b4621ec3f38747163e00ec09d81c516de16048bc859f01ce179c24f815103be2a420a8c15902a107162c085a310f2000c14d81c502b2274209bd22d07b6000c4e7813704a61e2c51d92290e0905667248002826f273c07b8003149a04dc524925509d104de24f8003026e0b8451b8a39040a437207bc04702b248b407b819b06e230b48598acf10fa13941bc85c682b3011c91680e701ef15a40cd89eb15322dbc390849f1609039e001859f01bf1cf433e80c781ee06d2011c023167a000c06f85810b4621ec44187e70f66039c1e68747163e481c05d81e10fb2031c7eb8ce50ca62204547900d1041039e01180df01ce291a07bc189080609a41ec900d0782035c06782fb01ee0cfc01740e7967a16042d1887b0fce07d40f040df8046011c0a481590fda23240cd87a9160d008e06f858103fa008c118821501be07f401185810462460452040239bc2039c0118c2d10f2232c62c8ac481cf160407388791196316452040e7846e2ccc4f88b6f01cd07f606f858103fa07fc118c3710ad2168c43d87e7163e481c3ec9179151d07fe0fe80df139e48b45b7837103fd07f61d781fc80570f0c0018cf100561bb41b985eb070107f627c80df0b0208c401189e115a645e40fe8a8e846348b427c81fd16de037c4e781ff8b02179c16d8a3a83fb000c0cd859f04d213948be924d1416457c1c6884b22c505260cd81fc81bf48b45b781ff0fce21ec2d3814901be066c0d08a308293066c0a489f283ff07fc023815986e205640cd837b13d507fe0cd8a5103fb008c57941fb89660ae20f4c81d0a720c5c5d9417380320b8c55d415d85ae0b745364151826e2952094c38d2439018e573820115c9017616c8a8c806b0b544e9400380c6000c0c48151006a00fc55240358006018c01a84f902520db45b7805c818b15dc062849682a301740318003006a07a40a88a3d154648ec5b78aaa82a3018c0a8810706e20572094c003006a018c0cd835e80bb01742c0800300c600d40b981ab025207ec1b8801d03d22aa451e849f0ad2169443c88cb18b22a740ff836c83f72a1455485711479)) (q (ReplayFast.packedGroup 6 0x19a0a4c14901fa04f2111c1b100060bd41c48dc507ae358480482110406088c184816902721f2407e86530d8a0cc4590872886130bd4201825301ca0ccc8ec8d9b230e1b5c6a0422387120bd462f81b102e60b540a8420383620bea0f4d20703d104fe8ee8eb28223044409f8189040600fc0f94203a47605a20dec44b09c504fe18481c0822305a409f81bd02ce0ffc18481890e7a15ec272867d0222182410180d7019e0384276413f83f6059c0c4873d0af644f42558309063e00fc0e081f30ada31340a187e910be04fc111431f832204ba18bc003025d0c2e001829286130a4c14d830902e61104013430985260c24116c22d03ed0c2614981ab03be0afc0fd43018cee178214dc30103560a6a180d02f03f60b640d581de85f7000c0b342eb8d0244dc7298d35084a233a110c0050442484c70c42d188da150a15cc44d088a150a154c7bd24c506768708fcb06c5064e57782a902e6064c2c383eb05722c120c9c2a9149a064c09c83c705a2114c27c85430b0e0fac2088aef0546092c55d8caf15962c0c79f8e63117e0dcc1c38fbf14fe06745ea82e784da2aa2168ca4d05522b9457783c70b0e0fac125856d1596101c1918b031e7e398c45f88c7070e3efc3d88a7f1a1a465404e905e83270f1c577824b0a4e15b45658193080e1fa4191885f06562c0a15cc52723cd0aae1f690b111a2404c29385850a010aa637d8172854f1e1c2d7429b83be0b340fb429783ee0b0c0fd4295835a0592149c019025d09ee02087e484ef1ef425e426f8ae6470464d42658b9a2d0a12fc18b0172135400d82598116461c1dd83a90062194c5be42538772000419742498d92056a102c52703e50806100823903be0dcc1c181c102d208140db800302ce091c0fd823b1196092415f81f6849309242d4908b030242c40cd424987d20fb40fb85a90301091e06a87ba8473077c0978383046f00640e042358c7a0982119c0030f3108c62b788b0844b131c424869d0d4a3e9a078cedb044e3842001c00301e108560018bf88413000c5ce41ed800607b2102c0031b2d08060018be483ff000c5b141fd800629920fdc003152507de0018aa683eb000c5ad41f380062bb20f4c0031825078e0018b5c83c3000c58641df80062b5a0e2c003175907060018ab8834f000c60141a1800624ba0cdc00315e9063e0018ac88303000c580417380062bf20b4c0031495059e0018afe82cb000c571415b80062f3a0acc003169d054e0018bc482a3000c53e414980062e7a0a3c003166d05060018b38827b000c58c413b8006129209bc003094104be00189e4824f000c5b0410d8006302207bc3d10779030e1fc8589001a233c3f88c71033e1bb406140f3846a08cc62140e981ea06ca073c3ed030103263839062818f1d043a184c281830b241628a22815b0d4c2de40a381aa326a03dc3eb0ade0f1c4598249025e20b2031c06306b232447af87251f59018e362887f19223e743958f6080c30aac1688061107a11647ba406188ca342a023c301022604646fc402d80060aa2015c58d0ac5008e1f690b0803b149c84b832a8033000c27b40078d7212f2001c019003a008c0f98007000608b455b40238046007446a80028047008c2c0802b005a15a400e8107000e000c55d890d14b20fe40238abd07aa04f490881470d1a2a1a023c01d000e00b42b48581020e000c14d832d150e030409385a509322acc220852b156d00ae023800700562ac455d820114b1011e003801d00062af45588abb065a0ed200ec023005a00740308581008e001c2cf8a8722f6126c44f87e71566194c43d8d010882300455a401da45a00740038b6f1579011e916800706e200b402381370a4a14a455a85bb1565011e003922d003a000c1298abc803b001c55d8047005a0074030800719c22a1a023c023005a0074030922d008e12fc1b880c7026d018600383e4808f001c00180230b0200743a28567005a018c0308a1b17f6011c14a849f015a2eaa031c02d003a159c0118581000e168c43d87e72052018c09b87d922f22a1a031c00707ca05cc5584061800e14941b88abb07ca15c4543404794362fbc1718bfa803b00b42b480230b02001c0018abb157a0f9424f857105c62a1c558801d021a07ec52c402d800e28fa015c19b157d008e0cd8abf000f011c0308023000e000c11685bb0412000a003c0470006001c0308023247608b40f98aea800f018401180470056001c03d85bb077e000c0cd83e301ce00b42948af70932028c2f280c91522194c036818e805b039c083800315ca2b840c8802d00c609bc56892111519039e0cd842c80f70184011923b008e000c577807b045a2baa03dc04703360184011923b15e6041c0018191047201ec137820110424844547402380c2011c015800701ce008c57385290689008e07383450ad2039c0cd8b070322008c53440e79c1e2bc4297866080c3001c0308046818f14a42b485810006031c2dd8ae505c6127c0568ad0818f13e42b485810006167c57782e3093e3014056c2770b49008e0f1802320e1011e0158007008e02b42c081a10a5614d41b8860f018e039c2dd86cb1fba368454640e793d2110407940c7888e27849008a8e815b011c0cd877b1e6e16ec58340478a56183c29a86488057001c02380ad077e001c02380030056031c29583fd0336) (q (ReplayFast.packedGroup 6 0xa6456f405d82ca06bc52f816506060324153805d0fca2ba4572814f02ca069407186e5027d038e465913518fa0c9c8be86010c7e1a6c75640c985320592055c1b102c902160b280838362183a02eca4524122dbc573400d82ca075c00683b10aea02ac65781570416141c2a1400d810a0b34522808501560a54006816516aa2f7c1f5805d00d6020c41783730faa0b7c5e9824716f502ae4148085801a03240428bdd18160fa415f82c507922efc5ca80ab148902160068aa1010a0fa4573816501c6185456140e382ca29143c1837d10ce038a042c00d033a2f8460783e9057e0b141e48bc3173229140bb808517ed0326064800d038a0afc55041c582ca034454640c9801a06740b28bdd181a0afc3bf889b177d02ae064808582fa076c18d8ac2801b05940eb840f001a09d47ea816503ae163c88c400d951a29140ea8a5f02ca075c2058323081e02ac083841107d600340b18085038a20b47df803d1a210326605817717e502161ee80850fe20b8c7ff8c0a810b0fac6888cfd01b62b0c042836914ed00360b2840b06460034004858f019209a42b9865f194a1c04428854a801b059420781c5105e1f9c7e1800d23ba1e7433541c585c61f5455d400d82ca09c4561917f105e003457340ab83ae05940558a4502ca103c0ea81ef105e07d41048a0913ce09a416f89fd038a28647f381db017611f47dc41c58f2a0712104c165081e43c402e8bbe83df29140f781f5945243c45e041ef80d605920eac1d51ab6075e0ce8ae883ab06745e18c490c9a197a0cec19d151a0b5c0eb419d83aa067457341d5948a0754561816522fe01ac41741d583aa075c16e8a7683ab05f40ea8fd1110107560ea83ed02ca1044416882f11963f0c858879d02c60034820417d871605f20ebc1d513bd06760ce816503aa29140eb80d10b1a0e4a0ebc1d703aa05945138b590ea20b2c5618bdd008220b416e923f172a0a9455d419d82ca15d40c48591033a1afc0eb81d503c219c45ee82bf177d07861378ca4833b1cf40ce41d785be075a0cec4e50cfa0f8460e848b01ae416c0ce41d783aa075c17189fc83af29140eb81d502ca0b8c50786bf13e9075e0ea81d703c21f9441688bf05c60b644598a2914120dcc45790290f3a02ec18887bb14310786020816483af059413e81d703aa0b8c16c88b314120f8433e924b04d20a440ed915883af283c0eac1d5052a05942c681d7059a44645aa41d782ca075c52281d5002e0b340f081eb81ea32920f0cbdf04a22e920ebc2d903ab2b940ea81d702ca1e24570836f1bc22aca0ebcae503aa05943c48299148a2b7c0b2878903ae0dbc55941d583aa2b9c522801702c907560b281ad14bd043645f8f20810b2b0c004808506e60d9a042c1d515862914459882d010a0a4c1a690f10219021656180091fb629140ea88b3105a112432983dd010a100c6d88269102200bc10782bb15d2103c8788ff083ab2b0c00482690c6e297a0e9cced243e34420e8c1690382050c0f941c59586297c522882905b215bc0048a8d01aa22441668aa11fb60e4455941b98d4a3eaa01dc08d03f607f40838189007607da046c10703a9014e1ec80530bf202320d3c4d50f49065e0f0819703e906160c7812f046e06041f9812f036a05a417882ef06f204441e6873b030a07cc0cd8577241a42c409e8167119e0b6c0fd867d0ec502261188088828f15bc19e82ea82831e24629413d82e602e40b3801916de077c0c781c105ae0b2c0fd81f709ca06e436281d105f23f943ca40b9862e059a04bc37d09e22932046c093221d012e0d8804a80cf174490d404b834e06ac0fe80670302012c04b875f061a0bb417d83cf03de02343768c71119e23447e187af0c9602e451d813d0282074c36580050e921ccc39884610ca634040a340b9811a1bb463888cf1f863fb417d409780ce084417d40678ebe025c05c82bd00ce025c04687090e0609ca05cc3fd012e023438487030e7e0d3c05c841b085e0d8205cc08d06ae443c3af8066812f02343b887850e161cfc3af81ef00960ff420e81c5012e09a480290fb01720d7204bc1eb02a2107c10b8097060e0824317821f8d3a3d720e2d09f0bf2014c03340e581ca07120f7c04b0ebe07041c2815082930a1c1138280811b06c40018167029207bc02581ab0ade06840e081fd056e0602010c08d043e0082108c04b0e8a1e440f641498292107c3ba4149829206c42ec8fc700cd07be0d88168829306c40b481490f0a06c40c081ab0362000c0f781fd179a22fc7f6816683df06c40d3c04b0381052620183a7084103960d3865b157500ae2b9802a80cf05440b9805785aa07ea025c05700ce04e40d8800307120bd41eb866f0806012c1078365049e088c0ad8a3b01fa1b14590802f0492377c0a9404b8712100c7e082f5071206ac03380e50096214a072c70d1b8a4302033c1ab07120f5c337840300ae039431382b5023e187c03340e587ae0bd402b838906661adc8ec82530362000c2018d41053a0c2405c921480cf0bd438686271f8209840f7405790a60a848048211009706c400182f5071237141eb866f0096094c07283330612461c15085d907360d6c46182ad0245012e0d8800305ea0e246e281ab07ae100c127813921821f5c8f98b2100ae012c04586c50a3e0a842ec8149042e408c09180c7055a) (ReplayFast.packedGroup 6 0x1b664f858d0e7a15cc64d848b203a1d6c06983a91e0a070a028c18114a209c41fe81f907b205140d88269160e038c0368653114600c43e480bb007e050c1478abf039201420fcc18104e206fc58281f9153106fe2c6857303d611fc24b878f22c21b6c080825f04de1ac43368555037d09c60c08aad04e227ac1398b050aba09f63c7911e84e72ab44028271836206020fcc18103f206042c68a510ae633845838c7d064e1e34333827106021364269907d157e053c0a18cd284e3110c3108209020a3e2a071cafb01c629ac2c3818114a2051413983fd04d244941384273960e27ac5358181155a0e8c66e427181c629ac57d83fd04d240e413483fd0302051458383d914a201b403586530f721fc40188711238e34420fcc1b113d5038e0d7818080db06040a28b0714a20f648068fff01761fc445787ed11921e7436281f9101e2b3c80680d700da0f6413482911fd606042b98cfd015a163424584410fbe038c17485bc83f306040a28b070cde1b2c55f40f5994a03d44f5414395e6050c52841db83b607e43e389dc84cf099c16e82e115b1099e4198a7e84a7378c8038a74849f1ed42ee415d82ba29d41698a8a846f122411b42459cd237d40ea8e6a846f1a9c0304235820e1534052422380e6453a09bd08120a604da10fcfaf1f2e1a647da404da16601320b0c56b02c1086e87391c50da1084e644907b1182407a108d0bf0c35050614981c0818314ec0a040a38cea028a00ec01d1e7d029610880a513f6030450640a5814a1e7a108cb93014a279a09bc453026d003622e800c841f117c0064087810e0032105c5330019082624e800c83eb116400641f188ae00320f7c4630019075e296800c83ab119c006413188ca003208dc46100190416316800c81630eb4058405da0d6017207cc09d0469030616380c081db046c22d40bd8756094a05bc1ad053502ce1ea80bc816307c409840ad8b82058c89f860e80c700b4097404784d20f641fe83c08067062c015401984da0e62007c00f0032000402d860b008e323431480330912048c652812e808f003c02d80b1044a0752007c00f0c16016c0008c8d0032011c15686510c52130c26a80f5097600ac0974047801e0abc000805b191a182c31480330912121408187d10436135425d813503ba350444a83d70365003e000805b191a02b422080b30002182c02d80b1191a011c28b862900fe1f4400780eb005e12ec0ee84c3089e2254327839b04ce09b417f400f8002016c646860b0162003c05682450032075c02386290fa211b403f80b7005244bc25e86b900c502de097802f020a07740d78efa81670004305805b01623234023862900fe1f4424880b3023a00bc0ee90ce808f15cc24286ad03dd0066000805b191a07d444a80190056000402d8c8d015a182c3148033008e07d444a80190ae6163423685b7022a041c1f780b705ee12ec22784c30c9e02140d98103042502de000860b00b632343148033008e045403f802f01f20004305805b191a18a40198047022a01fc01780b703ea225408381b316e60e6c076851683eb000402d8c8d0c1618a40198047022a041c03f80b1041202dc0fa83ef0f720a2c36083c116e622940d94209991a18a4019807f005e07740fac1151426125401587bf03df08940b94047820e016c646862900fe182c0008047016600bc2438d3d0fa2077625d85f083b707e456c41d78002016c646843501590756356810f994a05ca023c00f048a016c64680010c1618a401980ad008e11b45b480b103aa043c08c872d1d210756007824500b63234000860b0c5200cc056804708da2da405881d50e5a07720eac00f048a016c64680010c1618a401980ad008e11b45b480b102261cb46ff41c58b621ed20dfc621034b1ed422840a585ba0b841638bd8804b007c01280a480c30184240800c800f1f443da84d1000d06760ce821f1e990676352869b1ea1059620b800c82af180c84a413b82760bcc65f413f8222166c30240c98cda138c06392188133026427140aba4d20e1c1bf8ac0810b106420e83c0810715bc1ea86c91e7e12b446288c710be1ec426581950852095202ec77f02ae146c0d9400d801a2b440b281af02ca297c0418ab3010a02ac4ef8a4500ba481c56f816501922b943c78b6f15ce0a64118860e8193059452280c9002e2b9a064c1650e7a1e3419390311542163464f8f0504be3292041c0ab010601740b280c90f1a291456f89df1136313454640c98106297c522805d15ce40a409c83d702ca032456182f507120c4c6cd81d915d103265228ae707aa032486b912115bd03260b28085a0d62ba2041ca5f010602144398ae70106297c0428a45062606fc574408582ca29143c3808506262ba2042c0c902c9020e02e8165148a020c09c9029010a03263c68ae6810b291402e8083027240a44398ae68107297c56183f1019204fc574808310e6021467e87f511a642c45744083958605943c69035010504fe0648a5f02ca291467486dd15ce030c574407d805601f412c40c9a0d6059202ec16501920174559816520d61f9446587e715d231c400986f51585038e1eb83fd04d236c402884d505220e3c00782b0819306bc52f405d82ca01748358ae90fca232c0d78a5f16622b8202ec7ed11920594522805d0f1a3fb4573405d82ca291402e8ac305de)))) (q (q (ReplayFast.packedGroup 6 0xcc0f9812f033605a405f8283028100ce02981b1006a00cc0d78c9f009a01f419384df0082329203ec053036200d42b9803300be078464f800900fa099465286b100ba093a03ec58d00a606c401a803303c201f4271805d065101f602981b10c1e00d4019805f03c241ac39b800b0012327c2b980a3194a1c3c379821f1bde093a026c053036200d4019805f03c2327c1ce81bf0146002c0828009009a183c379873704ca1c3c7738fae809b194c2c6832700623c12020d0bf203d00ce0298035035e06c4019804113aa2a4452a8a8501ba44c483580a2808306bc0d8804d008227441608a56809b13fc4f14041836201044e789e1038e092c4ec885313b501061608a3d154631343f2906b0082028a01ac1af036209f40414033837e014c0d7839d014606c401e807d0066002c01a80db010a1aa4841804d060a431a042c085011e010418291310fca21d444989e3189a2baa047c00b05aa2952042ca53226229ea01ac053193e150c0d881af037e0e7401e80a300fa002c23a851513a2275484181250069014e3c380a3036217042c2878f006606bc005878d0de6014c1fc830518e2036c46788d30fea067c042806b139e22b48188a3d02520b8451c408581b640d44f48acd20622aac094880280a716140d7878f00161e3451b89d114d2032c67088cb14aa42c476b83d90ab6296c2e9866f194a443c0298a5314b2097c0a58385033901f6652807d0f1a170437987650066036c13786530e6e099438783051d8a28dc4e88a69022e228a03ec765006601f43078ca504de1cdc132870f0de63b4203ecca5064e1cf464f858d00fa00a40c5801f01b23c14168901e80fb0c9c39e8c9f0b1a15cc03e901f217e097c015907d1e0a12f203ec32700fa327a019c085035e06c401983270f1a051410d8c9f203e01f626f82d0806702140d881af0ae6023c4508cb500fa04cc137821b006646dc3a1867e811f3294042c00b011e0c2c001805903da04bc0c0808503ee2284818900b03f902160018a03061607041ed80590e7a066c0b481b5109606140e3859b01621da40f98085053e0ca414e408f8016059c0478097816e018a047c19b02aa05ec0fe8587036a012c0b481f707ea067c3f88fc30c1a3c840f9408999ba3fe43f8407d87fa09a403e903910ad01f60d881af00fa00ac099817880fb158403e407b811e052202ece250455002e02e87650112002c3c9800b15b201741f681730b1a15cc39e8a4d00f62a5433e84e50916326c05d8055012e062482d8aef0ada1a3c155837d15ee2b2c0708c26812f01ec54a8251001606ca044c08902e62c0c05a8653149a025c12a88a2816b05cc2b9848b012f002c02e8173193e070c0d681db01ea102408182691892170c158408991362a5403dc00b15b2043c422810301d101760b9800b014601ec3bf877302e6028c005807b064a1cfc1d8802b195e148c02e877f0dda142428d8142801705cc005878d016a06bc0e1400b82e6327c0b985ab01f6299c0058af702e62934044805f15de0a8c1258abb10a62b2a044c0fb02e602d40e1817301f606c4041800b0e7a0c9c2a184df1e0a407c8e28258801705cc04b8173149a1d9404481b101f6002c4f3803d14ce04e454a827b01ed02260b9881502e629343c68b0307aa24d4061808915de2aec79f8313117e445c565400b80162bbc05a8173149a15b40d889e701f6299c0418a9504f645c207dc1af02e502d60b98097814606bc0b981b113ce1e1c0418a9505820e74554400b82e614dc005809701461e1c64f400b82e614dc2c585730b6e002c03d8792801705cc67486dd0015025e0b980970f1a0a6204bc173149a2c0c0618814801705cc29b84b119d2162c05a8097014641240058c9f031206cc3c681c2812f05cc29b84b1205a33a404b807b2196076204bc77f053101ee03d8a67012e383407a4097835a05ca03dcb0315b20fac07d8a4d02ee2aec08084bf02de2bdc2c3809700f62b2c1b9838714fe05f454a826d04762aa47df81d282032b640bb8abb15de064c7318af706fa0e1c5658a7f0e1605f40f282e681f729344f38ad907d605dc16b8abb152a0f7407a8267098a05f442c40878d4606e200cc26d00322a7a041c03d20d606ca01ec083007a028c64f805f0a7606cc134889b07fa070c81c8857010e00c43518da4810f011c01581350211020e01e82690012020c07d810103660f641fe825f078200ac09a84d501ae0a3c826901e8107002401e8573193e06cc6358c7900fe09643de403d8146226c64f80830226070c043803d0391021e05389d114a608240438e3c839334d438a86810fe22aac0358a3c8107148c051853d0a76183c65280db010644c45334083839229a453088a7010621ba0e4cd35111e0c12089c0a3113606cc1ec922902260a640e181f9007a07220fcc84d13a1072669a80410d0222fc5558a3d1e422a8a0e1ca671606005c5264113814601340bd87131da23e5c841811304120c1453341439596299c57b8d7d15dd03d618a89e70f422b62071c12f05b605ca051c05115ba034c4f580a314d639243bc40d3814629ac0d681808147014456e818101a62a64071810701462c1416680f481c7014456e89eb0f4e01440c0819901a6038c54c40f581ea2ab2071c0a30365034e0288add10d2014456e80d3057e2ab2069c1eb0301) (ReplayFast.packedGroup 6 0x32060c0c10019044e108800c82230ddc006403d807a0032087c145001901b6036800c821b0714006402b80560032084c26f0019041e153800c820718540064017802e0032080c39d001903fe345800c80d701ac00640fd8676003207dc2990019017e02f800c81ef076400640ef864e0032074d07b00190396652800c81c7309400640df993e003206ecc9b00190346068800c819b21bc00640cb8b160032062c5370019030e29e800c817f14ec00640b98b1a003205bc789001902d63c1800c8163163c00640af8f1e0032052c78d0019025e3c3800c812b06bc006408f8b6e0032043c5b3001902162d6800c810715cc00640198032002a032c08702e23e2a022c5ab001900660068045194a0144021869100ca110c2b9811d187a03ac03c848d087200bc112907f0b1a031c3df81dd003101960068573194a011408e848d023e01e483f8051008608942c68691020e019400487bf00320214041869d0d4a3e640f78e42810709140418f351f0e17bc71a40858c521f6c63c40838d363dfc0ea8e3880cb00342c6857300ca1b4c21e854280cb002401f405782420182022c04500a307ac0064045801a010c2b986910082329431080ef0bba0474004907f092200ac25b87b90031010e0d8800c80830034652846f023a407a01fc0cd21c100b6006857300860d1c024836b203d009e2da800c8027102c1594011a03e0036016831702ce05a4041800d03820074097923b077e07ca006c06503fa0684016831702ce05a40068173025e007400880d3028e07dc009921103f500460b4802d062e059c0978011071e091c0fd8027117207da013c00d058605ca008c151002200340b9802d025e43c402b401180220542009c02d001a05cc09782c30459000e32380030c7d00460fb800d059205ca006c011030201940fe800d01061a4409e802d025e00741df859302d207cc3f5810c801b00b418b8167010600340b4838907ae0bd40328c6d0026023a006c00d0ca6020c0168031062e00740de803f00890036016812f0022034c0e08169002201940168317010604bc02581f703fe0034013812702b21b2c9068fed03c6231c3d880410dca07440a7819704fe3aba013c083003a0704006802d062e01042c9821502d200b418b87eb03a21f9407e81e8801b004403281b7001a05a40328085047a0144009c01303f9003604183d9005a04bc18b867501aa009c81d831920ae0254135800d029e05b2047c011030102362c980c8810b00b405c4083836e019618f802d811a07f40168f5a80a7191c0019002808b1b940a6403b8a76458201ac59b018900b6088801c8023469c01a400d842a150401d82050ed5001605282df13cd000e2fc80050bfe020c001800d0bf618e47a982011d1207b2002c5fd20f5000e2fc85fd20f6000c09786390059000e0068639000a020c2fe85f90bf618ec00180d501fd000e008800302e60bec3ee865b02a609241058f8080233d3c7c7872b1ef9001600680830bf218e4002823304723d3c0b986971ea10016041863902e617ec00880050d2e3e52002c01100ca1e042ff8083000a18e400685f90bf618ec2a38045066a0c3c07283d9052215141dd803e808b17f42fc84dd091500462ff8083000a00342fe85f90bf618ec2f1821d1e9e3dbc7c7804500221ff48218547097e014a032c5f90bfa41ec2fc85fb0c721e443cb83db06c5014e0228432801b023c2ff808304ae17f40298005049a17e42fd863b0bc6087404b8085001a38dc7198c5d098242aa006c097001a3ccc7be8c5d0fee20dc0328f7e812f3dbc7158f3118ba1fdc41b80651ee1023e2fe85f90fba17e42fe863b20f6151a044c50d20b9021671d800d1f01020e04186390015020e2fe85f9010a123c05d808302d21a8c45140858c7608242fe85f9010a41ec0974085840618ec10485ff0bf2020c097800315b638b416c815a810717f42fc907a80fb02748f8405980b238a47a9813122d63d8a031c07d00c607d40f88e2680fb3d0c711820f1e99018e71081311e8d01667148f4903ea3d4a029c00511120114715404d878e0f1451d4035806a06da020c3bf00ba00fa01dc6e503a2053c7534035881a383401a800b234e184c0ef81f703220b2c09740358d22025c7068035003a06b418a40358e7e06240888573005600d428c87c2806b1cfc0c480ae806715b4578401d806a0f64019819b0076000c0d5816902ce07f41ea804103e6092c0e38eb1003a063c0e080a302720e246c382f50b32476481092708083000c0b380d5033615dc1a4860d187a19a446787f1166233f405181cd031d00ee019819b0526070402081fd0076469c5b7818102d208c40b3403b80660a4c0e0819b008207f41a5818f0b0e00d40b4800b052604bc13a803b00b2037c0c0903103ed00ee0e08167011200ea020c0330526070401a819b0b3605a40e381f300c619d430240358066010401a80a3234e0a5c0054035806600d4001816702d207ec1e881ab03fa066c5988161119e18340f94041806600d40d581fd0336012c45c818f206a060201ac03303f6066c01a8041234e2dbc0c081670de60f4c02681fd1662233c4688fc30f5e014c365814080a71d243298d010d5a075c8a6404d96de059c8d381811c9204fc0b481f70ca6090a020c033008100d6019803503f5010607181fa806b)) (q (ReplayFast.packedGroup 6 0x1a94765402980c63b2c0148e07007204da014c0df08ea018a012c0cb017e038a010c00f0146009c0128a610042229c5314025804a0fb4007800114d2298c906802314b2232c427823b14a900963a280b70041003e088804314ba29a4012802914c222d446387b1114e0fb40a28e63070e28dc5318a53115e027405d800f024500a60a285bb146d00960a2806701450086534867100d9003e0c880c114d204740c8802106e60e1c529807d01f2003c00840218322008408e83ed082a398c4178a611f8600943628bb2804b42343298d80804301340688672802702bc0714005800a01e4072400580ae0064010821d009245ac02884410b8210dc2218029006e00ac01784bb098604cc23680250096222c20f80571c3a001414e801305660a34201811f0e3208bc09e402f809208748b5805100420094025888b083e015c21c802f00b212242ab80cf0252057402389e680b30124010821d22d6014421c802f004a012c445841f13f2016c02c8070800b087411a800480e30874411405b81d6048a02bc0490042087405c916b00a2110c01484390096009404180af006e222c015839500ae41f435e88df005e073c02d867501ca03ac411405b804202bc10e80b9009245ac02880250096222c1ca8439010600dc221805720fa00a401586bd11be073c01784910aae033c411405789c61ab2028c009009202e4041821d006e014400087bd025901460108009006e00ac012821d0092012c44581451c36107c70e805100ae07bc708805b023e16f425a80598fc206ca02bcf35044e08a2028ce1b02360904114404b80e64432024c083043a123411180490042009c0304049843a188402440478442387435280f08043020c10e80df000200840c6818b0892194c24880e900aa0ae4017402181be087400082b9004a020c0238021221a11b403d80bc8043037c10e800105720094041848d00e2453c0104047808e037c012821d23f201ec01580c508e60bf2023c0df043a000415c8025008e007c025914f01aa047c010404b802211b407f4047843a000415c80250172020c2ab84910022055c236807b025a0aa402c40378316022c2ab8258804b087423d8051004900a6063843700110096014821d0c52009423d880d189206ca014c21d00fe00a488686290092011c23d91510172020c0258259006e085c0474037843a01fc014910d0c520124041846d006e1ef463c4029843a020c03f86290092123402b80e90ca6112401481cb0f7a31e423a8047004e05aa02bd14f00c100a607486770cf619b42e88083091a08743148025009211ec03f885d0cbe454402380570052007c66d80d900961e4c0b54057843a000407486530892020c2468629009201fc2ab90a9006e09dc015403781e600dc12082788093051c73d84790bf203a2012c21d009245ac10e80490c52020c074848d0bf221dc2fc80250172020c04782370125009603f808308ee4434012848d0aae029a024c21d008e01fc041823f221a1234024809f010601fc886848d009202a402b4047801e01c2003c51302f5000e02384890106025402180b90ffe045c12f809b219e03b400f80a1000e000c056c4410039001e04180470912025405c80430ffe045c12f809b01da433c00f80a100c2001c218801c800f009c08687d1027e001c02f80ef07cd028613286210e7a03bc003806081370ff403c82892072026a023c095008602e4074810900aa1ffc12f8feb09aa011c09a802a81370ff404a804307b2035c83c87b901361352038c0e911820042029c0531015013e02780a100e2029c12d85bd010602c40b185c10c1e02b4087887303cd031625c814081630314097406781fa02fc05a80b10286040c21780670baa020c28e40b38ade0f5439c8587030e1bcc1fc82311d622cc418288cf11a61f9c44687f50166067a0a8c0af0d61019e03381031a59050e05a880a825b020c0a487bf21c2007c00d82a8817b0aa401540ab9c6204c47bb40698172225a016c02d01c9019678e801080c73b1c0f88eca80b3002489e4045800200c6289854280030004062801c800305440d98031072a000406280c3002a177475f403181860004022802702a2029c06280150bba188487e864502a617fc72d812c800300040618151014e03140a1803100c602ac02c84050365016617a8c79063a3f02018c0c30012030c0a880a70002050c1ca8031080a031463c80590f8a068c0724059872a10140c48045018615dc88d8625027e06a2018c1510365000601380c5003a05440618001072e1bac05380588003138426784df00020e5403480bd07ba0ccc1db802a800345ac062815109c2133c26f80c3014e0bd40aa83370002056463c80650ca600c4015406585fa019453f4159a47232220aac3a9075600aa0a9c6eb00b105460a881530aee12320a9c11d008a125a0a8d16b0032009c358414f9cae1ac20a6c5070055052e267802a829303740158055087e17442e687550979051e31080df117645ac074414581ca047403c808b0172051404180dd01fe007c004856324c6112c0648018828b02e408e8079011615dc0048563096a083203bc57700ed050e375839700c5050625a8542827f01e40d2413d8b723874709412f8aee13ba094cc89019e0372093c621000500ee130800f04c5003601d800c823f084c0064117837e) (q (ReplayFast.packedGroup 6 0xe00380010006007427c80df0022001401e841f012a294c007803a800f0004001800b0822037c052841f012a033453485bb004a298452a923b207a296409c881f000a294a001c00301c9000600580010332001c00680150202008200ac0070332028c0418005088228e40048105002600840928a410dea00f46c986851f1100360cc801d0041001e00d8a3c800300040cc800d004200540cc80070016028c00b8023152d001e0048083014a037c0178019000e143c0ba80368033037c2a18039005900360568032800300cc000808307b2043c04b8005003a028c0058441002e009c0048a81155600a400c8269200a306410381a6800300c4041819901be05fc010800d01ee0004017804522920864015400d801a0072018c199006100b602f80df01f60044016918901dd00b606e8011099e00fc016916501c900fe862803e801f003c027403f817204aa000c00100a500f600081268073003c10d4035801e000407a40318002003c01e40138412004a016c00104c900ae0078074805302e43ef4027a062004a012cce10025008e16d8012803f0b8c009401b859e004a00cc0011f91002e000800a802700640078001002610444f38e490629006600791910027003c00989dd0032041c00e4019803a003c00c80bf0012009c01781750a160964015401981be003c04a80a3014a273c4f4801713a1004e00980410146005604b91228027003c4ee800f012a00740038441089a0024009801504b2015a00ac4b10031001e0528015000e037a00cc00f13a2060c00789cf13c23c844f44015804a00ba009c00f0dea276a000c00f0002019c00a80130b82006c01180a3114e00644f085bb139d006600a80af0032007c0dd4023801e006c00a80b7000227a416b8051152d007e02880008037003c00d80150026170405b80af0002019c05189dd15b640ac46788d30fea01ac6d480cc8037006400a80af153d005601c800080271104000c0b9002a02bc00080130a2600ba000c0150002006c026838d07f60e9418e80150002006c057838d18f217ca00dc00f01720054009801f0c1e0254057801b0051007e5b78015803e009c01780150d61007e00780b90062008c0d98009082600b444b801f00c100c6007803100362782018c00f036600c405b800f006a003c0d98031016a00fc0518081004e006c024804b02c6075c08c8e16807f003c0d98031016a006c05180470092012c0b181d7001e009c021836b007d012e0078023016201dc08a404995a62bc452383ed02ee0b5c55a8a8f0cea012a023c00f006b06cc01880b50146006c00080bb006a2b4c5788a4707da039c0bb82d706fa2ad4547817d158900d600781b30062009c0488237006900fe6fb8e328063003c01781a3021614540378f1c803700c403480b9001e006c018844d04b200fa00dc00f017200c402484bf163a4784041801b008e1144248805d019100c6016800f097e002402d8031015e06cc00f800f097e00c405781b30046021c02d80090896018c62480651696038402a80b901320372032c4bf00b616f412e800080c712fc01880af0046002428c802a8063037c018802e80b70184013816480b3364c3de403980721ac202bc0832279014601c8a12809b02bc914404b9dfa0002024c6350001011e33a900f0001010e00880910172225c0304041801e277201cc63d000100ce0078842805305ec014802f018629840af8ac48003000400cce49022e0082000c001012a094c00c401f831200ac01984b5003e0b92000c00f0172000404186750ffe1242000c039015e037c000800f015e037c05c849702a211cc0894039801e208a019c01f0abe43840a4401f803e006c21e92628047003c62d4021801e06ca00cc00f000a274a007c00f0086064452e8023001e010c0198adb0042051400c8ad500ce02cc0694021801e010c521400f8082194c00781450032019c33880210322034c51b8a4f148e0fb42c482850e3a398c52088bf0cc60dcc5e68a3c804300640a28047004241c2007c00f006701043388018801f051400780670031003e007802388820512010c0270082048411b400f832200640108027001e021406980231ce244c2011c0d3032200640108027001e005c57c40218082006433a814501a6194c04181910072003401080df0186008c05d804880470f1c01988a30fca008c57c40498246036c38a830522621fc4449886b21ea2baa023c05f028901060a2801900821ab2019c8af00660652011c8cb004500e606f8475005e144c023402f828a00e4017807300c9011e0a78018807305141b5802f81be00bc01c8e3d03e238c462a80468073002410781311ee6369401c4047801200e601c814d0a8500e604486ce805f00bc62a8e4501be002401c402f81be00240178da51f1600e60418621011204fc24b402f81be00bc01c8089024e07d46c4803f8c42020c074808d112d00e606f8029024e45ac348821d0072046409d40398112049c412800919a600fa017c1f50156372c06f8009005e052c2a1402f9b9600240a640299d8e00e431080291d8200bc67b8cf509ce381c0f78ec9011221c401fc0830d5e00fc095801f003610f41544039805e00a47608ecb0262046c7038ec922124294767871b1da100be0148ec108da037a014c02903ea00b47034029805211cc06f40298052) (ReplayFast.packedGroup 1 0xa0004001800b003e2972002c0031c9200d2001c00b003a000c05f81050026020c01e800900b1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34606 : (runProg 6 (evenMask 217) (s34606,get4 s34606 0) p34606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h78 h80 h88 h99 h102 h103 h104 h119 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s34606 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,Z4798,Z960,Z960⟩,⟨(R u93 Z1583 93),Z5643,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2553 113),(R Z6747 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z141,Z3763,Z141,Z141⟩,⟨Z1114,(R (R Z4950 u12 12) u76 76),Z1114,Z1114⟩,⟨(R Z1870 u104 104),(R Z6086 u119 119),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2796,Z7089,Z2796,Z2796⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4059 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1304,(R (R Z5050 u12 12) u76 76),Z1304,Z1304⟩,⟨(R Z2210 u35 35),Z6362,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3037,(R Z7530 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z564,Z4326,Z564,Z564⟩,⟨Z1424,Z5336,Z1424,Z1424⟩,⟨(R u45 Z2385 45),Z6558,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3294,(R Z7800 u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z4839,Z992,Z992⟩,⟨(R Z1654 u88 88),Z5956,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6829,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3823,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1154 24),(R (R Z4969 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2051 u38 38) u39 39),(R Z6140 u104 104),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u24 Z2853 24),Z7220,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4083 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1344,(R Z5097 u78 78),Z1344,Z1344⟩,⟨Z2238,Z6394,Z2238,Z2238⟩,⟨(R u60 Z3060 60),Z7559,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4466,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1483 29),Z5417,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2446,(R Z6622 u104 104),Z2446,Z2446⟩,⟨Z3321,Z7830,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1008 24),(R (R (R Z4909 u12 12) u76 76) u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6006,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R Z2676 u124 124),(R Z6868 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z264,Z3874,Z264,Z264⟩,⟨(R u24 Z1204 24),(R (R Z4991 u12 12) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2150,(R Z6202 u104 104),Z2150,Z2150⟩,⟨(R u113 Z2939 113),(R Z7361 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z477,(R (R Z4118 u12 12) u76 76),Z477,Z477⟩,⟨Z1369,(R Z5181 u78 78),Z1369,Z1369⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6434 u119 119),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7629 u64 64) u119 119),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4687,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1499 93),Z5471,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2494 49),(R Z6658 u119 119),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1040 u88 88),(R (R Z4930 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1835,Z6046,Z1835,Z1835⟩,⟨Z2762,(R Z6958 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R Z323 u39 39),Z3990,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1220 24),(R (R Z5015 u12 12) u76 76),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2177,(R Z6262 u104 104),Z2177,Z2177⟩,⟨(R Z2993 u124 124),Z7499,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z533 u12 12),Z4239,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1403,Z5305,Z1403,Z1403⟩,⟨(R u109 Z2324 109),Z6516,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3208,Z7721,Z3208,Z3208⟩⟩,⟨⟨Z923,(R (R Z4744 u12 12) u76 76),Z923,Z923⟩,⟨(R u93 Z1535 93),Z5550,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6692 u119 119),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,Z4803,Z969,Z969⟩,⟨(R u93 Z1593 93),Z5782,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2557 113),Z6793,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3771,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1131,(R (R Z4954 u12 12) u76 76),Z1131,Z1131⟩,⟨(R u102 Z1969 102),Z6094,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2810 u39 39),Z7100,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z354,(R (R Z4066 u12 12) u76 76),Z354,Z354⟩,⟨Z1316,(R Z5058 u78 78),Z1316,Z1316⟩,⟨Z2218,(R Z6371 u104 104),Z2218,Z2218⟩,⟨Z3043,(R (R Z7542 u104 104) u119 119),Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4354,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1440,Z5342,Z1440,Z1440⟩,⟨(R u45 Z2398 45),(R Z6566 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3304,(R Z7806 u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z996 24),Z4866,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6838 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3843,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1161,(R (R Z4975 u12 12) u76 76),Z1161,Z1161⟩,⟨(R Z2056 u38 38),Z6150,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R (R Z2887 u104 104) u119 119),Z7276,(R (R Z2887 u104 104) u119 119),(R (R Z2887 u104 104) u119 119)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4097 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1349,(R Z5105 u78 78),Z1349,Z1349⟩,⟨Z2247,Z6406,Z2247,Z2247⟩,⟨(R u60 Z3067 60),(R Z7580 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z776,Z4499,Z776,Z776⟩,⟨(R u93 Z1487 93),Z5429,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6630,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3328,Z7835,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1019,(R (R (R Z4915 u12 12) u76 76) u78 78),Z1019,Z1019⟩,⟨(R u99 Z1800 99),(R Z6014 u119 119),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R Z2680 u124 124),Z6887,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z273 u38 38),Z3879,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1208 24),(R (R Z4997 u12 12) u76 76),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2156,Z6214,Z2156,Z2156⟩,⟨(R u60 Z2958 60),(R Z7382 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z505,(R Z4134 u78 78),Z505,Z505⟩,⟨Z1382,Z5194,Z1382,Z1382⟩,⟨(R u45 Z2297 45),Z6444,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3180 u64 64),(R Z7696 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4715,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1504 29),Z5495,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2502 49),Z6668,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3719,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1839 u35 35),Z6058,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u102 Z2770 102),(R Z7009 u104 104),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z329,Z4002,Z329,Z329⟩,⟨(R u24 Z1224 24),(R (R Z5020 u12 12) u76 76),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2181,Z6274,Z2181,Z2181⟩,⟨Z2997,Z7515,Z2997,Z2997⟩⟩,⟨⟨Z550,Z4251,Z550,Z550⟩,⟨Z1408,Z5316,Z1408,Z1408⟩,⟨(R u45 Z2333 45),Z6528,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3233 u64 64),(R Z7731 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z929,(R (R Z4749 u12 12) u76 76),Z929,Z929⟩,⟨(R u29 Z1555 29),Z5580,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),Z6704,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z980,Z4820,Z980,Z980⟩,⟨Z1606,Z5842,Z1606,Z1606⟩,⟨(R u49 Z2576 49),Z6800,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3795,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1143 u88 88),(R (R Z4960 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z6114,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨Z2840,(R Z7146 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z360,(R (R Z4071 u12 12) u76 76),Z360,Z360⟩,⟨Z1323,(R Z5073 u78 78),Z1323,Z1323⟩,⟨(R u99 Z2223 99),Z6378,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R Z3047 u124 124),Z7546,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4378,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5357,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2412 109),(R Z6604 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3311 u124 124),(R Z7810 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨(R u24 Z1000 24),Z4888,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1736,Z5986,Z1736,Z1736⟩,⟨Z2651,(R Z6847 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z207 1),Z3859,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1195 u88 88),(R (R Z4980 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),Z6164,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u119 119),Z7285,(R (R (R Z2891 u88 88) u104 104) u119 119),(R (R (R Z2891 u88 88) u104 104) u119 119)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4102 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R Z5136 u78 78),Z1355,Z1355⟩,⟨(R u60 Z2254 60),(R Z6418 u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7589 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u80 Z823 80),Z4531,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1491 93),Z5447,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2474 80),(R Z6638 u119 119),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3337,(R Z7844 u119 119),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1029,(R (R (R Z4920 u12 12) u76 76) u78 78),Z1029,Z1029⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6022,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R (R Z2731 u101 101) u119 119),Z6912,(R (R Z2731 u101 101) u119 119),(R (R Z2731 u101 101) u119 119)⟩⟩,⟨⟨Z285,Z3883,Z285,Z285⟩,⟨(R u24 Z1212 24),(R (R Z5002 u12 12) u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2165,Z6224,Z2165,Z2165⟩,⟨Z2971,(R Z7397 u64 64),Z2971,Z2971⟩⟩,⟨⟨(R Z509 u76 76),(R Z4182 u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1391,Z5218,Z1391,Z1391⟩,⟨(R u109 Z2313 109),Z6496,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,(R (R Z7708 u104 104) u119 119),Z3195,Z3195⟩⟩,⟨⟨Z883,(R (R Z4734 u12 12) u76 76),Z883,Z883⟩,⟨(R u29 Z1508 29),Z5502,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),Z6678,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),(R (R Z4939 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 Z1848 99),(R Z6070 u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u102 Z2774 102),Z7029,(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z334,Z4035,Z334,Z334⟩,⟨(R u29 Z1255 29),(R (R Z5040 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2185,Z6284,Z2185,Z2185⟩,⟨(R u60 Z3004 60),Z7520,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z556,Z4286,Z556,Z556⟩,⟨Z1412,Z5325,Z1412,Z1412⟩,⟨(R u109 Z2356 109),(R Z6540 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3243,(R (R Z7744 u104 104) u119 119),Z3243,Z3243⟩⟩,⟨⟨Z933,(R Z4761 u78 78),Z933,Z933⟩,⟨(R u29 Z1565 29),Z5610,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),(R Z6712 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,Z4828,Z986,Z986⟩,⟨(R u80 Z1642 80),Z5864,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2588 49),(R Z6810 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z180,Z3816,Z180,Z180⟩,⟨(R Z1147 u88 88),(R (R Z4965 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2047,Z6128,Z2047,Z2047⟩,⟨Z2846,(R (R Z7169 u64 64) u119 119),Z2846,Z2846⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4078 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1335,(R Z5083 u78 78),Z1335,Z1335⟩,⟨(R u99 Z2230 99),(R Z6386 u119 119),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3051,(R Z7553 u119 119),Z3051,Z3051⟩⟩,⟨⟨Z724,Z4418,Z724,Z724⟩,⟨(R u29 Z1468 29),Z5381,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6612 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3316 u124 124),(R Z7819 u119 119),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,(R (R (R Z4905 u12 12) u76 76) u78 78),Z1004,Z1004⟩,⟨(R u102 Z1751 102),(R Z5998 u104 104),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2667,(R (R Z6859 u104 104) u119 119),Z2667,Z2667⟩⟩,⟨⟨(R Z244 u101 101),Z3864,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R (R Z1199 u88 88) u119 119),(R (R Z4986 u12 12) u76 76),(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨(R u109 Z2122 109),Z6182,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),(R Z7312 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z459,(R (R Z4107 u12 12) u76 76),Z459,Z459⟩,⟨Z1359,(R Z5173 u78 78),Z1359,Z1359⟩,⟨Z2270,Z6426,Z2270,Z2270⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7614 u119 119),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4651,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1495 93),Z5460,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2490 49),(R Z6651 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1036 u88 88),(R (R Z4924 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1831,Z6030,Z1831,Z1831⟩,⟨Z2745,(R Z6951 u104 104),Z2745,Z2745⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z3974 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u24 Z1216 24),(R (R Z5008 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2173,Z6242,Z2173,Z2173⟩,⟨Z2989,Z7494,Z2989,Z2989⟩⟩,⟨⟨Z525,Z4206,Z525,Z525⟩,⟨Z1396,Z5273,Z1396,Z1396⟩,⟨(R u109 Z2318 109),Z6508,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3202,Z7715,Z3202,Z3202⟩⟩,⟨⟨Z907,(R (R Z4738 u12 12) u76 76),Z907,Z907⟩,⟨(R u93 Z1528 93),Z5538,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),Z6683,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3758,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1098 24),(R (R Z4945 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1858,Z6078,Z1858,Z1858⟩,⟨Z2778,Z7084,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4051 u12 12) u76 76) u78 78),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1287 93),(R (R Z5045 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2189,Z6350,Z2189,Z2189⟩,⟨Z3011,Z7525,Z3011,Z3011⟩⟩,⟨⟨(R Z560 u76 76),Z4314,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u60 Z1417 60),Z5329,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2361 109),Z6548,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3261 u119 119),Z7761,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z953,Z4787,Z953,Z953⟩,⟨(R u29 Z1569 29),Z5633,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2549 113),Z6737,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z962,Z4800,Z962,Z962⟩,⟨(R u93 Z1590 93),Z5645,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),Z6761,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z147,Z3764,Z147,Z147⟩,⟨Z1120,(R (R Z4951 u12 12) u76 76),Z1120,Z1120⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z6088 u119 119),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2802,(R Z7091 u119 119),Z2802,Z2802⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4062 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1307,(R (R Z5052 u12 12) u76 76),Z1307,Z1307⟩,⟨(R Z2211 u35 35),Z6364,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3038,(R Z7539 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z618,Z4330,Z618,Z618⟩,⟨(R u60 Z1426 60),Z5338,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2386 45),Z6560,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3298,(R (R Z7802 u64 64) u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z993,Z4855,Z993,Z993⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5958,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6831 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z190,Z3824,Z190,Z190⟩,⟨(R u24 Z1155 24),(R (R Z4972 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2053 u38 38) u39 39),Z6144,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u24 Z2856 24),(R Z7240 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4093 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1346,(R Z5100 u78 78),Z1346,Z1346⟩,⟨Z2242,Z6396,Z2242,Z2242⟩,⟨(R u60 Z3061 60),Z7564,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4487,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1484 93),Z5420,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6624 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3323,(R Z7831 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1009,(R (R (R Z4910 u12 12) u76 76) u78 78),Z1009,Z1009⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6008,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2677,(R Z6870 u119 119),Z2677,Z2677⟩⟩,⟨⟨(R Z270 u38 38),Z3875,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1205 24),(R (R Z4992 u12 12) u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2151,Z6206,Z2151,Z2151⟩,⟨Z2942,(R Z7370 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z478,(R (R Z4119 u12 12) u76 76),Z478,Z478⟩,⟨Z1370,(R Z5183 u78 78),Z1370,Z1370⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6436 u119 119),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7689 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4690,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z5472,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2495 49),(R Z6660 u119 119),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3715,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1041 u88 88),(R (R Z4931 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1836,Z6048,Z1836,Z1836⟩,⟨(R u102 Z2763 102),Z6985,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z324 u39 39),Z3994,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u24 Z1221 24),(R (R Z5016 u12 12) u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2178,Z6268,Z2178,Z2178⟩,⟨(R Z2994 u124 124),(R Z7500 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z536 u12 12),Z4246,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1404,Z5306,Z1404,Z1404⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z6518 u119 119),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3209,(R Z7722 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z924,(R (R Z4745 u12 12) u76 76),Z924,Z924⟩,⟨(R Z1552 u78 78),Z5568,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2522,(R Z6694 u119 119),Z2522,Z2522⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3506,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z970,Z4809,Z970,Z970⟩,⟨(R u93 Z1594 93),Z5784,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),Z6795,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3787,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1139,(R (R Z4955 u12 12) u76 76),Z1139,Z1139⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z6096,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨(R Z2811 u39 39),(R Z7106 u64 64),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4067 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1317,(R Z5066 u78 78),Z1317,Z1317⟩,⟨Z2219,(R Z6372 u104 104),Z2219,Z2219⟩,⟨Z3044,(R Z7543 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4362,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1441,Z5345,Z1441,Z1441⟩,⟨(R u109 Z2409 109),(R Z6567 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3305,(R (R Z7807 u64 64) u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z997,Z4867,Z997,Z997⟩,⟨(R Z1733 u38 38),Z5976,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2628,(R Z6840 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z194,Z3848,Z194,Z194⟩,⟨Z1167,(R (R Z4977 u12 12) u76 76),Z1167,Z1167⟩,⟨Z2083,(R Z6154 u119 119),Z2083,Z2083⟩,⟨(R (R Z2888 u88 88) u119 119),Z7280,(R (R Z2888 u88 88) u119 119),(R (R Z2888 u88 88) u119 119)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4098 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,(R Z5110 u78 78),Z1352,Z1352⟩,⟨(R u60 Z2248 60),Z6408,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3068 60),Z7581,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u80 Z811 80),Z4506,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1488 93),Z5436,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2468 80),Z6632,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3329,(R Z7836 u64 64),Z3329,Z3329⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,(R (R (R Z4916 u12 12) u76 76) u78 78),Z1023,Z1023⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z6016 u119 119),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2681,(R Z6893 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z276,Z3880,Z276,Z276⟩,⟨(R u24 Z1209 24),(R (R Z4998 u12 12) u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2157,Z6216,Z2157,Z2157⟩,⟨(R u60 Z2959 60),(R Z7387 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4142 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1383,Z5196,Z1383,Z1383⟩,⟨(R u45 Z2298 45),(R Z6446 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3181 u64 64),(R Z7705 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4718,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1505 29),Z5498,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R Z6670 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3722,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1842 u35 35),Z6060,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2771,(R Z7010 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u103 Z330 103),Z4006,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1226 24),(R (R Z5036 u12 12) u76 76),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2182,Z6276,Z2182,Z2182⟩,⟨(R Z2998 u124 124),Z7516,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z551,Z4254,Z551,Z551⟩,⟨Z1409,Z5317,Z1409,Z1409⟩,⟨(R u45 Z2335 45),(R Z6530 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3234 u64 64),(R Z7741 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z930,(R (R Z4750 u12 12) u76 76),Z930,Z930⟩,⟨(R u29 Z1556 29),Z5588,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),(R Z6706 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z983,Z4821,Z983,Z983⟩,⟨(R u24 Z1611 24),Z5845,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2577 49),Z6804,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3799,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1144 u88 88),(R (R Z4961 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6116,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2841,(R (R Z7151 u64 64) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4073 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1327,(R Z5074 u78 78),Z1327,Z1327⟩,⟨(R u99 Z2224 99),Z6380,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R Z3048 u124 124),(R Z7548 u119 119),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4382,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5369,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6606 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3312 u124 124),(R (R Z7811 u64 64) u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1001 24),Z4890,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1737 u38 38),Z5988,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2660,(R Z6856 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1196 u88 88) u119 119),(R (R Z4981 u12 12) u76 76),(R (R Z1196 u88 88) u119 119),(R (R Z1196 u88 88) u119 119)⟩,⟨(R u109 Z2115 109),(R Z6168 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7291 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4103 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R Z5141 u78 78),Z1356,Z1356⟩,⟨(R u60 Z2256 60),(R Z6420 u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7605 u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z4538,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u93 Z1492 93),Z5449,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2477 80),(R Z6640 u119 119),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3339,Z7846,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,(R (R Z4921 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1818,Z6024,Z1818,Z1818⟩,⟨Z2734,Z6946,Z2734,Z2734⟩⟩,⟨⟨(R u102 Z286 102),Z3885,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1213 24),(R (R Z5005 u12 12) u76 76),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2170,(R Z6230 u64 64),Z2170,Z2170⟩,⟨Z2978,Z7490,Z2978,Z2978⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4186 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1392,Z5221,Z1392,Z1392⟩,⟨(R u109 Z2314 109),(R Z6502 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3196,(R (R Z7711 u64 64) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z894,(R (R Z4735 u12 12) u76 76),Z894,Z894⟩,⟨(R u29 Z1509 29),Z5511,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2510 113),Z6680,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3390⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3739,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1091,(R (R Z4940 u12 12) u76 76),Z1091,Z1091⟩,⟨(R u99 Z1852 99),(R Z6072 u104 104),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2775,Z7046,Z2775,Z2775⟩⟩,⟨⟨(R u103 Z335 103),Z4042,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1278,(R (R Z5041 u12 12) u76 76),Z1278,Z1278⟩,⟨Z2186,Z6288,Z2186,Z2186⟩,⟨(R u60 Z3005 60),(R Z7521 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z557,Z4294,Z557,Z557⟩,⟨Z1413,Z5326,Z1413,Z1413⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6542,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3258 u119 119),(R (R Z7747 u64 64) u104 104),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z934,(R Z4767 u78 78),Z934,Z934⟩,⟨(R u29 Z1566 29),Z5613,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),Z6713,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z988,Z4831,Z988,Z988⟩,⟨(R u80 Z1644 80),Z5868,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2590 49),Z6811,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z183,Z3818,Z183,Z183⟩,⟨Z1148,(R (R Z4966 u12 12) u76 76),Z1148,Z1148⟩,⟨Z2048,Z6130,Z2048,Z2048⟩,⟨(R u24 Z2847 24),Z7204,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z380,(R (R Z4079 u12 12) u76 76),Z380,Z380⟩,⟨Z1341,(R Z5086 u78 78),Z1341,Z1341⟩,⟨(R u99 Z2232 99),(R Z6388 u119 119),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u60 Z3054 60),Z7554,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z745 u16 16),Z4442,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1472 29),Z5398,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6614 u104 104) u119 119),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3317,Z7820,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1005,(R (R (R Z4906 u12 12) u76 76) u78 78),Z1005,Z1005⟩,⟨(R u102 Z1755 102),(R Z6000 u104 104),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2670,(R Z6860 u104 104),Z2670,Z2670⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R Z1200 u119 119),(R (R Z4987 u12 12) u76 76),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u109 Z2128 109),Z6184,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),Z7313,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z465,(R (R Z4114 u12 12) u76 76),Z465,Z465⟩,⟨Z1360,(R Z5174 u78 78),Z1360,Z1360⟩,⟨Z2273,Z6428,Z2273,Z2273⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7617 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4659,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1496 93),Z5462,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2491 49),(R Z6652 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3706,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1037 u88 88),(R (R Z4925 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1832,Z6034,Z1832,Z1832⟩,⟨Z2749,Z6952,Z2749,Z2749⟩⟩,⟨⟨Z300,(R (R Z3975 u12 12) u76 76),Z300,Z300⟩,⟨(R u24 Z1217 24),(R (R Z5010 u12 12) u76 76),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2174,Z6252,Z2174,Z2174⟩,⟨Z2990,Z7495,Z2990,Z2990⟩⟩,⟨⟨Z529,Z4207,Z529,Z529⟩,⟨Z1400,Z5293,Z1400,Z1400⟩,⟨(R u109 Z2320 109),Z6510,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3205,Z7716,Z3205,Z3205⟩⟩,⟨⟨Z920,(R (R Z4739 u12 12) u76 76),Z920,Z920⟩,⟨(R u93 Z1530 93),Z5544,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),Z6684,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1107 24),(R (R Z4946 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1859,Z6080,Z1859,Z1859⟩,⟨(R u102 Z2779 102),Z7085,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4054 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1292 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2193,Z6352,Z2193,Z2193⟩,⟨Z3016,Z7526,Z3016,Z3016⟩⟩,⟨⟨(R Z561 u76 76),Z4315,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1418,Z5330,Z1418,Z1418⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6550,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R Z3263 u119 119),(R Z7797 u104 104),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨Z957,Z4788,Z957,Z957⟩,⟨(R u93 Z1580 93),Z5634,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),(R Z6740 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z967,Z4801,Z967,Z967⟩,⟨(R u93 Z1591 93),Z5732,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),Z6765,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z148,Z3767,Z148,Z148⟩,⟨Z1127,(R (R Z4952 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u102 Z1967 102),Z6090,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2808 u39 39),Z7092,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z347,(R (R Z4063 u12 12) u76 76),Z347,Z347⟩,⟨Z1309,(R (R Z5053 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2212,(R Z6369 u104 104),Z2212,Z2212⟩,⟨Z3041,(R Z7540 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4346,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1428 60),Z5339,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2394 45),Z6562,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3299,(R Z7803 u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z994 24),Z4861,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5962,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6832,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3825,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1158 24),(R (R Z4973 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2054 u38 38) u39 39),Z6146,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u24 Z2859 24),Z7245,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z406,(R (R Z4094 u12 12) u76 76),Z406,Z406⟩,⟨Z1347,(R Z5101 u78 78),Z1347,Z1347⟩,⟨Z2243,(R Z6398 u64 64),Z2243,Z2243⟩,⟨(R u60 Z3062 60),(R Z7565 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u80 Z758 80),Z4490,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1485 93),Z5421,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6626 u64 64) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3326,(R Z7832 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1017,(R (R (R Z4911 u12 12) u76 76) u78 78),Z1017,Z1017⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6010,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R Z2678 u124 124),(R Z6873 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z271 u38 38),Z3876,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1206 24),(R (R Z4995 u12 12) u76 76),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2152,Z6210,Z2152,Z2152⟩,⟨Z2946,(R Z7375 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z483 u12 12),(R Z4126 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1376,(R Z5189 u78 78),Z1376,Z1376⟩,⟨(R (R Z2293 u76 76) u124 124),Z6438,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3158,Z7690,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4691,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),Z5489,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),Z6662,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,(R (R Z4932 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1837,Z6050,Z1837,Z1837⟩,⟨Z2764,Z6987,Z2764,Z2764⟩⟩,⟨⟨(R Z325 u39 39),Z3995,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1222 24),(R (R Z5017 u12 12) u76 76),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2179,Z6270,Z2179,Z2179⟩,⟨(R Z2995 u124 124),Z7512,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z537 u12 12),Z4247,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1406,Z5313,Z1406,Z1406⟩,⟨(R u45 Z2330 45),(R Z6520 u119 119),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,Z7725,Z3211,Z3211⟩⟩,⟨⟨Z926,(R (R Z4746 u12 12) u76 76),Z926,Z926⟩,⟨Z1553,Z5577,Z1553,Z1553⟩,⟨(R u49 Z2523 49),(R Z6696 u119 119),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3528,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z971,Z4815,Z971,Z971⟩,⟨(R u93 Z1595 93),Z5785,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2574,(R Z6798 u104 104),Z2574,Z2574⟩⟩,⟨⟨Z164,Z3793,Z164,Z164⟩,⟨Z1140,(R (R Z4956 u12 12) u76 76),Z1140,Z1140⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R Z6098 u64 64),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R Z2812 u39 39),(R Z7120 u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z357,(R (R Z4069 u12 12) u76 76),Z357,Z357⟩,⟨Z1321,(R Z5068 u78 78),Z1321,Z1321⟩,⟨(R u99 Z2220 99),Z6374,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3045,(R Z7544 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4366,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1444,Z5350,Z1444,Z1444⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6568 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3306,(R (R Z7808 u104 104) u119 119),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,Z4883,Z998,Z998⟩,⟨(R Z1734 u38 38),Z5978,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u60 Z2645 60),Z6841,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3850,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,(R (R Z4978 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u45 Z2084 45),(R Z6156 u119 119),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2889 u88 88) u104 104) u119 119),(R Z7282 u64 64),(R (R (R Z2889 u88 88) u104 104) u119 119),(R (R (R Z2889 u88 88) u104 104) u119 119)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4099 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R Z5114 u78 78),Z1353,Z1353⟩,⟨(R u60 Z2250 60),Z6410,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3072 60),Z7582,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u80 Z812 80),Z4510,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1489 93),Z5438,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2471 80),Z6634,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3331,Z7840,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1024,(R (R (R Z4917 u12 12) u76 76) u78 78),Z1024,Z1024⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6018,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2682 49),(R Z6900 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3881,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1210 24),(R (R Z5000 u12 12) u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2159,(R Z6218 u119 119),Z2159,Z2159⟩,⟨(R u60 Z2962 60),Z7390,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4162 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1388,Z5207,Z1388,Z1388⟩,⟨(R u45 Z2302 45),(R Z6448 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3182 u64 64),(R Z7706 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4730,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1506 29),Z5499,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R Z6672 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R (R Z4937 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 Z1846 99),Z6062,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u102 Z2772 102),(R (R Z7015 u64 64) u104 104),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z332,Z4026,Z332,Z332⟩,⟨(R u24 Z1227 24),(R (R Z5037 u12 12) u76 76),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2183,(R Z6278 u119 119),Z2183,Z2183⟩,⟨Z2999,(R Z7518 u119 119),Z2999,Z2999⟩⟩,⟨⟨Z554,Z4258,Z554,Z554⟩,⟨Z1410,Z5320,Z1410,Z1410⟩,⟨(R u45 Z2336 45),(R Z6532 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3235 u64 64),(R Z7742 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z931,(R Z4756 u78 78),Z931,Z931⟩,⟨(R u29 Z1557 29),Z5591,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),(R Z6708 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z984,Z4822,Z984,Z984⟩,⟨(R (R Z1629 u16 16) u64 64),Z5849,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),(R Z6805 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z174,Z3800,Z174,Z174⟩,⟨(R Z1145 u88 88),(R (R Z4962 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6118,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2843,(R Z7154 u119 119),Z2843,Z2843⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4074 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1329,(R Z5078 u78 78),Z1329,Z1329⟩,⟨Z2225,Z6382,Z2225,Z2225⟩,⟨(R Z3049 u124 124),Z7549,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4406,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5378,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2420 109),(R Z6608 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3313 u124 124),(R (R Z7812 u104 104) u119 119),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1002 24),Z4899,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u102 Z1749 102),Z5990,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2661,(R Z6857 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1197 u88 88) u119 119),(R (R Z4984 u12 12) u76 76),(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,⟨(R u109 Z2116 109),Z6178,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),Z7307,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4105 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,(R Z5146 u78 78),Z1357,Z1357⟩,⟨(R u60 Z2259 60),Z6422,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7606 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),Z4539,(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u93 Z1493 93),Z5452,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2480 80),Z6644,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3341,(R (R Z7851 u64 64) u119 119),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,(R (R Z4922 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1829,(R Z6026 u64 64),Z1829,Z1829⟩,⟨Z2736,Z6948,Z2736,Z2736⟩⟩,⟨⟨(R u102 Z289 102),Z3886,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u24 Z1214 24),(R (R Z5006 u12 12) u76 76),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2171,(R Z6232 u64 64),Z2171,Z2171⟩,⟨Z2979,Z7491,Z2979,Z2979⟩⟩,⟨⟨Z512,Z4190,Z512,Z512⟩,⟨Z1394,Z5225,Z1394,Z1394⟩,⟨(R u109 Z2316 109),(R Z6504 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3197,Z7712,Z3197,Z3197⟩⟩,⟨⟨Z904,(R (R Z4736 u12 12) u76 76),Z904,Z904⟩,⟨(R u29 Z1510 29),Z5522,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2511 113),Z6681,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3741,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,(R (R Z4941 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u99 Z1853 99),Z6074,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u102 Z2776 102),Z7054,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u103 Z336 103),Z4046,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1281 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2187,(R Z6290 u64 64),Z2187,Z2187⟩,⟨(R u60 Z3006 60),(R Z7523 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z558,Z4306,Z558,Z558⟩,⟨Z1414,Z5327,Z1414,Z1414⟩,⟨(R u109 Z2358 109),Z6544,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3259 u119 119),Z7748,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z936,Z4774,Z936,Z936⟩,⟨(R u29 Z1567 29),Z5615,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),(R Z6723 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,Z4836,Z989,Z989⟩,⟨(R u80 Z1648 80),Z5935,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2600 u35 35),Z6812,(R Z2600 u35 35),(R Z2600 u35 35)⟩⟩,⟨⟨Z186,Z3820,Z186,Z186⟩,⟨(R u24 Z1149 24),(R (R Z4967 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2049,Z6132,Z2049,Z2049⟩,⟨(R u24 Z2850 24),(R Z7207 u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4081 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1342,(R Z5087 u78 78),Z1342,Z1342⟩,⟨Z2234,Z6390,Z2234,Z2234⟩,⟨(R u60 Z3055 60),Z7555,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4446,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1476 29),Z5408,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2424 109),(R (R Z6616 u104 104) u119 119),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3319,Z7821,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1006 24),(R (R (R Z4907 u12 12) u76 76) u78 78),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u102 Z1756 102),Z6002,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2673,(R (R Z6862 u64 64) u104 104),Z2673,Z2673⟩⟩,⟨⟨Z255,Z3868,Z255,Z255⟩,⟨(R u24 Z1202 24),(R (R Z4989 u12 12) u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2133 u97 97),Z6192,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2933 113),Z7314,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z466,(R (R Z4115 u12 12) u76 76),Z466,Z466⟩,⟨Z1363,(R Z5176 u78 78),Z1363,Z1363⟩,⟨Z2279,Z6430,Z2279,Z2279⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7622 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),Z4666,(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨(R u93 Z1497 93),Z5466,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2492 49),Z6654,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3355⟩⟩,⟨⟨⟨Z87,Z3708,Z87,Z87⟩,⟨(R Z1038 u88 88),(R (R Z4926 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1833,Z6036,Z1833,Z1833⟩,⟨Z2752,Z6953,Z2752,Z2752⟩⟩,⟨⟨Z308,Z3983,Z308,Z308⟩,⟨(R u24 Z1218 24),(R (R Z5011 u12 12) u76 76),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2175,Z6254,Z2175,Z2175⟩,⟨Z2991,(R Z7497 u119 119),Z2991,Z2991⟩⟩,⟨⟨Z530,Z4231,Z530,Z530⟩,⟨Z1401,Z5298,Z1401,Z1401⟩,⟨(R u109 Z2321 109),Z6512,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3206,(R Z7719 u119 119),Z3206,Z3206⟩⟩,⟨⟨Z921,(R (R Z4740 u12 12) u76 76),Z921,Z921⟩,⟨(R u93 Z1531 93),Z5547,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),(R Z6688 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3422⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3760,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 Z1108 24),(R (R Z4947 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1860,Z6082,Z1860,Z1860⟩,⟨(R u102 Z2780 102),(R Z7087 u104 104),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z343,(R (R Z4055 u12 12) u76 76),Z343,Z343⟩,⟨(R u93 Z1293 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,Z6358,Z2199,Z2199⟩,⟨Z3018,Z7528,Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),Z4318,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u60 Z1420 60),Z5334,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2382,(R Z6554 u119 119),Z2382,Z2382⟩,⟨Z3292,(R Z7798 u104 104),Z3292,Z3292⟩⟩,⟨⟨Z958,Z4789,Z958,Z958⟩,⟨(R u93 Z1581 93),Z5636,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),Z6741,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z968,Z4802,Z968,Z968⟩,⟨(R u93 Z1592 93),Z5772,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2556 113),(R Z6778 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z160,Z3769,Z160,Z160⟩,⟨Z1128,(R (R Z4953 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u102 Z1968 102),Z6092,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2809,Z7093,Z2809,Z2809⟩⟩,⟨⟨Z353,(R (R Z4065 u12 12) u76 76),Z353,Z353⟩,⟨Z1310,(R (R Z5056 u12 12) u76 76),Z1310,Z1310⟩,⟨(R u99 Z2217 99),(R Z6370 u104 104),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3042,(R Z7541 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4350,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1431 60),Z5340,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2395 45),Z6564,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3300,(R (R Z7804 u104 104) u119 119),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z995 24),Z4864,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5966,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2616 113),Z6833,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3830,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1160,(R (R Z4974 u12 12) u76 76),Z1160,Z1160⟩,⟨(R Z2055 u39 39),Z6148,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2877,Z7275,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4095 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,(R Z5103 u78 78),Z1348,Z1348⟩,⟨(R u60 Z2245 60),(R Z6400 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3066 60),(R Z7566 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u80 Z759 80),Z4498,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1486 93),Z5427,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6628 u64 64) u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3327,(R Z7833 u119 119),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z61,Z3653,Z61,Z61⟩,⟨Z1018,(R (R (R Z4914 u12 12) u76 76) u78 78),Z1018,Z1018⟩,⟨(R u99 Z1799 99),Z6012,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2679 u124 124),Z6876,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z272 u38 38),Z3878,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1207 24),(R (R Z4996 u12 12) u76 76),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2154,Z6212,Z2154,Z2154⟩,⟨Z2953,(R (R Z7376 u64 64) u104 104),Z2953,Z2953⟩⟩,⟨⟨Z495,(R Z4130 u78 78),Z495,Z495⟩,⟨Z1380,(R Z5192 u78 78),Z1380,Z1380⟩,⟨(R (R Z2294 u76 76) u124 124),Z6440,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3179 u64 64),Z7691,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4702,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1503 29),Z5493,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2501 49),Z6664,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3718,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),(R (R Z4933 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,Z6052,Z1838,Z1838⟩,⟨(R u102 Z2768 102),Z6996,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z328,Z3998,Z328,Z328⟩,⟨(R u24 Z1223 24),(R (R Z5019 u12 12) u76 76),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2180,Z6272,Z2180,Z2180⟩,⟨(R Z2996 u124 124),(R Z7514 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z538,Z4250,Z538,Z538⟩,⟨Z1407,Z5314,Z1407,Z1407⟩,⟨(R u45 Z2332 45),Z6524,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3232 u64 64),Z7730,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z927,(R (R Z4747 u12 12) u76 76),Z927,Z927⟩,⟨(R u29 Z1554 29),Z5579,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),(R (R Z6698 u64 64) u119 119),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z979,Z4816,Z979,Z979⟩,⟨Z1604,Z5788,Z1604,Z1604⟩,⟨Z2575,Z6799,Z2575,Z2575⟩⟩,⟨⟨(R Z165 u12 12),Z3794,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1142 u88 88),(R (R Z4959 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R Z6100 u64 64),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R Z2813 u39 39),(R Z7145 u104 104),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4070 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1322,(R Z5071 u78 78),Z1322,Z1322⟩,⟨Z2222,Z6376,Z2222,Z2222⟩,⟨(R Z3046 u124 124),(R (R Z7545 u64 64) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4374,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1450,Z5353,Z1450,Z1450⟩,⟨(R u109 Z2411 109),(R Z6602 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3310,(R Z7809 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3615,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z999,Z4887,Z999,Z999⟩,⟨(R Z1735 u38 38),Z5980,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u60 Z2646 60),Z6842,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1191,(R (R Z4979 u12 12) u76 76),Z1191,Z1191⟩,⟨Z2107,Z6160,Z2107,Z2107⟩,⟨(R (R (R Z2890 u88 88) u104 104) u119 119),Z7284,(R (R (R Z2890 u88 88) u104 104) u119 119),(R (R (R Z2890 u88 88) u104 104) u119 119)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4101 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R Z5123 u78 78),Z1354,Z1354⟩,⟨Z2253,Z6412,Z2253,Z2253⟩,⟨(R (R u60 Z3073 60) u64 64),Z7586,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u80 Z813 80),Z4515,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1490 93),Z5439,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2473,Z6636,Z2473,Z2473⟩,⟨Z3333,(R Z7842 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3666,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R (R (R Z4919 u12 12) u76 76) u78 78),Z1025,Z1025⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6020,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u113 Z2714 113),Z6903,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3882,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1211 24),(R (R Z5001 u12 12) u76 76),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2164,(R Z6220 u119 119),Z2164,Z2164⟩,⟨Z2965,(R Z7396 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4166 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1390,Z5217,Z1390,Z1390⟩,⟨(R u45 Z2312 45),Z6494,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3183,(R Z7707 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1507 29),Z5501,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),(R Z6676 u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),(R (R Z4938 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u99 Z1847 99),Z6064,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2773,Z7017,Z2773,Z2773⟩⟩,⟨⟨(R u103 Z333 103),Z4034,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1254,(R (R Z5038 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2184,(R Z6280 u119 119),Z2184,Z2184⟩,⟨(R u60 Z3000 60),Z7519,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z555,Z4266,Z555,Z555⟩,⟨Z1411,Z5322,Z1411,Z1411⟩,⟨(R u45 Z2339 45),(R Z6538 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3237,(R Z7743 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z932,(R Z4758 u78 78),Z932,Z932⟩,⟨(R u29 Z1564 29),Z5601,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),(R Z6710 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3555,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z985,Z4824,Z985,Z985⟩,⟨(R u80 Z1638 80),Z5859,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2586 49),Z6807,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z177,Z3813,Z177,Z177⟩,⟨Z1146,(R (R Z4964 u12 12) u76 76),Z1146,Z1146⟩,⟨(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u119 119),Z6120,(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u119 119),(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u119 119)⟩,⟨(R u24 Z2844 24),Z7165,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4075 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1330,(R Z5082 u78 78),Z1330,Z1330⟩,⟨(R u99 Z2229 99),Z6384,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z3050 u124 124),Z7550,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z696,Z4414,Z696,Z696⟩,⟨(R (R Z1465 u76 76) u124 124),Z5380,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2421 109),(R Z6610 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3315 u124 124),(R (R Z7817 u64 64) u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,(R (R (R Z4904 u12 12) u76 76) u78 78),Z1003,Z1003⟩,⟨(R u102 Z1750 102),Z5992,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2666,(R Z6858 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z232 65),Z3863,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1198 u88 88) u119 119),(R (R Z4985 u12 12) u76 76),(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,⟨(R u109 Z2121 109),Z6180,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),Z7310,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z455,(R (R Z4106 u12 12) u76 76),Z455,Z455⟩,⟨Z1358,(R Z5152 u78 78),Z1358,Z1358⟩,⟨Z2269,Z6424,Z2269,Z2269⟩,⟨(R (R u60 Z3078 60) u64 64),Z7612,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4583,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1494 93),Z5457,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2482 u104 104),Z6648,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1035,(R (R Z4923 u12 12) u76 76),Z1035,Z1035⟩,⟨Z1830,(R Z6028 u64 64),Z1830,Z1830⟩,⟨Z2743,Z6949,Z2743,Z2743⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z3899 u12 12) u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1215 24),(R (R Z5007 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2172,Z6238,Z2172,Z2172⟩,⟨Z2982,(R Z7493 u104 104),Z2982,Z2982⟩⟩,⟨⟨Z524,Z4199,Z524,Z524⟩,⟨Z1395,Z5251,Z1395,Z1395⟩,⟨(R u109 Z2317 109),Z6506,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3198,(R Z7714 u119 119),Z3198,Z3198⟩⟩,⟨⟨Z906,(R (R Z4737 u12 12) u76 76),Z906,Z906⟩,⟨(R u93 Z1527 93),Z5532,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),Z6682,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1096 24),(R (R Z4942 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u99 Z1854 99),Z6076,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u102 Z2777 102),Z7082,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z340,(R (R (R Z4050 u12 12) u76 76) u78 78),Z340,Z340⟩,⟨(R u93 Z1286 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2188,(R Z6292 u64 64),Z2188,Z2188⟩,⟨(R u60 Z3009 60),Z7524,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z559 u76 76),Z4310,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1415,Z5328,Z1415,Z1415⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6546,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3260,(R Z7758 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z943,Z4784,Z943,Z943⟩,⟨(R u29 Z1568 29),Z5616,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),Z6724,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z990 24),Z4837,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u80 Z1651 80),Z5954,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2603 113),(R Z6817 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3821,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1152 24),(R (R Z4968 u12 12) u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2050,(R Z6138 u104 104),Z2050,Z2050⟩,⟨Z2852,Z7209,Z2852,Z2852⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4082 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1343,(R Z5090 u78 78),Z1343,Z1343⟩,⟨(R u99 Z2235 99),Z6392,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u60 Z3056 60),(R Z7556 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4462,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1477 29),Z5410,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,(R Z6620 u104 104),Z2435,Z2435⟩,⟨Z3320,Z7825,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1007 24),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1762 u97 97),Z6004,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2675 u124 124),Z6863,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z261,Z3873,Z261,Z261⟩,⟨(R u24 Z1203 24),(R (R Z4990 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2136,Z6194,Z2136,Z2136⟩,⟨(R u113 Z2934 113),(R Z7316 u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z476,(R (R Z4117 u12 12) u76 76),Z476,Z476⟩,⟨Z1368,(R Z5177 u78 78),Z1368,Z1368⟩,⟨(R Z2289 u124 124),Z6432,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7625,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z830,Z4686,Z830,Z830⟩,⟨(R u93 Z1498 93),Z5469,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2493 49),Z6656,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨Z1039,(R (R Z4927 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1834,Z6038,Z1834,Z1834⟩,⟨(R Z2757 u38 38),Z6954,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z314,Z3986,Z314,Z314⟩,⟨(R u24 Z1219 24),(R (R Z5014 u12 12) u76 76),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2176,Z6256,Z2176,Z2176⟩,⟨Z2992,Z7498,Z2992,Z2992⟩⟩,⟨⟨Z531,Z4238,Z531,Z531⟩,⟨Z1402,Z5302,Z1402,Z1402⟩,⟨(R u109 Z2323 109),Z6514,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3207,Z7720,Z3207,Z3207⟩⟩,⟨⟨Z922,(R (R Z4741 u12 12) u76 76),Z922,Z922⟩,⟨(R u93 Z1533 93),Z5549,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),(R Z6690 u119 119),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3424⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3762,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u24 Z1111 24),(R (R Z4948 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1864,Z6084,Z1864,Z1864⟩,⟨Z2782,Z7088,Z2782,Z2782⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4058 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1299 93),(R (R Z5049 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2208,Z6360,Z2208,Z2208⟩,⟨Z3025,Z7529,Z3025,Z3025⟩⟩,⟨⟨(R Z563 u76 76),Z4322,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u60 Z1422 60),Z5335,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2383 45),(R Z6556 u119 119),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3293,(R (R Z7799 u104 104) u119 119),Z3293,Z3293⟩⟩,⟨⟨Z959,Z4795,Z959,Z959⟩,⟨(R u93 Z1582 93),Z5637,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),Z6742,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3496⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34606 ok34606)
