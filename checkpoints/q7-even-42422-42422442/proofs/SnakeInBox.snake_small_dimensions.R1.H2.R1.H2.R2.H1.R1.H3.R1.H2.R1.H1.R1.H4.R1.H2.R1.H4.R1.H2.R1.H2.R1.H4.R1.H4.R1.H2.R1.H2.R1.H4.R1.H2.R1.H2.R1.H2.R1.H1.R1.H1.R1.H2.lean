import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 963875879145439267) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 9298239971626505338924) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 15973179502) (lf 16443613413) (lf 16443613413))) (node (node (lf 11208417415) (lf 3408175) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 8264916043329066860560) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595147913) (lf 9298023804341949300790) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 91268994875406) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 3342697) (lf 1187857) (lf 1187857)) (node (lf 7717953587) (lf 95668115193886) (lf 7717953587) (lf 7717953587)) (node (lf 14430150867) (lf 138555109113976) (lf 14430150867) (lf 14430150867)) (node (lf 16175177937) (lf 1098968476816965668) (lf 16175177937) (lf 16175177937))) (node (node (lf 12282159239) (lf 819747502097350696) (lf 12282159239) (lf 12282159239)) (node (lf 11511056563710617616424) (lf 8264961092519480180776) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1843421) (lf 747687708499165220) (lf 1843421) (lf 1843421)) (node (lf 136905775440055) (lf 127557308317776) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1335431) (lf 3293449) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1080973874818842696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734143692805) (lf 9150449847353957941294) (lf 46734143692805) (lf 46734143692805)) (node (lf 6912794663) (lf 76974940848136) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342520453) (lf 3350935) (lf 11342520453) (lf 11342520453)) (node (lf 8707709974640019669132) (lf 98965710602256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906513037) (lf 109964048269376) (lf 15906513037) (lf 15906513037)) (node (lf 16175177963) (lf 82473304375316) (lf 16175177963) (lf 16175177963))) (node (node (lf 14026940559) (lf 3277173) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 9298023791147809767454) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 1130534357481406472) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 1098969576328593446) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 819749701120606252) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 9298167911833444024360) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348688) (lf 11141341222) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264583224) (lf 135256305746036) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174537) (lf 15033172003) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027664485213765386246) (lf 136351119769646) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66528037642313) (lf 140746615619592) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140957189) (lf 3244363) (lf 1140957189) (lf 1140957189)) (node (lf 16040583343) (lf 8265096187314162008080) (lf 16040583343) (lf 16040583343)) (node (lf 16040845455) (lf 131954281152576) (lf 16040845455) (lf 16040845455)) (node (lf 1957999) (lf 134150351650836) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 3383707) (lf 14161436819) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 9298122870339612098590) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 1130538755796418572) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104933028083) (lf 1044949469739221048) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8191210140077751713934) (lf 1080959579020197934) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 532541) (lf 8264952087519248678956) (lf 532541) (lf 532541)) (node (lf 942147) (lf 138005084799032) (lf 942147) (lf 942147)) (lf 2072701))) (node (node (node (lf 1543577607) (lf 3162407) (lf 1543577607) (lf 1543577607)) (node (lf 11342749833) (lf 6198817656675055681552) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 8265096207105371308084) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803301) (lf 140746884055052) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 25840603750407) (lf 3408225) (lf 25840603750407) (lf 25840603750407)) (node (lf 16174653609) (lf 9297915704756752678942) (lf 16174653609) (lf 16174653609)) (node (lf 15101206729) (lf 9298167936022699835476) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695761) (lf 9076689879462610255894) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954862087049461892) (lf 9664225296) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 855784546461073558) (lf 9297933724652820332584) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056413) (lf 137998641856532) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513108) (lf 134153572876356) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1368227) (lf 12080930868) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 9298023798844391161900) (lf 4362592311) (lf 4362592311)) (node (lf 8929278100447367282850) (lf 1130531063107223622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 141304224751809)))) (node (node (node (node (lf 155655) (lf 3293443) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 1080969471201902627) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581247) (lf 138550008840236) (lf 1581247) (lf 1581247)) (node (lf 16443547813) (lf 16846340214) (lf 16443547813) (lf 16443547813))) (node (node (lf 22541129293831) (lf 3424565) (lf 22541129293831) (lf 22541129293831)) (node (lf 11068532857727317475340) (lf 6641611572038928285712) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107132035209) (lf 8265096208204882935862) (lf 128107132035209) (lf 128107132035209)) (node (lf 1126030764565946538) (lf 7305793436785970806798) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 44531361882121) (lf 3309933) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148170899) (lf 8264952079822667284510) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 738675560167014408) (lf 14430134419) (lf 14430134419)) (node (lf 17248952529) (lf 8781541981979301953572) (lf 17248952529) (lf 17248952529))) (node (node (lf 118208171532435) (lf 1008898686447255592) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 8265006128515753967656) (lf 516157) (lf 516157)) (node (lf 2072797) (lf 11007123492) (lf 2072797) (lf 2072797)) (node (lf 1117028513516142806) (lf 17181573200) (lf 1117028513516142806) (lf 1117028513516142806)))) (node (node (node (lf 1597579) (lf 3211535) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 963886879429279828) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295834821) (lf 7896107279136445759534) (lf 14295834821) (lf 14295834821)) (node (lf 15638257831) (lf 7305586267904576503816) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490266249) (lf 3473729) (lf 13490266249) (lf 13490266249)) (node (lf 61026049777679) (lf 9150404794865009737744) (lf 61026049777679) (lf 61026049777679)) (node (lf 120960239304844) (lf 9150539929242110165056) (lf 120960239304844) (lf 120960239304844)) (node (lf 15906726061) (lf 91269397528596) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187981) (lf 3342711) (lf 1187981) (lf 1187981)) (node (lf 93091568025198314593337380) (lf 8855337962174994251806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 698136016963354636) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727329415221) (lf 1153030367398641702) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 156136825651220) (lf 1008900880973791267) (lf 156136825651220) (lf 156136825651220)) (node (lf 1564827) (lf 9298275998224501112872) (lf 1564827) (lf 1564827)) (node (lf 193520556802128) (lf 1130533259983028262) (lf 193520556802128) (lf 193520556802128)) (lf 136905775554793))) (node (node (node (lf 10000343173) (lf 3522845) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999397) (lf 1117024657037197347) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430052551) (lf 100067638165556) (lf 14430052551) (lf 14430052551)) (node (lf 108807751488355205487820872) (lf 1153030365385375752) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 95117487743115) (lf 3424597) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 116557896908816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130856783577230) (lf 8265096218100487585864) (lf 130856783577230) (lf 130856783577230)) (node (lf 16175194347) (lf 7305658333195195957270) (lf 16175194347) (lf 16175194347))) (node (node (lf 5704425491) (lf 819734300642795536) (lf 5704425491) (lf 5704425491)) (node (lf 34638441930791) (lf 9298167906335885885470) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108007568553951382) (lf 1130494775464869902) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664576181) (lf 16375513144) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15100797073) (lf 11677319203) (lf 15100797073) (lf 15100797073)) (node (lf 8389107765) (lf 7084369473998944649260) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 1130512371275055172) (lf 1990885) (lf 1990885)) (lf 114852565098911132447113276))) (node (node (node (lf 2617368583) (lf 3309863) (lf 2617368583) (lf 2617368583)) (node (lf 1044928033423917192) (lf 7379409277394614468624) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874309) (lf 8855446060660679245876) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899561) (lf 114358605185036) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961448981879765196806) (lf 3514795) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12953395345) (lf 7084324430306089467934) (lf 12953395345) (lf 12953395345)) (node (lf 15101206673) (lf 138552693194836) (lf 15101206673) (lf 15101206673)) (node (lf 1657386792527921232) (lf 127553416003606) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 30238650327047) (lf 810737553727979550) (lf 30238650327047) (lf 30238650327047)) (node (lf 1107989974220062870) (lf 7822203205952626606120) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826971) (lf 140747891441684) (lf 1826971) (lf 1826971)) (node (lf 9298262528114529304756) (lf 114362497499206) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 29140078370853) (lf 864791194952532022) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 9298059827641410191404) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 140754334302278) (lf 7047258181) (lf 7047258181)) (lf 141303956250849)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 1116998271643877440) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 7379517380278345973806) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 1130538761970434152) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740061023700435124228) (lf 3211577) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11611234445) (lf 9297942718657935556624) (lf 11611234445) (lf 11611234445)) (node (lf 1044949476249747592) (lf 9150593966940080570422) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792478765) (lf 8707754993589701623822) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1225023080250834952) (lf 3285391) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 16308920467) (lf 8264961087021922041886) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 1130511267736879112) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679251) (lf 8781587017975575740452) (lf 7852679251) (lf 7852679251))) (node (node (lf 118209782210711) (lf 1134999476013858856) (lf 118209782210711) (lf 118209782210711)) (node (lf 516147) (lf 8855337967672552390696) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 140748495478820) (lf 6376054815) (lf 6376054815)) (node (lf 1117028512710705334) (lf 1153055658985029712) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1089541) (lf 3522833) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447522) (lf 1135023665269669972) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907571875973) (lf 116559910174766) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781959) (lf 8560027915313891016712) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885787659) (lf 3195205) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 8265006115321614434320) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14966988999) (lf 9298122889031309770816) (lf 14966988999) (lf 14966988999)) (node (lf 16980517101) (lf 107762072190996) (lf 16980517101) (lf 16980517101))) (node (node (lf 1712273) (lf 3187075) (lf 1712273) (lf 1712273)) (node (lf 134702322573461) (lf 7896161313535881281566) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003847) (lf 747682759690207244) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329300565) (lf 129753513033766) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1288063580368977934) (lf 11544059948) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 2056371) (lf 6715398563727063498796) (lf 2056371) (lf 2056371)) (node (lf 17248821469) (lf 140748629696550) (lf 17248821469) (lf 17248821469)) (lf 136905708437736))) (node (node (node (lf 11074117765) (lf 3473695) (lf 11074117765) (lf 11074117765)) (node (lf 10920940896786378440740) (lf 16107724912) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 118210990497927) (lf 8265006135112823734324) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205487591464) (lf 134149546344456) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11611021453) (lf 3424599) (lf 11611021453) (lf 11611021453)) (node (lf 16174669997) (lf 123154966773776) (lf 16174669997) (lf 16174669997)) (node (lf 53331750363153) (lf 9150593976835685220424) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194287) (lf 10066788374) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981059645083369476) (lf 1008895936393117712) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 30239992635415) (lf 131951999451166) (lf 30239992635415) (lf 30239992635415)) (node (lf 778333) (lf 10403037198) (lf 778333) (lf 778333)) (node (lf 139104933028021) (lf 140753863868472) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1843393) (lf 819754099167117364) (lf 1843393) (lf 1843393)) (node (lf 12953559221) (lf 8855256905078282829868) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 1130531062973005892) (lf 1990887) (lf 1990887)) (lf 139104664527037))) (node (node (node (lf 4765048839) (lf 3244331) (lf 4765048839) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 86871082516496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101532530700077023300) (lf 131953475846196) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 132506789159081) (lf 1153055654421626892) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96217938911371) (lf 3228003) (lf 96217938911371) (lf 96217938911371)) (node (lf 864786797510852752) (lf 8855211861385427648542) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 14027399313) (lf 138552827412566) (lf 14027399313) (lf 14027399313)) (node (lf 16175194345) (lf 747687701855387684) (lf 16175194345) (lf 16175194345))) (node (node (lf 10256777044238822162438) (lf 1080971123556745246) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524279136309) (lf 6715425583125804515368) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810525) (lf 1130511268676403222) (lf 1810525) (lf 1810525)) (node (lf 66528440148023) (lf 134153707094086) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 88255274378863047984037892) (lf 1080971125167358006) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575583) (lf 116559775957036) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 1130533262801600592) (lf 7315693605) (lf 7315693605)) (lf 1157563659344281792)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 12885426211) (lf 56628540203047) (lf 56628540203047)) (node (lf 1614019) (lf 100067235512366) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 140754334629998) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731907719) (lf 3391803) (lf 9731907719) (lf 9731907719)) (node (lf 12684992653) (lf 8264952072126085890064) (lf 12684992653) (lf 12684992653)) (node (lf 15906513093) (lf 136351656640566) (lf 15906513093) (lf 15906513093)) (node (lf 68726792429613) (lf 134149948997646) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9731956873) (lf 3482023) (lf 9731956873) (lf 9731956873)) (node (lf 31339638579221) (lf 7896071241543333707806) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 16845438984) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 1153049058962374692) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237129) (lf 783720896249823267) (lf 1237129) (lf 1237129)) (node (lf 11585104751533025017898) (lf 8855392010868080934952) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 14967038111) (lf 137999849816102) (lf 14967038111) (lf 14967038111)) (node (lf 66528440393785) (lf 135255500439656) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 14362632278) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 9298167915131978907694) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841))) (node (node (lf 765696608578928779) (lf 3293511) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 12819226791) (lf 105562780467216) (lf 12819226791) (lf 12819226791)) (node (lf 14966988943) (lf 9298167925027583557696) (lf 14966988943) (lf 14966988943)) (node (lf 139104127590573) (lf 114359142055956) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 846776247694688404) (lf 9298113863140357341214) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12618104422856248672278) (lf 16845471756) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 112434676557187077582389300) (lf 13288128568) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10671546511) (lf 954858789453594670) (lf 10671546511) (lf 10671546511)) (node (lf 9224227824150015983770) (lf 7895990184446622285868) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942181) (lf 1269816) (lf 942181) (lf 942181)) (lf 1007731))) (node (node (node (lf 13221798021) (lf 3227941) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402149) (lf 16644595832) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466154191170060422) (lf 8265042163909842763828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404841) (lf 1153003977374351372) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 17043571204107) (lf 3473755) (lf 17043571204107) (lf 17043571204107)) (node (lf 16174817455) (lf 136349106503696) (lf 16174817455) (lf 16174817455)) (node (lf 1712329) (lf 136352864600136) (lf 1712329) (lf 1712329)) (node (lf 1974385) (lf 108861718052886) (lf 1974385) (lf 1974385))) (node (node (lf 12147925125) (lf 1134986279256350736) (lf 12147925125) (lf 12147925125)) (node (lf 135801968418983) (lf 6641602578033813061672) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007711) (lf 140754333843470) (lf 1007711) (lf 1007711)) (node (lf 139104664461525) (lf 1153035866970128452) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 319523) (lf 1008905283517022260) (lf 319523) (lf 319523)) (node (lf 16980091061) (lf 7379562415175108132908) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 1130538759554515012) (lf 1925315) (lf 1925315)) (lf 9445872513899808129212))) (node (node (node (lf 13355786375) (lf 3391789) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 6641602564839673528336) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 7379562420672666271798) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855486620552901755048) (lf 82472901722126) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10671480967) (lf 3211625) (lf 10671480967) (lf 10671480967)) (node (lf 1080969475363504272) (lf 7895990176750040891422) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 132506252353737) (lf 136354475212896) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347177) (lf 1153012775078117412) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429642899) (lf 13087522846) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542185) (lf 8855247895680004816936) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369941) (lf 1130537656955863062) (lf 8389369941) (lf 8389369941)) (node (lf 13798705064517816729654) (lf 1153049061244076102) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 95119098552453) (lf 13087719478) (lf 95119098552453) (lf 95119098552453)) (node (lf 864796144030826654) (lf 117659287601196) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906709733) (lf 15570526312) (lf 15906709733) (lf 15906709733)) (lf 9482761497348356702400))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 963875879145463872) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028284) (lf 131952938975276) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 16846274670) (lf 15906676933) (lf 15906676933))) (node (node (lf 13355901063) (lf 3457327) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 9150359758868735950864) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 105565330604086) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742795) (lf 891790796243009550) (lf 7315742795) (lf 7315742795))) (node (node (lf 9346855575561) (lf 3178861) (lf 9346855575561) (lf 9346855575561)) (node (lf 7717969971) (lf 7084360459103108497438) (lf 7717969971) (lf 7717969971)) (node (lf 16309199059) (lf 698134917183275016) (lf 16309199059) (lf 16309199059)) (node (lf 141303419314385) (lf 140748494667812) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14429642887) (lf 864783498371137576) (lf 14429642887) (lf 14429642887)) (node (lf 11511308769138242404404) (lf 8855256902879259574312) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 16980386013) (lf 1130494776941264932) (lf 16980386013) (lf 16980386013)) (node (lf 136905775308983) (lf 129756331606096) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1597575) (lf 3326217) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 1135017070347386952) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940559313576148996) (lf 9298023799943902789678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 1152999579059339272) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490004101) (lf 3375425) (lf 13490004101) (lf 13490004101)) (node (lf 1433647) (lf 7084369458605781860368) (lf 1433647) (lf 1433647)) (node (lf 15906611397) (lf 7896161332227578953792) (lf 15906611397) (lf 15906611397)) (node (lf 132507057873069) (lf 90169885884436) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731940489) (lf 3342709) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864357) (lf 105563719991326) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 1130538755527983112) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 140748628885542) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 864785690750451747) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 123156577386536) (lf 2056381) (lf 2056381)) (node (lf 193520556818524) (lf 16845684774) (lf 193520556818524) (lf 193520556818524)) (node (lf 1693419988264484920) (lf 17181868148) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 4630683653) (lf 3440925) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 15033720928) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736542807803314182) (lf 138550143057966) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642281) (lf 107761266884616) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3020038157) (lf 3293515) (lf 3020038157) (lf 3020038157)) (node (lf 16040452239) (lf 8855391997673941401616) (lf 16040452239) (lf 16040452239)) (node (lf 130856783577286) (lf 9298276011418640646208) (lf 130856783577286) (lf 130856783577286)) (node (lf 62129856897071) (lf 17181081620) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7748434236364146507923) (lf 116559171977283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675319459988) (lf 117658348077086) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804116066455) (lf 140747891376140) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641320661) (lf 1071971067906097208) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1302673) (lf 1080971124630487086) (lf 1302673) (lf 1302673)) (node (lf 8389140541) (lf 8855247897879028072492) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 138005219033144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14020088513050675347516))) (node (node (node (lf 2617319431) (lf 3211559) (lf 2617319431) (lf 2617319431)) (node (lf 15637749925) (lf 6420178585559972954128) (lf 15637749925) (lf 15637749925)) (node (lf 57729796874311) (lf 9150539922645040398388) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789388489) (lf 107761535320076) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961376916589078724614) (lf 3440993) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12953428113) (lf 92369580261406) (lf 12953428113) (lf 12953428113)) (node (lf 16174948553) (lf 123159530176596) (lf 16174948553) (lf 16174948553)) (node (lf 1657386792662171752) (lf 1153030366324899862) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1237015) (lf 13087408144) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 94569274638376) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810587) (lf 16845537300) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513076) (lf 135253084520516) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1400995) (lf 12080144436) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 105564659515436) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 1130533262130511942) (lf 1876069) (lf 1876069)) (lf 141304224686305)))) (node (node (node (node (lf 286727) (lf 3326211) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 1080969474624847936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581245) (lf 8264952088618760306734) (lf 1581245) (lf 1581245)) (node (lf 15369543845) (lf 2097307) (lf 15369543845) (lf 15369543845))) (node (node (lf 40133315338247) (lf 3359031) (lf 40133315338247) (lf 40133315338247)) (node (lf 11068532865973856059404) (lf 6715398548333900709904) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249747652) (lf 116560447045686) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 107761669537806) (lf 1941613) (lf 1941613))) (node (node (lf 1224988445433233416) (lf 3342701) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16308936883) (lf 9150395795362336374814) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 747682759421771784) (lf 16309182611) (lf 16309182611)) (node (lf 9445818464107210014928) (lf 1153030367264423972) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118209782145171) (lf 1008913530189774888) (lf 118209782145171) (lf 118209782145171)) (node (lf 499763) (lf 9298023796645367906344) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 16845668388) (lf 1826911) (lf 1826911)) (node (lf 1117028513516142774) (lf 8781695128555888640080) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 1008922875703066708) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369576645) (lf 109962840309806) (lf 15369576645) (lf 15369576645)) (node (lf 16577847527) (lf 82472499068936) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379454313395251101828) (lf 3506497) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11142112669538808283150) (lf 9297978747454954586128) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 129756332327052) (lf 9298113881832055013440) (lf 129756332327052) (lf 129756332327052)) (node (lf 139104396091621) (lf 9932570644) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1187977) (lf 3424633) (lf 1187977) (lf 1187977)) (node (lf 93091568025198314593337364) (lf 9150485867354883948574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 698139315498287116) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867093) (lf 114360350015526) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 156136825651212) (lf 1008900885470511148) (lf 156136825651212) (lf 156136825651212)) (node (lf 2056383) (lf 136350717116456) (lf 2056383) (lf 2056383)) (node (lf 15101321425) (lf 1130534359494672422) (lf 15101321425) (lf 15101321425)) (lf 141303956300009))) (node (node (node (lf 11074084997) (lf 3359007) (lf 11074084997) (lf 11074084997)) (node (lf 57727112224777) (lf 1135039060579942512) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 7379562419573154644020) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820840) (lf 114358336749576) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9731940491) (lf 3490133) (lf 9731940491) (lf 9731940491)) (node (lf 11745468585) (lf 117657408552976) (lf 11745468585) (lf 11745468585)) (node (lf 130856783495310) (lf 116561655005256) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507192090799) (lf 7674593214670058078230) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3556941829) (lf 864780748316999696) (lf 3556941829) (lf 3556941829)) (node (lf 31339772698647) (lf 123155906297886) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 882790748645785614) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 134706483601589) (lf 16509747256) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15101075615) (lf 11678277678) (lf 15101075615) (lf 15101075615)) (node (lf 499757) (lf 7379517379178834346028) (lf 499757) (lf 499757)) (node (lf 1876163) (lf 1130517868833275972) (lf 1876163) (lf 1876163)) (lf 141304224719085))) (node (node (node (lf 4764852231) (lf 3326247) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 7822131135164449013776) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 9150593965840568942644) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 127552744914956) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731956875) (lf 3539297) (lf 9731956875) (lf 9731956875)) (node (lf 16174817449) (lf 7822194193255813709854) (lf 16174817449) (lf 16174817449)) (node (lf 16174948497) (lf 123159664394326) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107241) (lf 129752439291926) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447049751) (lf 819744752982736926) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 8264925063722461151272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 140754333892628) (lf 2056403) (lf 2056403)) (node (lf 9298276040562678857908) (lf 1153035867104346182) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 29140078338053) (lf 954863187500105782) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228243487) (lf 109962706092076) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 13959913552) (lf 7047258149) (lf 7047258149)) (lf 141303956250817)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 56628003282983) (lf 1135012667535654947) (lf 56628003282983) (lf 56628003282983)) (node (lf 581699) (lf 7822239238048180518958) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 140754334580840) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205152082650513412) (lf 3277113) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12684992677) (lf 95667175669776) (lf 12684992677) (lf 12684992677)) (node (lf 1044949476249731208) (lf 9298167919530025418806) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727060930661) (lf 9076689875064563744782) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 79724190736521) (lf 3342703) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 9150404802561591132190) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544308438262509879364) (lf 1130512367248523272) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 111830139851395719213236274) (lf 127554355527716) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7896026205551422750854) (lf 11275624488) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516139) (lf 9298059825442386935848) (lf 516139) (lf 516139)) (node (lf 15101321431) (lf 140748495216676) (lf 15101321431) (lf 15101321431)) (node (lf 1112522164304265398) (lf 129757942218856) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 872488965) (lf 3358995) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 14228414548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369674949) (lf 117659421818926) (lf 15369674949) (lf 15369674949)) (node (lf 16577781927) (lf 1153011673687425032) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3293509) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 8855301925681393827856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040730823) (lf 117660629778496) (lf 16040730823) (lf 16040730823)) (node (lf 139104396091565) (lf 108861583835156) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 8265096195010743402526) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 85221546852364) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329300533) (lf 17181229094) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1288081172555022350) (lf 11543273516) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1400987) (lf 7084333445201925619756) (lf 1400987) (lf 1400987)) (node (lf 17248821457) (lf 140754334040102) (lf 17248821457) (lf 17248821457)) (lf 140754200477928))) (node (node (node (lf 13221601413) (lf 3522847) (lf 13221601413) (lf 13221601413)) (node (lf 10920940896786378424328) (lf 1135043456478969976) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 15503909063) (lf 9150449850652492824628) (lf 15503909063) (lf 15503909063)) (node (lf 108807751488355205353373736) (lf 135249057988616) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11610988677) (lf 3539287) (lf 11610988677) (lf 11610988677)) (node (lf 12953444521) (lf 9298239956233342550032) (lf 12953444521) (lf 12953444521)) (node (lf 62127843385361) (lf 9298167929425630068808) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943791) (lf 7305793441184017317910) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925139) (lf 1008913528579162128) (lf 12147925139) (lf 12147925139)) (node (lf 93694038668630720082395158) (lf 9298275992726942973982) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761939) (lf 16845488142) (lf 761939) (lf 761939)) (node (lf 136905641205973) (lf 108864805060676) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 123158188507280) (lf 864790095440904244) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953559213) (lf 9150404810258172526636) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 1130533261996294212) (lf 1892547) (lf 1892547)) (lf 9445872513900345131228))) (node (node (node (lf 9597689991) (lf 3309867) (lf 9597689991) (lf 9597689991)) (node (lf 11745468587) (lf 6641584550441164013584) (lf 11745468587) (lf 11745468587)) (node (lf 12101424440460528091144) (lf 9298276004821570879540) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 136904835670185) (lf 6124994650483552600078) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10671480971) (lf 3309923) (lf 10671480971) (lf 10671480971)) (node (lf 1080969475363537064) (lf 9150359766565317345310) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 16175079633) (lf 9150666047623862812768) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363537) (lf 7231871364596804927524) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10256777044239291965446) (lf 10603487262) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35737953558569) (lf 7084360464600666636328) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321749) (lf 1130512368188047382) (lf 6510321749) (lf 6510321749)) (node (lf 13798705064518622167094) (lf 135253218738246) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 88255274414891845003001860) (lf 12214255651) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 8265105209906579554348) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 1130537660848177232) (lf 7852564549) (lf 7852564549)) (lf 1157563659344150720)))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 1597573) (lf 1597573)) (node (lf 56628003266567) (lf 12886237248) (lf 56628003266567) (lf 56628003266567)) (node (lf 1630403) (lf 7822284274044454305838) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 1130538762775740532) (lf 7449927751) (lf 7449927751))) (node (node (lf 11342520455) (lf 3473723) (lf 11342520455) (lf 11342520455)) (node (lf 15906349229) (lf 8855247882485865283600) (lf 15906349229) (lf 15906349229)) (node (lf 14027366541) (lf 138550679928886) (lf 14027366541) (lf 14027366541)) (node (lf 13429734148749317144620) (lf 135249460641806) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 114908697059465) (lf 3539313) (lf 114908697059465) (lf 114908697059465)) (node (lf 29140480991253) (lf 8265006123018195828766) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319301) (lf 1044920334828765192) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 1153055656032239652) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220745) (lf 783720904101576748) (lf 1220745) (lf 1220745)) (node (lf 1564861) (lf 116559507521576) (lf 1564861) (lf 1564861)) (node (lf 1826975) (lf 1130511269750145062) (lf 1826975) (lf 1826975)) (node (lf 66528440295481) (lf 17181769832) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1409392645) (lf 3277079) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 14362001475) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 1153012773199069192) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 3342663) (lf 1155085) (lf 1155085)) (node (lf 11745419407) (lf 7822320286348798918672) (lf 11745419407) (lf 11745419407)) (node (lf 16040730767) (lf 123158187999296) (lf 16040730767) (lf 16040730767)) (node (lf 15906676909) (lf 8560226080294565445652) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675319574692) (lf 116558836432926) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804116164807) (lf 1130533258238197772) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187077582258228) (lf 1071965570347876408) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14966579351) (lf 954870335063883822) (lf 14966579351) (lf 14966579351)) (node (lf 1548349) (lf 8264925065921484406828) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 2056248) (lf 827459) (lf 827459)) (lf 2072827))) (node (node (node (lf 7231862348606289805445) (lf 3260709) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11342766217) (lf 16912769148) (lf 11342766217) (lf 11342766217)) (node (lf 1646665) (lf 8855337974269622157364) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 1153011673955860492) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 17043571204103) (lf 3539291) (lf 17043571204103) (lf 17043571204103)) (node (lf 16174669969) (lf 138548129792016) (lf 16174669969) (lf 16174669969)) (node (lf 1843409) (lf 138551887888456) (lf 1843409) (lf 1843409)) (node (lf 62129856946281) (lf 8560181045397803286550) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295408773) (lf 1134996725959720976) (lf 14295408773) (lf 14295408773)) (node (lf 105015642742935) (lf 6715389554328785485864) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844770111562) (lf 698140415546802196) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104664461493) (lf 127556503011396) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 352291) (lf 1008913530995081268) (lf 352291) (lf 352291)) (node (lf 16980091053) (lf 7896071249239915102252) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 140754334285892) (lf 1925283) (lf 1925283)) (lf 9335178535360133824700))) (node (node (node (lf 10134610055) (lf 3457325) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 6715389541134645952528) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 8265006136212335362102) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150634525732254580904) (lf 7305649321597894688782) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11745222791) (lf 3228009) (lf 11745222791) (lf 11745222791)) (node (lf 1080969475229286544) (lf 8264925058224903012382) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 1728595) (lf 138553498501216) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 936838887815708708) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671546503) (lf 774711505823563816) (lf 10671546503) (lf 10671546503)) (node (lf 66524816023605) (lf 9150395800859894513704) (lf 66524816023605) (lf 66524816023605)) (node (lf 761941) (lf 1130538756467507222) (lf 761941) (lf 761941)) (node (lf 136905775538391) (lf 1153051260267364422) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 125905692598437) (lf 900825483422728227) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 16846225512) (lf 16443580645) (lf 16443580645)) (lf 3162371))))) (node (node (node (node (node (lf 548869) (lf 3260675) (lf 548869) (lf 548869)) (node (lf 6641602578041397330052) (lf 1008911880586788928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223028280) (lf 9298276000423524368428) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676901) (lf 16375570548) (lf 15906676901) (lf 15906676901))) (node (node (lf 13356032135) (lf 3277107) (lf 13356032135) (lf 13356032135)) (node (lf 11068316684945203691532) (lf 9297933711458680799248) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455598217) (lf 8265042165009354391606) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 9529917454) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361898509) (lf 3195245) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031301390908245950482) (lf 7379508364282998194206) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14295916691) (lf 698136016694919176) (lf 14295916691) (lf 14295916691)) (node (lf 17248952553) (lf 107763145932836) (lf 17248952553) (lf 17248952553))) (node (node (lf 14429905047) (lf 954855490918711336) (lf 14429905047) (lf 14429905047)) (node (lf 11511308765289750364200) (lf 9150404808059149271080) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1810645) (lf 90170355810340) (lf 1810645) (lf 1810645)) (node (lf 135805995245751) (lf 134154378182736) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1204363) (lf 3178765) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 13422362691) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 105564793733166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 81372987424776) (lf 16577798375) (lf 16577798375))) (node (node (lf 11342585993) (lf 3408193) (lf 11342585993) (lf 11342585993)) (node (lf 25841409253391) (lf 7822239221555506102288) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906414733) (lf 8265096213702441074752) (lf 15906414733) (lf 15906414733)) (node (lf 16980484331) (lf 1153011674492731412) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731940489) (lf 3211639) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864341) (lf 7822320294045380313118) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364932) (lf 140747891343368) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528306159701) (lf 107763280150566) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 156134677839884) (lf 864785697394393132) (lf 156134677839884) (lf 156134677839884)) (node (lf 1564851) (lf 9298239969427482083368) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348688) (lf 1044926383417786406) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988130267192) (lf 17181884534) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 4630814725) (lf 3473693) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 15033172035) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 7379517383576880857140) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 1153029265873731592) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3020005381) (lf 3244369) (lf 3020005381) (lf 3020005381)) (node (lf 96218744414351) (lf 9150539902853831098384) (lf 96218744414351) (lf 96218744414351)) (node (lf 122059750949006) (lf 136352327729216) (lf 122059750949006) (lf 122059750949006)) (node (lf 13503521126143666995246) (lf 7305649325995941199894) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1220629) (lf 774698303698001936) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 8855446048566051340318) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 140754333827084) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641320629) (lf 140751447654456) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1581215) (lf 1135002774548742190) (lf 1581215) (lf 1581215)) (node (lf 4094074925) (lf 9297969755648862617644) (lf 4094074925) (lf 4094074925)) (node (lf 1892581) (lf 17181139000) (lf 1892581) (lf 1892581)) (lf 14020088513050675216444))) (node (node (node (lf 4764803079) (lf 3227943) (lf 4764803079) (lf 4764803079)) (node (lf 128104447385737) (lf 6641539514444890226704) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 116560312827956) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388457) (lf 108861046964236) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961448974183116652550) (lf 3473761) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174817453) (lf 6641602572536254922782) (lf 16174817453) (lf 16174817453)) (node (lf 14027399313) (lf 131955623329876) (lf 14027399313) (lf 14027399313)) (node (lf 1657386792662171728) (lf 114359276273686) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 30238650327059) (lf 756694358199435294) (lf 30238650327059) (lf 30238650327059)) (node (lf 1107989974220161174) (lf 6715398561528040243240) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827027) (lf 1130537656821645332) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618382004) (lf 17181474884) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1466531) (lf 13087703092) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 7896107278036934131756) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 1130534361642156102) (lf 7315726437) (lf 7315726437)) (lf 141304224686273)))) (node (node (node (node (lf 548871) (lf 3350935) (lf 548871) (lf 548871)) (node (lf 8412526040113556504708) (lf 1080971125838446656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 2105537) (lf 9297969756748374245422) (lf 2105537) (lf 2105537)) (node (lf 9003074085041038983332) (lf 2097275) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 40133315338245) (lf 3424567) (lf 40133315338245) (lf 40133315338245)) (node (lf 11068532865973856010252) (lf 7822203192758487072784) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 936859236700815496) (lf 117659958689846) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727060930667) (lf 108861181181966) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1225023080250851340) (lf 3211631) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12282388627) (lf 9297969747952281223198) (lf 12282388627) (lf 12282388627)) (node (lf 8929188018558074372242) (lf 1130494775062216712) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 114360215797796) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488007) (lf 1080956277062172707) (lf 100615985488007) (lf 100615985488007)) (node (lf 499755) (lf 105564391079976) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 1044925283906158628) (lf 6510338135) (lf 6510338135)) (node (lf 1117028513516011702) (lf 1153049061915164752) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 1597587) (lf 3408145) (lf 1597587) (lf 1597587)) (node (lf 127005338427527) (lf 1008922877850550356) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490495621) (lf 8265096203806836424750) (lf 13490495621) (lf 13490495621)) (node (lf 16040911047) (lf 6125057697579801018376) (lf 16040911047) (lf 16040911047))) (node (node (lf 1138699) (lf 3522881) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852390) (lf 100065222246416) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 129757137731724) (lf 116561118134336) (lf 129757137731724) (lf 129757137731724)) (node (lf 16175177957) (lf 140747420925972) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940553) (lf 3449251) (lf 14026940553) (lf 14026940553)) (node (lf 99517816152213) (lf 9298059819944828796958) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653250196) (lf 1130484879725854732) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727597867061) (lf 1153035864956862502) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1279072875734794252) (lf 1135001672419213347) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1466539) (lf 138549740404776) (lf 1466539) (lf 1466539)) (node (lf 17248821471) (lf 1130537658029604902) (lf 17248821471) (lf 17248821471)) (lf 141303956283625))) (node (node (node (lf 13221568645) (lf 3408159) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 16107462768) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512007) (lf 7822284277342989189172) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 1153035862943596552) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11610988683) (lf 3539285) (lf 11610988683) (lf 11610988683)) (node (lf 12953444525) (lf 9150593946049359642640) (lf 12953444525) (lf 12953444525)) (node (lf 1712209) (lf 117661166649416) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 91269531746326) (lf 16175194343) (lf 16175194343))) (node (node (lf 5704425477) (lf 900827137522073616) (lf 5704425477) (lf 5704425477)) (node (lf 65424767508519) (lf 9150666011339979096094) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553853078) (lf 1130511268139532302) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104933028069) (lf 2097208) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1581201) (lf 11677491246) (lf 1581201) (lf 1581201)) (node (lf 8389107757) (lf 7896026213243641315372) (lf 8389107757) (lf 8389107757)) (node (lf 1876131) (lf 13154607172) (lf 1876131) (lf 1876131)) (lf 141304224653501))) (node (node (node (lf 2617434119) (lf 3457321) (lf 2617434119) (lf 2617434119)) (node (lf 3154485291) (lf 9150296708473952649232) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 9298167918430513791028) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 17181016076) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9731956871) (lf 3162467) (lf 9731956871) (lf 9731956871)) (node (lf 16174620817) (lf 7895981169550786134046) (lf 16174620817) (lf 16174620817)) (node (lf 15101206729) (lf 131955757547606) (lf 15101206729) (lf 15101206729)) (node (lf 141303419363561) (lf 134150485868566) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10256632915856606773254) (lf 954852741804097566) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737953558581) (lf 9297942731852075089960) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 738675561106538518) (lf 1728667) (lf 1728667)) (node (lf 2023543) (lf 127556637229126) (lf 2023543) (lf 2023543))) (node (node (lf 88253503491431971867082756) (lf 954870335600754742) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575607) (lf 8265096202707324796972) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 13959651408) (lf 7852630117) (lf 7852630117)) (lf 141303956119745)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 30239321546759) (lf 1135012670153392192) (lf 30239321546759) (lf 30239321546759)) (node (lf 614467) (lf 8264961095818015064110) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1130537662727225452) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205152083120300038) (lf 3309881) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11611185293) (lf 7379508356586416799760) (lf 11611185293) (lf 11611185293)) (node (lf 1486246156182241290) (lf 123157516910646) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 62129722662957) (lf 114358739402766) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9731956877) (lf 3408241) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 100066161770526) (lf 1482805) (lf 1482805)) (node (lf 12544200348022960848916) (lf 936833943771676680) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577896691) (lf 135250937036836) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237141) (lf 11274838056) (lf 1237141) (lf 1237141)) (node (lf 1007679) (lf 109962437656616) (lf 1007679) (lf 1007679)) (node (lf 1843423) (lf 140754334023716) (lf 1843423) (lf 1843423)) (node (lf 2039929) (lf 130857453863016) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1409359877) (lf 3178773) (lf 1409359877) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 14227767363) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14295801989) (lf 8855446057362144362542) (lf 14295801989) (lf 14295801989)) (node (lf 15503777959) (lf 747672308692598792) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 3162439) (lf 11476770955) (lf 11476770955)) (node (lf 11745452199) (lf 9150449830861283524624) (lf 11745452199) (lf 11745452199)) (node (lf 14027382927) (lf 8855446067257749012544) (lf 14027382927) (lf 14027382927)) (node (lf 16175177901) (lf 8781541973183208931348) (lf 16175177901) (lf 16175177901))) (node (node (lf 10109185075051545919507) (lf 3375485) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 134702859460757) (lf 8855392005370522796062) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104422856248672326) (lf 936833944040112140) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329169461) (lf 1153049059096592422) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1288081174635470870) (lf 13087637548) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 2056363) (lf 7379481350381815316524) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942032) (lf 138001997414456) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 140754200461544))) (node (node (node (lf 11074183301) (lf 3178789) (lf 11074183301) (lf 11074183301)) (node (lf 11342766245) (lf 16644333688) (lf 11342766245) (lf 11342766245)) (node (lf 14430036103) (lf 9298023803242437673012) (lf 14430036103) (lf 14430036103)) (node (lf 136905372803303) (lf 17180983304) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 774698310208405636) (lf 3359067) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745435793) (lf 131951059927056) (lf 11745435793) (lf 11745435793)) (node (lf 62128917192721) (lf 123158724870216) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911023) (lf 107762206408726) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408787) (lf 1080971122617221136) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855654) (lf 136350046027806) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1007709) (lf 1130533258372415502) (lf 1007709) (lf 1007709)) (node (lf 136905641205941) (lf 1153030369411907652) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1335331) (lf 954862087988478004) (lf 1335331) (lf 1335331)) (node (lf 16980123837) (lf 9297978762848117375020) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 1130534361507938372) (lf 1892515) (lf 1892515)) (lf 9445872513900345131196))) (node (node (node (lf 10134560903) (lf 3326251) (lf 10134560903) (lf 10134560903)) (node (lf 11611234443) (lf 9297915697060171284496) (lf 11611234443) (lf 11611234443)) (node (lf 12101532530700077006856) (lf 136351522422836) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9150666052579048063176) (lf 7305586271203111387150) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11745222795) (lf 3342691) (lf 11745222795) (lf 11745222795)) (node (lf 1080959579624636560) (lf 9297933719155262193694) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 15101206673) (lf 131956428636256) (lf 15101206673) (lf 15101206673)) (node (lf 17248952559) (lf 7305658340891777351716) (lf 17248952559) (lf 17248952559))) (node (node (lf 10671546515) (lf 10940039198) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023607) (lf 7379508369780556333096) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389402717) (lf 16845553686) (lf 8389402717) (lf 8389402717)) (node (lf 13798705064518622036022) (lf 17181491270) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 88255274414894044026257412) (lf 12215148598) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 9150548925446248644652) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 140751448268880) (lf 7852564517) (lf 7852564517)) (lf 1157563658807279808)))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 12885450816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 8265006131814288850990) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 140753864188020) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490004103) (lf 3506491) (lf 13490004103) (lf 13490004103)) (node (lf 15906218125) (lf 9150395787665754980368) (lf 15906218125) (lf 15906218125)) (node (lf 15906611409) (lf 7822320312737077985344) (lf 15906611409) (lf 15906611409)) (node (lf 13429788191944845590572) (lf 17181032462) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1187983) (lf 3506547) (lf 1187983) (lf 1187983)) (node (lf 64324987412517) (lf 8855301933377975222302) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 1130531058946473992) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 11140530214) (lf 16577880243) (lf 16577880243))) (node (node (lf 10067542152) (lf 810742494416699427) (lf 10067542152) (lf 10067542152)) (node (lf 1548467) (lf 8855446054063609479208) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 1130512369261789222) (lf 1843297) (lf 1843297)) (node (lf 66528306077753) (lf 17181802604) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2483134469) (lf 3326231) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 14362894422) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630687899719) (lf 131953073193006) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 936823494652919816) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140957195) (lf 3457353) (lf 1140957195) (lf 1140957195)) (node (lf 16040452263) (lf 9298059812248247402512) (lf 16040452263) (lf 16040452263)) (node (lf 14966907023) (lf 9150666030031676768320) (lf 14966907023) (lf 14966907023)) (node (lf 16980484269) (lf 8781587009179482718228) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675319574676) (lf 8855401012569777553438) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 118211661586583) (lf 1130537656284774412) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434528969722038816768052) (lf 140750776483896) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12819095695) (lf 1008901984982138926) (lf 12819095695) (lf 12819095695)) (node (lf 4362575925) (lf 95669054717996) (lf 4362575925) (lf 4362575925)) (node (lf 942183) (lf 127553751547960) (lf 942183) (lf 942183)) (lf 2056435))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (node (lf 15637749927) (lf 16912449603) (lf 15637749927) (lf 15637749927)) (node (lf 44535120453701) (lf 9298059832039456702516) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915945) (lf 1153012773467504652) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 25840603766799) (lf 3318163) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953428137) (lf 6346436652957855711262) (lf 12953428137) (lf 12953428137)) (node (lf 1974481) (lf 117661971955796) (lf 1974481) (lf 1974481)) (node (lf 62129856946257) (lf 8707754997987748134934) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295670933) (lf 9663963152) (lf 14295670933) (lf 14295670933)) (node (lf 135802505322663) (lf 7895981175048344272936) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 1130493676355878932) (lf 1827037) (lf 1827037)) (node (lf 139104664330421) (lf 129755526299716) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 417827) (lf 1116991674574110772) (lf 417827) (lf 417827)) (node (lf 1135012671898681516) (lf 8265006130714777223212) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990851) (lf 13288824902) (lf 1990851) (lf 1990851)) (lf 141304224751857))) (node (node (node (lf 11208351879) (lf 3506477) (lf 11208351879) (lf 11208351879)) (node (lf 15771984011) (lf 7084324422609508073488) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035271) (lf 8855301946572114755638) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052579047833768) (lf 747675607227482126) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11745353871) (lf 3260777) (lf 11745353871) (lf 11745353871)) (node (lf 1466419) (lf 9150368773764572102686) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 136355548954736) (lf 5839167571) (lf 5839167571)) (node (lf 16175177961) (lf 11006312484) (lf 16175177961) (lf 16175177961))) (node (node (lf 12282224791) (lf 783718705078321192) (lf 12282224791) (lf 12282224791)) (node (lf 66524279119913) (lf 7084369471799921393704) (lf 66524279119913) (lf 66524279119913)) (node (lf 1024093) (lf 140747891458070) (lf 1024093) (lf 1024093)) (node (lf 136905775538359) (lf 9076870049835984470086) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 99517145063557) (lf 900827140743299136) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 9298167914032467279916) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 15838961772) (lf 15638241477) (lf 15638241477)) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 8412526040113757855906) (lf 1008913531800387648) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223011896) (lf 136350985551916) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443547845) (lf 16846323828) (lf 16443547845) (lf 16443547845))) (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 11068532865973856059428) (lf 94567664025616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595131529) (lf 109963377180726) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 140747018272782) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 3244397) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282405043) (lf 7822230222052832739358) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 1130485978969063432) (lf 16309215443) (lf 16309215443)) (node (lf 16175145169) (lf 108862657576996) (lf 16175145169) (lf 16175145169))) (node (node (lf 100615985488019) (lf 1008898681950502947) (lf 100615985488019) (lf 100615985488019)) (node (lf 11511308769138242388008) (lf 100066832859176) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 16980353237) (lf 137999715598372) (lf 16980353237) (lf 16980353237)) (node (lf 135805189939383) (lf 135253889826896) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1335435) (lf 3162383) (lf 1335435) (lf 1335435)) (node (lf 127005875314855) (lf 13423370312) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940565910645915652) (lf 7822320302841473335342) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 6124994647185017716744) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490069641) (lf 3440961) (lf 13490069641) (lf 13490069641)) (node (lf 61026049810471) (lf 8855256889685120040976) (lf 61026049810471) (lf 61026049810471)) (node (lf 129757137731780) (lf 8855392024062220468288) (lf 129757137731780) (lf 129757137731780)) (node (lf 139104127639725) (lf 747678905762365460) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697043081) (lf 3252619) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987297813) (lf 7896107270340352737310) (lf 64324987297813) (lf 64324987297813)) (node (lf 990909030104334484) (lf 140754333794312) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727329415253) (lf 108862791794726) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 156136825323532) (lf 954857689941966892) (lf 156136825323532) (lf 156136825323532)) (node (lf 1564843) (lf 131952670539816) (lf 1564843) (lf 1564843)) (node (lf 193520556818512) (lf 1130531060959739942) (lf 193520556818512) (lf 193520556818512)) (node (lf 141303956300021) (lf 1153051262549065832) (lf 141303956300021) (lf 141303956300021)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 9463472261) (lf 9463472261)) (node (lf 31338833158153) (lf 15033983072) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504384708614) (lf 8264961099116549947444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500509225) (lf 108860778528776) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9887652990688889487364) (lf 3391829) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 9298113855443775946768) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855843971214) (lf 138551351017536) (lf 130855843971214) (lf 130855843971214)) (node (lf 1648378493627318318) (lf 90170020102166) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 3556941843) (lf 810737552788455440) (lf 3556941843) (lf 3556941843)) (node (lf 31339772796967) (lf 9150593953745941037086) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 747682759824424974) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664576213) (lf 15570108472) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1843359) (lf 1135014320159031342) (lf 1843359) (lf 1843359)) (node (lf 499765) (lf 98967589650476) (lf 499765) (lf 499765)) (node (lf 1925349) (lf 17181925432) (lf 1925349) (lf 1925349)) (lf 14020088513050138345532))) (node (node (node (lf 1543626759) (lf 3260711) (lf 1543626759) (lf 1543626759)) (node (lf 15637749897) (lf 7084261372214724771856) (lf 15637749897) (lf 15637749897)) (node (lf 57729259986953) (lf 117659824472116) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 1153030365653811212) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961448981879765196810) (lf 3490145) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16174653585) (lf 6715389548831227346974) (lf 16174653585) (lf 16174653585)) (node (lf 16175079633) (lf 136353669906516) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792662138960) (lf 1153035863883120662) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 47830836371475) (lf 774708756708950046) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107986125593821334) (lf 7084333443002902364200) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056415) (lf 1130538756333289492) (lf 2056415) (lf 2056415)) (node (lf 9150688575524852891828) (lf 1153049061109858372) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1351717) (lf 864791188308672547) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 8265042159511796252716) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 1130538759688732742) (lf 7852597349) (lf 7852597349)) (lf 141304224555201)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1116998268757737507) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 98967723868206) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 2097403) (lf 1892455) (lf 1892455))) (node (node (lf 40134926016521) (lf 3178809) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611234469) (lf 7895990169053459496976) (lf 11611234469) (lf 11611234469)) (node (lf 1044945627757707400) (lf 8855446061760190873654) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722712109) (lf 8560181040999756775438) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1225023080250851336) (lf 3244399) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16308953267) (lf 98966650126366) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 85221278416904) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 8560226089090658467876) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532423) (lf 1080956277062393896) (lf 118208171532423) (lf 118208171532423)) (node (lf 1007677) (lf 8265042157312772997160) (lf 1007677) (lf 1007677)) (node (lf 6510338079) (lf 1130537657895387172) (lf 6510338079) (lf 6510338079)) (node (lf 9150697582724241866934) (lf 9076870055333542608976) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 1117009266760155220) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111478853765) (lf 9150539919346505515054) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 738665109437841416) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 3547567) (lf 1006739467) (lf 1006739467)) (node (lf 11142328842320922066958) (lf 7822284257551779889168) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 129757137633420) (lf 8855401031261475225664) (lf 129757137633420) (lf 129757137633420)) (node (lf 132507057823917) (lf 7305793440084505690132) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14026940553) (lf 3539321) (lf 14026940553) (lf 14026940553)) (node (lf 134702322573477) (lf 109961766567966) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 738675560435449868) (lf 1761367) (lf 1761367)) (node (lf 66528305913909) (lf 127554489745446) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1302559) (lf 1135001675037114412) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 6641611587432091074604) (lf 1466523) (lf 1466523)) (node (lf 15101305041) (lf 1130538757541249062) (lf 15101305041) (lf 15101305041)) (lf 140754200477940))) (node (node (node (lf 10000375941) (lf 3440927) (lf 10000375941) (lf 10000375941)) (node (lf 10920724715757726105608) (lf 16107044931) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 127008023060679) (lf 7896071253637961613364) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 127552476479496) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731940485) (lf 3359063) (lf 9731940485) (lf 9731940485)) (node (lf 11745468561) (lf 9298167898639304491024) (lf 11745468561) (lf 11745468561)) (node (lf 62128917192777) (lf 8855446071655795523656) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058031) (lf 891795194289520662) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5704687637) (lf 954852740864573456) (lf 5704687637) (lf 5704687637)) (node (lf 65424767508503) (lf 9298239963929923944478) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 936833944174329870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028053) (lf 140753058463800) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1843345) (lf 13087653934) (lf 1843345) (lf 1843345)) (node (lf 1024061) (lf 8264961094718503436332) (lf 1024061) (lf 1024061)) (node (lf 1925351) (lf 16845930564) (lf 1925351) (lf 1925351)) (lf 141304224522429))) (node (node (node (lf 4764917767) (lf 3162411) (lf 4764917767) (lf 4764917767)) (node (lf 7181033515) (lf 9297870661063897497616) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874249) (lf 123157382692916) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803241) (lf 1153051256375050252) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11745239183) (lf 3195235) (lf 11745239183) (lf 11745239183)) (node (lf 16174817425) (lf 8264916051025648255006) (lf 16174817425) (lf 16174817425)) (node (lf 16174948553) (lf 136353804124246) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 17181098006) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10256777044239291965458) (lf 1008913529518686238) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 31339772813353) (lf 95668786282536) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126021967398977690) (lf 1130494776001740822) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 66528440377399) (lf 130855172161606) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 88255274414894044227608610) (lf 963870381587324982) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575599) (lf 8855392013067104190508) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 16846028880) (lf 7315693637) (lf 7315693637)) (lf 1157563659344281824)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 30239724199943) (lf 1135014321366990912) (lf 30239724199943) (lf 30239724199943)) (node (lf 680003) (lf 8855256906177794457646) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 140754334613612) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205152083120300036) (lf 3359035) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 15906218149) (lf 7822230214356251344912) (lf 15906218149) (lf 15906218149)) (node (lf 14832771269) (lf 131953610063926) (lf 14832771269) (lf 14832771269)) (node (lf 68727060930605) (lf 127552879132686) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956873) (lf 3457393) (lf 9731956873) (lf 9731956873)) (node (lf 31339638579237) (lf 7822284265248361283614) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262509879316) (lf 10402988040) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662547) (lf 17181212708) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659209) (lf 13087604776) (lf 10134659209) (lf 10134659209)) (node (lf 417835) (lf 8265096200508301541416) (lf 417835) (lf 417835)) (node (lf 1827031) (lf 91269867438118) (lf 1827031) (lf 1827031)) (node (lf 66528440393833) (lf 134155988795496) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 14228676692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369543813) (lf 9150593962542034059310) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266164902) (lf 7305658325498614562824) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3260743) (lf 11476787339) (lf 11476787339)) (node (lf 11745452175) (lf 9298023783451228373008) (lf 11745452175) (lf 11745452175)) (node (lf 16040845521) (lf 9150593972437638709312) (lf 16040845521) (lf 16040845521)) (node (lf 16980484325) (lf 9002902902068126203924) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 9150539910550412492830) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617996332616565440534) (lf 10403020812) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 112434676557187077582389332) (lf 13153894456) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1288081174635470862) (lf 810743601377476654) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 2056347) (lf 7822203208151649861676) (lf 2056347) (lf 2056347)) (node (lf 843877) (lf 138002668585016) (lf 843877) (lf 843877)) (lf 1024123))) (node (node (node (lf 13221666949) (lf 3195173) (lf 13221666949) (lf 13221666949)) (node (lf 92919941079177) (lf 16643981379) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503777927) (lf 105565196386356) (lf 15503777927) (lf 15503777927)) (node (lf 132506789404873) (lf 1153049057083326472) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3391835) (lf 1171471) (lf 1171471)) (node (lf 16174669993) (lf 9298275985030361579536) (lf 16174669993) (lf 16174669993)) (node (lf 1513271053890756624) (lf 131954818023496) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1080995317913796782) (lf 7674737329858134196246) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136283283) (lf 1116971880478433296) (lf 117110136283283) (lf 117110136283283)) (node (lf 100617327796375) (lf 138549069316126) (lf 100617327796375) (lf 100617327796375)) (node (lf 778323) (lf 140747891392526) (lf 778323) (lf 778323)) (node (lf 136905641074869) (lf 114362363281476) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 303139) (lf 963869282075697204) (lf 303139) (lf 303139)) (node (lf 12685058221) (lf 100067101294636) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 1130537660042870852) (lf 1990891) (lf 1990891)) (lf 9445872513900345000124))) (node (node (node (lf 11208302727) (lf 3375405) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 92368640737296) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 138550545711156) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579048063144) (lf 7674521152677973508110) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 96217938911367) (lf 3178857) (lf 96217938911367) (lf 96217938911367)) (node (lf 1080969475363537040) (lf 94568603549726) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 16174948497) (lf 9298276029010826690656) (lf 16174948497) (lf 16174948497)) (node (lf 16175194321) (lf 8560036937906308562980) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282159251) (lf 10603749406) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 8264952085320225423400) (lf 66524279136297) (lf 66524279136297)) (node (lf 794717) (lf 1130531059885998102) (lf 794717) (lf 794717)) (node (lf 113038991888536552793096246) (lf 8781695123058330501190) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 99517413531813) (lf 12214362166) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 9298122878036193493036) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 140754334384208) (lf 6778560549) (lf 6778560549)) (lf 1157561459784024256)))) (node (node (node (node (lf 1204359) (lf 3260681) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 13087801408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 8855301942174068244526) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 140754334695542) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731907717) (lf 3522875) (lf 9731907717) (lf 9731907717)) (node (lf 130303739076749) (lf 9297969740255699828752) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832771213) (lf 9298059838636526469184) (lf 14832771213) (lf 14832771213)) (node (lf 139104396091627) (lf 1153049057485979662) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14026940559) (lf 3195253) (lf 14026940559) (lf 14026940559)) (node (lf 64324987412501) (lf 9150449838557864919070) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 1130533257969762312) (lf 134705007206597) (lf 134705007206597)) (node (lf 16309182643) (lf 1044926379994841126) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302683) (lf 810742501865848876) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 9150593959243499175976) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 1130517866820010022) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264583272) (lf 17181818990) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 1135030262339436640) (lf 57727112241189) (lf 57727112241189)) (node (lf 47833655336967) (lf 9298276001523035996206) (lf 47833655336967) (lf 47833655336967)) (node (lf 57731139051561) (lf 1044909887320424456) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 3020005387) (lf 3162443) (lf 3020005387) (lf 3020005387)) (node (lf 12819226767) (lf 109960827043856) (lf 12819226767) (lf 12819226767)) (node (lf 16040648847) (lf 9298239982621621616704) (lf 16040648847) (lf 16040648847)) (node (lf 9298240007368016167084) (lf 127553281785876) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 1098977826827436180) (lf 9150548917749667250206) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116164759) (lf 1107970729880502284) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434676557187076642734132) (lf 13959299128) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14966841503) (lf 1080959575597105187) (lf 14966841503) (lf 14966841503)) (node (lf 4362575917) (lf 7084360466799689891884) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 138004279394360) (lf 843843) (lf 843843)) (lf 2056427))) (node (node (node (lf 1006706695) (lf 3326245) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402121) (lf 16913031292) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 109963242962996) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608430249) (lf 9395699724) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 25840603750411) (lf 3375457) (lf 25840603750411) (lf 25840603750411)) (node (lf 11611218065) (lf 8264898036627138740254) (lf 11611218065) (lf 11611218065)) (node (lf 1712273) (lf 9150593983432754987092) (lf 1712273) (lf 1712273)) (node (lf 62129856913489) (lf 8781541974282720559126) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283269) (lf 10939924496) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 8264916056523206393896) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 747682760227078164) (lf 1810643) (lf 1810643)) (node (lf 134705544077493) (lf 130855037943876) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1351843) (lf 1135006073083625524) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 9150449846254446313516) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 16845946950) (lf 1990819) (lf 1990819)) (lf 141304224751841))) (node (node (node (lf 13355835527) (lf 3359023) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 7822194185559232315408) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 9150449851752004452406) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052578913616040) (lf 7305658328797149446158) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 6420178585566483398790) (lf 3309929) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 9297942726354516951070) (lf 3691421747) (lf 3691421747)) (node (lf 7718215763) (lf 138554572243056) (lf 7718215763) (lf 7718215763)) (node (lf 17248952557) (lf 1044925280483213348) (lf 17248952557) (lf 17248952557))) (node (node (lf 14429708439) (lf 810740302842593320) (lf 14429708439) (lf 14429708439)) (node (lf 66524816023593) (lf 7379517376979811090472) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305045) (lf 140754333909014) (lf 15101305045) (lf 15101305045)) (node (lf 136905775440087) (lf 1153055658313941062) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 125906229469349) (lf 954868685058244672) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047702584) (lf 123156845821996) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 16846258284) (lf 15638241445) (lf 15638241445)) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p33234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36006810900c635347954db78b0a12b26a6c00d20152f2e20d847d0c4e1162449c30706c507b6747856e80b70f0c201400d97960d5c1ad835f00b6003408480890116017c0ca817d1d2a18d40f0810100ba002c00082bb097e08cc07f825d04aa068c05b8db703da3e3c7888ebd1e863e2c403c6131cf107b66db8101001600046a686d903da3bec7a085eb0c22194447c880110ae030c0f841ed9b6e002c00088071d763c3c19083851122200442b80c303d9201e36c8db70c22194447e880711260e1475c83211e1936de79f8f810f363e1a6a6c00b000239dc77d8db71e8217ac1dc86110c9e102c47c82f7100209fc6a64e778016000475c8f0d1f020c842f5838503e6352e81688909797016c084805f00ba409c804405b8c6a017c02e84b500b62f2c6a590089a9b215c0f84d4b883601740c2845908ee3a2a5e5c05b0202017c02e8bcb06ae12d431a841b030a05f422c84e108ee35346a582b90816074a5e5c63500ba078411a82cb00b60404006808b0176017c043900d01862f2a02dc6350836017402d84d908b1016e05d805d00b60614804405b8892061402d4e759222224a006c34502120224045806100c6019402f805d001600040068e7b1cee3b5c73a8ed31d920aec0f08237045e183c319862904aa3b8476d8ec51d9e17ac3cd864f11f2200442b81f10506126476e4e77868a0184031805f00ba217c7658e772011217e030805f10bd39ee08480651dbe3da476f8e7b00c601947934e918832408a747c5af03a53a2620c81df00b200ba741c5010add39ee76f800d068a0224045810100ca017c02e800b0002078480b8237045e183c3198629206a3a247498e8f04aa39ec74185eb0f36193c47c880110ae07c41418e90a06b078402e82370c6606e407f84b9002a00940c985450a023d4c2e985c52047136421c50179dbe408a748c4991d213b7e1a2810900c6017c02e8edf20123cac1a290169dbf018c0848edf1e56402e031805f201540ce2c2856e9dbf042402f8edf204d20de4998836a0430f440e94edf80be02ec080800d0c6a0d1402e8087201a106c76f8458a01b078431a823505a60aec0ca841b09c211dc6a5900d02ea074a76fc1e10c6a08d4169817f09b6074a73cc5eb0642193c0f98e73a05a23e2459c8dd1165003673c8345001a04240328f690212018c02e90091e55003673c83450112022c030806300ca01748108e731d92078411b86330c5e18a47708edf1db600347674e73868a39e4810806100c6017c02e9009096a39ca810c08901160404031806500ba408481481b901fe009c25d8f6f20633ca4206902f8b66074a7b7c05d046e18cc3148f6d20563dba816c93310ad40ae79c8f73001b1e6c006502980ca017c746502180c6017c02e9017a012402e25a8e809cf3402c1a2810900c2018c032805f202e39dc810885f896a39e2406c80d10bd405e80b810900c6017c795902785763a5280bc1010176018c032805f202e016c8118e7f204e06e40e9502780c601942d98f28a047019402f82bb1d19016e0ca841f00c6017c043805d096a3a0420d81e1056a18d411a845904aa05e402d802f0173068c05c5017832a107c05d806300ca017c043805d2046067c07e8175204e405c2475027883e018c02f808700ba106c740900d83c20ad480680b904aa016c01750258202074a15cc2b9056a0ee2811c10109c2074a810ce7505763b2280bd0171cfd39de73b82bb1d95405e12e900d83c2405a805d00b021202240e280c32019407e2c084db0951403602f806103a2403280bc2350c5218d4247484ba02e212a806c2cd201a0b4c5af81b10aee163c40cc84b1032237c2d2500b8112402c1f383e10186403e8078c24a03b18cc11a501b926e203c80cc8e10b4d405e4a088dea02b05540ad802ea0170fa41f3900aa027161429350119ffa1692807cbe305962e32806c2cd05a62b72805d00b038a2c02805c1c505a62b8a804c1e10c6a08da006c611001920e64888838920f249c48350078e2a1d82802c7bb0fb122c649988b0a00718d411a500191be233e4a088ce9fff21044704879927221e27fecfbb11c1234640888d09ff722cc46e885c9ff316242574ff78ce6124a7fac889125a210a006c00d000217a4211864f116224cc47c4ff38e5a0f243e24ff18d0e1afa7f7c889125a24ea7f6c6250ce919fe2e2878a8cfb19f42e2867e9fd7205449e49178c561e2a409c813122d3f561e58fd49fcb0f1c7f2436b86d60eb41644fe983c607941dc4fe78f760f6c35e87da9f931edc7e44fe58f6e15f439687c49fc72294420c939108121be7e683fe8ffb1ff443782709fc32294443c939110d3f7e20e856e9fbb13f428b4fdb89fa14e27ecc0d304020a8248ac9150dd13f5e0a287230a513f562be86970f8d3f4e1838fd184e60f5c1dc4fcf8afa06a27e6cfbb11493f2e0fb82f89f9315f43e24fc78c0e10e27e2c8551f8724c44304fc181760432456c3ff102f205c45648ed8ffa23b42e148839232220a43fc94110fd04de09b802e9f7f14042944fbd83fa09a248ac9151f7724e449b4fb987ca100c7dbc1b71f6b228c7d9c94110953ec61f18faf8782100c0618fad915606ac40ac815108d3eae06181ab021a101e420893910591016203838908093ea62bb83c1035116a62c783e50369169e2d485510b4d) (ReplayFast.packedGroup 6 0x81e0ef82068413077c104422f83c208ba344c7bf0d111f5e3dd87d68fab1eec3ea47d38f761f4a22cc41b08b10c4e0f283128a1b107428641c1833e07023edc7bb0fb53f261e78fc886bf02041af50918c624242839c07d20e5402604290089fcf16247f350c1875a0e9c1b150bf805e174c11950bd82ea00ba767c7f70e9e1fd210fc61703b23b3c10f433186620ee285dc07703c2096c15d8232a173181c045854ca16f046407f50b58db61922859c59709913f4e17c8fd105f522761f98fd2908f211c1cc88e9113921ae450886aa0f3090c83c50b18c561e22857c687098540ee1fd83869253090c81d483d925220f280ec2430f360254767cecf0c9d0d7e0f0835f203942b6827864ca157165c2a450a98b36130a853c513214b2384463c939118d428e7f183fca1433a542b7813f0a19427e14e82faa13b0b2c06a509b8b36074a84cc13b0add425e2c487f4a04f415c3c445218a42409a212c411084942560ec821ea0f3076430b9078a1270f641dc50518c2a110a7bec0f5005d3b2e30a9050904f3b2c41348239efa208a837c54120dd12f625e856ea123106c041854308b120ee036883aa11f1614294477784ce422a30fc24100c6187c3cc8776a11b0fb41b2508b8de219e2499c3250f322182482c93312092186120834d10c20252844c931104d243e493890ea10f1b14489c86b1142244a44bc941112e0e62831c62720c542161eb8340a10716542da50818e2a1e2283fc3d9067141f61a59060a00707848014777812a1c3c3bb892910d514b63c183668a5714ac2af852ca0f71e0c2a54439883210e283cc34b043d41de15186c4812b076404a5075826605c2839c2bb03d941c62e985d5005d416e82d88b8a0c717f4831506f8a7615ba45ac5970add206e787881b116941b630d86c4a0d7186c221506984ba1bf433b506788f219e2494c8a1125123be49988ef0b8508d60f08234a0cb189c23c8f3b8bfa19ea148c04f025202d414880d4812f076403180958c3e3cea000c0950002025a831c4790ce91de6420884c8eeb1de42de8774a0c30764310821ea0bf0af40f6505d80ae0672480c90110d540ee1a5879d064a218481d481b9262206c049429985320a441dc505b91ba21a282cc62b122e415e2eb86d6a0ab179432750538c9e4146221904f9d7223da75ec6bf0bae1d82220c4130881153620d847b1d79152e2a585650a9941362808548a0971c5430385e0a08f411c0b84fc788323f1a001c06102e2000c04950498072024a480c8a11202192a823c343116d411630e85330889410e817806511fe024c410c8dd10410da6318807908b10d9e1b383a506d13a4e0eb8e92a0831d841858764a077076481d503f83b20d34121821f1d9e1942415c927105540f60ec8241043a3b6c049503b8c2e01b410f483b83b204cc1a5821f02e2219c1a1c9111075057e0fe815f067f0d0c1ce833ea073165c2248544a0070214801503782fe16642a45035a06231541e68bbea0630f0c1de83bf178908160ef805104091dae1f2858f1cf11d963b585c90ec921ee48c887a99571cb43978caaa05f1854327502b84da0ac2814c60b0419409e28e856ea04702cc06a50178e2a1d8a11bc3f507ee08da806c3f306c1402e2ef802e9f1f17147c5c5c70dad3df645089009eef180c7f841f183ae00f414181f09edf02cc07f47918f761fca3c6c78d0ba21e427a5c1e10c6608da44fc399115e227a446c92d11193d0e3c5878906be151a7a0c5030e41247e499891e9e7b078c13a802e9e770d3410f4f1180421782787c6210887104c2214f0985821b5a77dcfa10f3a3d2a490c91112413b8618383b89dbf1e647a34edd83c218bc2f04edb9f86206a76bc3a10add3b4e2ca84c4952f3b4c54f872b152d3b4e396872f158d215e42b893310393b3e7e188f69d9724c440d4d659b820c846b24ec58a2624ec464c92d11913af602684389d7717843de871b0add24de311867687ff0f8c1ff480f926e203c47085a292570f042004811902224aa3e1c3c30f85108e20884229d7324c445a4eb78ac612a25bfc34d16fd3ad60eb81f08f871edc3e14e958f7a3a52757c4110bd211a42114e958e2e15ba749c3210bd601040f94e8f83b201b41a5821d10c30e144308931111d39fe3ae87d69cf705fc2cc81c09cf3217c2d14e778b0a10a4254405b87c6016a3acc7590e8e17826a6c3c30aea1634468c5a510bf100c427c8e711d222aa403c5730b3d20063dd85870e9e1f6a3ffc5390fb3234442746198b121f6228fc509096a151a162c01110021ffa05bc5ff04b219e2006c5eb03e1002e0058061001a019476c400d801604240308ee510be002e0848065001a3da4006806300ca017c0058e7f020206e4818408b8a36147c2b740898b3a074a005c00d20520034044808b0202019402e81b9016e0b1415d80ff097612e401281a3032a064c1af835b06ae377c02e81ed00163dcc7b6879b1e7107b60f0862904ba08ca005c101001600041dc840b03da353473b8e790c323df47bb8f091d6a201c79d46199ee63de430c8f3c9cf3095414982f08c3318643d9800b000240ac78585eb0c9e23e4400885703e60c5419183211d6e3abc30387170a361d9a73bc40b205d3536383825d05f10b1600680890116019408082bb097607840c28f6f206902de05b82c501fd)) (q (ReplayFast.packedGroup 6 0x472e3a4875b0bc147262c68cb2a38f1ac425751c58aee46d28e1c577236a47067ff85a2a37f15dc8ded1b523773ffc2d24831906223aa425c1b7051b212c2d14289851a0e3414451b98b2e132a8dbc4dd099146d61e580c3035546ce2c78b22a3630fc43fb51af88d611a472b4f599eb239142378f66a35b03b422a84c6844b08941b35041a0820ce28d5c3bf22f546a631c87b0a34f180435f85d70ed14696304820ca347165c0bc8548a34301fc22c519f8d62129a8cecfbb1d91466e3198230a33315d445751978a12050a8cac1e906fa190c77f519388aa13128c8c3d52009463e03e822ea31b0c5c44b518b91120ca28c4c6050411452e0a2914aa0af174482b51878276461638d850ca3071814103518184220aaa8bfc397065145f610386090c0a1f6a8bdc26d05153fbe39a8feea2f313ac36880ef0991115e22b84c6a2ef1f7c8bac7510fad45ce07580b8845308a4806517190122302351c6af0d4617828b7c7231f9145b649f8ec8a2d70f2439a87c4a2d307dc1848338a2cf07dc19c5165860e0cf28b1c513083e12a28b0c6030871457e7e687c6a2bb05742944fef87923fbc3e2515b8c5e08c28acc5050285455e42488cc925f205c49751558c861ba28a9c3cf0afa454634587c6a29f07dc19d514d8a02151a8a5c723067945261088354a28f11540c1854aa28b1acc80251439d2a1d9a7f7cfef065545062bc872b0f893b263958fc89c6f18241034e298bfe081a713cec91c5201c40378e269c533b2471b806d1c513b26030806300ca3b2289fc5ff227b012c104505b8902416a833c5fd20cd44ee89583231a9504de03d8136a273188410e50938ece1d84183909280030004049488191020ac21ccc88307311bbe3778678884b144421242c780fa0b1a880c60b220144de38c8312a26b39d41c250ff8c16016487f513380aa182419b820aa2632294200400b823a103417c400180160002880c059087143ce15490f2a15b1844856506980ae41a212cc259220144be08a9022a2570c8c895512d8bf61eb433a512b8bea07ca221c461088544a62fb8422a24f1c1c2418678a24b057419e5123860e0d926a5cd4b07094486151891ca23f18d4119511d8ff6446e41280c6a233010c19081f2a22f01b41a59094a22b117c0379052a22718241055111860e0fcc1b2510f8aba1522886c15d1f7d442e0bc8142a21317fc10451078a0222d2867d0cf10a944161908e932207352c1c350c98c464322880c6290bfe43fe11a82330416227410450fd8c16082a87dc7070cf143e63058208a1ef01e424080aaa1eb013424380aaa1e7185c122821ca1e312a4877c55d09850b1e1638f429e2b3c5476350ed87ea0d9238ec50b0e3a050a0b6c13302d943ae20681d2a1d31d042f050e790f60e62872c5a3110a2382871c307067143863198232a1bf0c3c7a0423784f61782074c5650991039e11b90da800f03a400380e6a1bb15a426250538c2a17a482950db8b36070286cc6230bf21bac33b50d78bf219da86ac5fb0c4a1ea433b50d390823ea283cc06d20f142c638d90b0a15b110c36f90aca1a323dc867ceb91e1d43362c084a682af055c0a145f38bce1e7432744258be61092865c59b07ea0702415c82b01c93c562998f14a04f0d2c81350c98dda19d2863c25f00ee02aa862c6250f524202850c30d028520ae41588028ca7096c03b8faa8ca3194c2db8650a0fb180c25650698a463f1a493c79b124d416e03c8938a097066c294436b87e60daa822c80910d1410e2fc86eb0cf140fe2f4864ca07b18b422c50279e1e416c830501d8f6a1c543d94ff38aca13127eac3450f253eae15e8f438c5e08ca76fc55d098939fe41c8010928318d422c49398c4e1162499c5770b4524c67ef90a0925b18cc7a149278c2e40fa48ec06320792466233904292230f2c7d548f58c2e4072479c62b204d218603188608eef188c3bb461f869a187a478c063126523a62fc906891cf106482548dd8826411246dc07120f923663cb8ede91af1bd4784400d83ae003246ac7bb1cfd1f263db87c883df075c0f741f583ae07d20f9c1d703e5109e20884268443076411044458826111210ec1d90439232e3db8fd4915f1edc7f947c58f6e1f12223c413088d1f1e3db87c690a722bc4294849915e2122418c8af1061231647488e6914323a4465480591422012405c8a1101521ce46e88729013237440448b991ba22e245ec919117921b648c886c905f24644174889925a2222442c939110921c649c88709133250444c4135928204d2445c94111150c164888304892b249c24a4833924e20ca461c927118921d649888748ff724c43fd4713923a1c4a2e1c8f50b85230647985c2917f23c42e1455b91b6156a44dc8d90ab5226646a855a910b235c2ad44959182125243ac8bf092921ce46184948733226c1cc487191320e62182c885060909c64398270906721c4138480590ea09c209ac8330269004640280109007200c00847fb8ff60042404c8090021202e40580109d7b1f2c3008ebca187175c35f506b80d641aa830c07120c10da620d8368846f078411b502983be40a27a0c7bd1e8107c62f881f09e1f01c47874e7b833e39ea30cc7bb0c313a4e1248e92816f18a405b41438342050a390c7bd0e4108ce0f0823284630784118420d83be0832105c1df0415) (ReplayFast.packedGroup 6 0xe4c14281e70676499c1cf92510d961a22920c30707860f5c8a5833b114a080c201925f07ca067c5a5520f8cda0f0c3aa8745248224fc40b805b080630ec1ef83e507c2483c5a58c950f4e49a6183817d06c9499e215860ca4cb10a4295525799f61fd492b5263919615f47f591b4a4c33eec2be87c6a4bf0f5c5238a43060e49448a587bf114a227492ec05b1875496e1e18a4714861d5c3aa87452482338c49e893f102a205c02d840318760f7c1f283e1169632540cf830724b61efc44e924317fd496e2f0925104560d8a92cc3ad0541495e92c8cbb0f6a19cc3338ba324ae496c1ce839b07420e8c7e9525799760f7c1f183e507c2495c61d525b8786100c452914b060e32541b98f4c91df1c9c477525999760f0c3aa9241127e205c02d840318760f7c1f283e124af2d2c64a819f02fa0c1c5238a43249a0d9492887bf1fa549560a28fcea4831c8c3ab92410f89494e0f38288a4a31df43c085e0a4931b2436685e0a1db0c1c876520f948e290c365920ea48315e4671520f89c61c2a367c4490a951b2e36586cf0bc13b5e2c48ed6a1ff095c87f4d4f8c2e353a8f0c06323c142b623190aca0a7117c8294fdb8b1a3f6a85ac6112169471e89f920e8887019422151a38a12468a8a7c589238d449e1eb914ea1e717f489347b980c643ca389c7b90e250c160ee830484e3076c138480583b620123fec1db0ff920ce0ed8832892b105424a4873882a21ca43ac41510e948d62ca9248a45b1654916523187b248d2917c3cf246145ae2c0922e824f01e4093505f84ba417a89cc0712271419e2bc916a9e93189c833442580861092474c62911d1237603788dc9df73bec3cb879b1e9148062cd9240a27f106c90050f980b243e2132c265227d25060428940a05301648144ed78f76126476b9004a2ff45fc142514b879e15f44208fbb0352452c7e4524f87b205743ae833ca49b088c806524b8efa1e04350524989b61322923c581244d49161df83fca48715ec8da524187ee03f40e0523f8c6214ec22c523d8eae14a283ed07d095134e62c689329a6f34e469b856ea4770644865522d8b0248b23ffc7ff036948e61b984049cff02bc01d8e7ea2bb1d5c8ae523782fa0fd41b052358ea21f52919c3c3228148c62be81aaa45f136c256522d89b616d2915c1ab2453212449f87c6a44f139c2da521ba4361322912c5770b49488e35e8618a44320640db521f8d6a487626e84aca4373dbc03f84c2a43301dc12d80aaa313012c13091888947128c2b7412788fe049a85ac5e52169485e3198234a42b416c2cb85fd0a9a484e2c28e82a41f17f423c8085087224e4906c585220d43fe03b863321fd482e47c88b108f947e62148492a2530d2c10f51198e9e1f5a788c07b032536266fe804f1b1134d60228d349bbb37746e6845d1bd536f60cc85489b4b01148944da1808a17dc75a4d9780463c426c2c6eb0dad34d64589128890317dc88c447d8bd2108a1d4d0110f8d0a7e26c84c4840f014414f41219bfa34d4090820709023422103c1210472462402a8d850bf20a5c10391891b1a014437e83a90b9e1afc3a88eb709b219f21d4d1891b1a014437e91f909b23ada090c121047238043148fab057a008c04083a9046104862b486c10472417c0908d9708fa13226cbc239024215a436084ca9b1b01648c44d85890208e41d083af1a120cf414b8e289a6b36146fe41219a6a01f40904d1b80fa3682090c1211b41343e6878d8d1b79343e687920b1a3536162408d171bf209346dc4d0b9b2e346c68582431a1d34266c28d091a1608ec6874d89834636226cbcda5241936166c28247048236026c2cd97047a36126decdbd049636126c6c24d1b1948366de82451b2d369612682411b49482e124824d1a11363668d82471b19417e37e862923f136860d1819f057603fa6c4c29d01a90a7e302829f041112069068db9241e12046c4807720bd362611c8da10476482c6c4520f8472483c09580ab00e601e42fc856924231ddc265520f847248449078db8a4231bf42fc8629014619e2907c04b1b1208ec6d0520d9bf208e49058d89049236e2905c04b2311482635a80d4a3130a5c8c452078bfe1c1c1318678a40b030c4cd505f8ad241cc82f84ca824f049c901c047015548060d081a303c2021401751ff8ad2068c0cf80ff0586130a88fc5630346035402984a69a6b0aec03e8fab1a6942de0d1819f00e642da6a7c5e5048a193269ac5691a0a130a68ac57d079e1f1a682c085223d340e6828d030206041468a4d039a06041c69a4d059a0a34a40848d4ea3fb067c0e951fb87f6074a73fce7f02a10ea634383a9075e17e486c8edd0efa0d928fcc5f90cf147de6e68df908be37728fac41b098547ce0c2878306c947c60d081a30832013401751efa12206728f6c185033947ae6ee84611b99469602a91a4a3d320740484001806600028f3c6871db9479621a8526a01706840d185dd2015478e1238092a3c3090404950718342068c83851df869a2dc28eec41f095d476e2c7884aa10f421c10e51d987ca100246ac58707b22352356c15d03391a8635086ad0bc1475e20e841b0a8d47562cc878303221522446c3e106a6100444688a6a3a71efc2b751d189de473e2168492831f06240c7802ea39b10a425351a5866e4692355c419094d1a7e355869f0bc1))) (q (q (ReplayFast.packedGroup 6 0x3ee299bc05301a90d563b68354a6634cc41279319265a1fdc67d88d5192a2ffc67183e107820ff47f19242a66b07f419f5333828a05740d481a50af6030c5f65331992a0dd467c52538fb60cfc3459252a65f1d74932532da632093c1eb8cfb26431fdc9115319849e4c64990532b8f7633ea992c24f19f54c6698c8307049e1e4467c83c1264a227467d924f17fe338c9218841114a100c20283e506fe2d2c5d19329844648da44ec10111394c961278307264a33ec927932798762ffc671857b1f614c9612783c1060e04041eb8cfb249e30ec67183e30af6100c4528841035205147f383390e921d6c0fb81d3033e05f491b83f507720d9431982771b2e08ca991c15906714c8667d931f87b24c763588618a63333e464a824f06ea4c6420288a5108233ec5ff83d90d62490c2c48ce30eba1f6a98dcba1042230e298cc24f06ea10144528841078233ec3598fe70b1213743ae84ad19c602ec98bc57b03554c565b580dd15bd4c4e0c9819ca623498c67a530fa2a2074a983c6730f6911460c184510a9549562639003059148e62cd86d124a920162af84ae849f093c0809239100a0c1c11192b9a46e074a402c8050786325495c926aa5f7079c19f52b987c24b2a91cc805049e0f0c91c926b1082229420183e525922d2a95ac3e525954a064528402a4732e8c64a926b1fc648e292ac0fd236d483e0f2929ca2a305fc9004805849e201467a81010f820c549078cd509a609cc1eb857d259a32541658ba30c8a023c1e1923906e6229445492811f76454261ac55d0959201636c824f054620141f283e116964b2464a489da3fa2272127d255049e4ae495a8c34a573016c4528841049e49aa956cfbb10823f3c7e481450e464ab2127cc3b00b622947dd884107ae0f0c95c857d22963f3c91787c7075a051405d868b25f6093a92ad25518764c1c02d525598764ae492a530d8f7e09dc1dc530b87ae080c3aa833aa5730f8c95c43519f6621fc1a88896a613165c8db5255982a49541e18403260f2294420926aa60b03745a5530187864b1a8d4c76d235142f60bd90bc900b0f0c402424f80b622a443688a51f761f0418a8101241e093a973c723067d495660a86d907864954402c4030afa0f5c13f88a525ce21047dd922f1f921f1c05885ed100949561e1805b114a210492a805b115221b44528fbb26020b84127d16f067e079c12752ff8b364bfa981c0730155093e64a8cd517460dcc108808f049d4c063e083150202483a97fd2b709912d165a28c34a5fb4b2c7e752fb83ee0a8297cc19b067d4bde1eb83b90672080479e52f58eaa19843da52f384061d5419f52f1899a130a977d26715dd4bb69338bbaa5d7499c5e752b781f24ada974c3fd1f6a06d2485c0bb1b6d2016342880512161a6a973c8a511461edc8a592e585fa225a153c397054e0d52971c3eb036d3df607d8f7c9fa306841848fd0a5c30ce496fc723028a4b762be83cf25b206a207bc4bf0976122a078c0f701e13d161008159067d3b9e7968ee706963d1296dc0dd07d649d296ccfeb1f914b3e43d8844992332449678b9e99230dfc1b98c908d5f0f5c357820305414ae618383c325714b5e8a5884ca5ab020411952d38afa3ec2968c76106794b3e1ba8b80a59b4b240e952cb9fc6100a964c17d24014b1e7da8402a58b229420252c3867e43e429552c18d12178295fc16303394af61f183e515f54aee0bf81d2968b03745a252b9880622941eb914aa56f03cc01752b5a4c62eea959d16f0f614ac626684a8a55f0c1c8a552ad9f960cfa1d9c3ad073e0ecc11b52ab875a0e7c19d40f181e200ba954c30b0e414a9e19d833d00aa0822952c3e108054a8e3e39273a4e624fa950c27301fa4804165835f05914a7e7e69238a53b0c24017529b87ae3f447f4830b0bc10d461558351036148a61e6857d2452499a94cc72306814a5e1dc826b05154a5605d8841245d4a4e07e81d2a23f158c88f84ac846f3fa411b83b880a301448844c1587c63052948cfe3080930561f08c14a51f0c2c1dc528d82d606c261bcc3701ba2d1a945d25906814a26226848ca0d723dc75c906aa50f23e481681eea50b1c6c2f0528380ee08ba940c82f10da0444129927f8176079c150527d872e0ab28e6c585239949ee2818524a4f313642555277817648ba93ac591036d49be26c8e76a4af1364256520f997633ec63783c324ae483c67c926f1f7645042c28ce2a4e7205c201527187ea0ee2930c2770d11495e67d8cbb241e33e492b926124df229493852618d1632ec1e19260a4af32ec67c83c324ae49bc938c3c3080a016c201837f06ea30ec1f28ba3192a088c5a58307246d49be4528fbb2282338c936c4ef2399497e0b5925b8b2206d292bccf924ae1c8c395924119c5495e67a8cbb24c63f245ff893f102e101402d837f1876492e1658ba2a48310a40ae852aa41f33ec65d83c324ae483c345925b0afa1f1c49f881724822e8c02d82d7187549063368a47148648e464a924b0f61483e65d83c3241e0b845ff9241192a0f8420188a51082499a907ccbb1746483c33687b10eda490464a83e124720dcc45188a51116210492f926b97fe499e2be91b4a4bf0f5c8a582fd06aa08441688c3aa483483c33687b10786291c52183070efa15f49208bff018646d47d88845108230ec43d88a50806) (ReplayFast.packedGroup 6 0x74c931923919694f9e36986d50bc14f962808585085214920c6c5cf0d7d061e0c68187005d4f8e31487b0a5cb0fa4972528f8f7a4a3a9f0cb5f25b22e829efc84123694f7638a867f0ec14f6e284856ea7b30efc20153d7841e0d829e8c4d912814d9e1fa9366a7731bd490d53b78672182419e41bb837624c29d7c4dd09921b249d75271860e49c2953c33b0c0a4a9a9dac5890d621f6a44ec89d07b24ee461d93b50796030c13693d1276e0bf418393bf112e15548da884510f645ec9eac68b27a716243ed536fa59e0a2a99ac159266922769b7889ca2e31a2c10cc4dd1b6d085e10c821722e14f461e5883f10ee069497dd2fb05094ede1e5833b067a079c0a293b6a79f030c9e6c26d05094ede9db81a4a5f7051497d53cb895a4e86253933380a6408a44ed3b903da227465c8c1d17ba1edc1e69267018609b441f884510f60a140f3833f02b2054c999833b07362814503810127414cce17e8307112e0f9c63d526b8cda1ed244ec3d1187607149dc81ed27664ed41e5826d24d60c1c44e526b81860f2c0f6833b067a079c9db9332913b33ec9358b4b113a20fa9dcd3b926e94f267b7801320454f1e7e68fc8a78b161425353c38b3646da9e0c6310f154ee60e293b8a77f0f9c64a53b9a7724ed461d875d07a24ecc9cc8b4b01ba09b41e580c319ea338c2bd9243122220fc422887f10f60ac436e828a913b227464a508d860e423229cc77109fa05ac29c53bd906a05429ddc72325b14ee639193b519f64b6696c9266a76f4b3c14253b583da2ffa3e4c8490f914ece1f58b4aa697138c9a553b18c0217ec3854e3981862ff271ac0c317fd38b671a8e2d049238e29d7c4dd09921b342f086a10c0e129a9d6c56b0ac2149a9d5c84510f60a22977c0dd16924bbc57783cf27532114061826d10f60a129d3c771274b13f43ffc5910ffd4e869d081d2a62f0f0498b53a3a006132a47dc90711f508b605c86d5005e08b416453a1832a4d929cfc59b1fbd4e760c0822883db07b49ba462f8c5e1b5a0f6c40d03d94cee98686d683db4cec0f6539b8c5219da9ccc7e526394e1631293850f15485e2a58077242d4e5e1e78fce83db4dbc0f68cbaa72b1c249c6c6f509914e2622584c6a553141c3bd874525514b0635192c0906720cc40141ed881207b49ba538781fa0b229bec2d10fe907b616681eca6f70c1c1b05299879e4a62915c3cf0afa48aa9bbd2d9245d1f2649f87c8a6cb4adc86d53058aba132a838c7030dda131a711c76106753526224829e9a1f11245a24d0ba6ca38ea5a2c597098507b69bb937505ca342c0f08e23060e2e8c9c3840d03da0d943198233004601f403b830707ae2d146878677040617ec19d4d0f968a0c1c1eb937b0f524c3419d8295186f41c46ab4b45860e0f5c687930d26f64c146a483b9168a30dc14786431cae3d3c1238f18a6f70c1c9bd4d0f9a1e0a546a490719a4a040c6a141eda6ea10349bb8d0b1c462e8c183808103da08cc0cc9070a62b371c70982491b2941c61eb819506720804147907107724c166e38e13049a349a97bc63300fa08ca711d3771a1608c4941918f0c52388c5d1938d25af30ec9828d489c47342c9bb937c9a93388c74f824d1d0d342e9ba8d4925ae342c206830706c20d8c1eb818102ee06140cc8195067a0ce438a82010f12174c83892f72712371a685c30706c64c2c1b083d70332065419e83390f52077c685930d148e494296bcd49060e0d840b1938726ee33ec1eb8b6b262a2b7c1f592d703614e4e1088f22a72318943c5516d879e3f3c424916ca71f01cc055801501fd4e362069374a71714342b74d49a6ea10349c68c3b27163cca6a3cd491a8e0ee29c6d37717454e2e1088c94a7130f5c9c483b9051e0cec9c090c50486090472b53899a4e09046d95387838a4dd29c2c5c90ced0cb619683b8a7074adc18483b8a6ff0c1c0be937f246d4e067918e3b048e3be29bfc3650c6608cc03e90daa6fb08bc8c7808121b54dee9859250a6f319cc13452ad879e4ab29bbc2dd26eb4dbc65d52f787ae0ee497b81591e794dce03b90e0a6e301dc11a5253a4a639029b7c3fb049d4db634586e8a6cf1e0c0c88364a2b7456c9b3536b9fe6151a9b4d19b201208bc040854aa6cf40248c784c6a6cb38cc11f8e56a5333f3c7e4814525314d8e2c28fbea6374c6c649536187861f129afc25505914d7635987dd24614d6e42081a8a6b3065490053579fc60ffa9aac59712814d4e3ab92c2a6a343e419f534f8eae4d360ae833ea64b18ac3c9525987ae496419c52a5810e0672929d2831e45093e1279325269a2ffc1df83d90ea2030c92988a5254a3254183833d06764ccc0f3884510f60a141c98402a54b1d445ff9253114a0efc952525381860efc1ec884110f216249999252a69b093c9a29324a69719b4248534987820f8c2bd9347a59606a29a2c7511fcd4d0e2c487d6a6831d540ff833ea67f12bc92b9100a35746ac1df887925014cf6225848c88af1b540178f7d08ad4cc613d8688a65706c40db816b0b1633ac993c44909854c66743918f1e4522767d980dd06a215640db424f849e4cac0809331060e4c9c1f98cfb07b2493c98c889d17fe338c1e080c3248647f442283b910f609ac145932d8d16186298cd3190fed4c9e9988307264a493c9969326a6770f6491153398b22)) (q (ReplayFast.packedGroup 6 0x3a1e09e829b1c7207b46a383dd05a24ddc3fa81ed07ba0a4c08081d307763c0c7438fcf064e3f2449f881727ea32ea743c849127e3a1c7e44c93809606725c0c5010b0a3f3c7eb8fc8853704f41d183a107760e6c1ce81ed020238e46a383dd170231b461c8c9319720f9c1fe88a510820be414c829b04620864670521f8b3641325c0c13d03da38e41ee8d4702020eec5c082f905261c149bb921f18f630541fe88a510823eec7e78fc9064e3bf2929c3fd1f9a3f9290fc1ed1a8e0bfc3f98c3b07ce32ec1fe88a3114a222c7dd91490eda4aca730c68510652e0609e81ed1c720f746a383bb05262e047308c7b182a0ff445288411f76462e7e78f03226f0c9c7e447538ea61ed2730c13d1c720e6c0f683dd07460e841ce82991a8e398489b8211187544de98c810324a52e060f68d4718a2311c6058c1504222e0271cc40b027b04f45d14231878e15ec0a781a8827b38e408081d3046204f49be8ea69fdf15f40a78feea1fb0fa492f4ead8e5a4b62444c72b25b108c667d81ed1c72351c080813d0f6e0be417886ff1112311c63d83c9182a100445188a510823eec7e7922f20ce3f2418f80bb1912225ca00826b0461222608082f90e0a0bc40f68d4726ee0f2417f888907ce32ec20088a3114a222c7dd91490eda4acc3f94e39881a04f2118c2a1086a10cc105413d974638e408081d3046204f4753d23905f504f60f68e391a8e08c409e810103a607b47a88c6f1d0f03f49008e87033206547208ead02060c9c73082951e0538e611881ed059a3a9c6368c9317fa38e41b781e91cc208147814fe18c4a1e4a753c231059a0b649884c6981864eac933432983da2f049318c68846333ec0f683291a8e04041188c4718f60f2460a83fd114a21049758fcf245e053c05d8c890b0a487c17c42318652040417881ed0652351c08082f91112084419481ed1a8e08c47914c8f864e3a9a118cd47046208bc31485c50026082c7819253179f092c7a74b8183da31441e183fd114a4c649298841020648ba444c7b703da302c60e82ff079230541fe88a3114a225c420826b1f9e48bc35a814f01760a8461694010e7f016487e4329865232521ccc8411f763f3c1928fc8865307141cc8c3b0422494c79180870462463c96b413d8e4604f49f08b81027a1c8c0f68329188e2f3c64992eb079207a4061884510861cfc43d88890d2e45fc64782d91a8d0ca60f6813d1c6e2e0439191371a8e462c6368bfd19720bfc0f483c507c20ff47f08328a31707b46a3872326ee0f2417f918b17ba4a7c7e451378e460b6489b836f24fe4bb45fe527f8e460b6493f52ed83d23c0a93fd13707920dbc17f8bff231707a48c59266a26f07b46368c691782030c34b873e970304f489b81ed16ee2d7c5b58ba117020bfc13683cd24ce0f9c3db8846a26f44dc93f528383d24ea293fc13d03da3254991937719f60bfc391939307922eec97681e92317462c4215137992a0e660f6836f18dd04f639181ed02020e640e9927f027a2ddc5c48ba117020f241b683e11cf904f60f68d4707ee09cc0cf8dc7077244dc09e9200a4ff0e6439181ed02020be49418b7717122e845c083c9182a0db41fe87b705fe228c45288971082221c135922f06521ad493f528383da0e64991872325054c6e05d84aaa50707b46a3931b03da351c63783c925064efc9e35283983a3054941531ba6363c8a9e3d3931cfa31ea991d19b046218a42e885c50f661d8a941ce7d18393fd61e18e7da78e0ff26a3cd47188e0de463d4d4786de0dcc6284399859a07141cc4c379fea0caa1cccc37174609ac67d8c9518764ecc1088b4b0f6e03749bb82ab07920bfc1cc4c37881230dc94182a117461a2c09081ed020232546a3822f1876084499180dd26ee0dbc6cc8e7d077203fc0129136a6ef07b46374d47992a07b400f913707724ddc6a3821100e6463c9c0537798160dbc6e353758ea61782941c0bb0e464ddc67d4d47992a07b400f91371a8e4a0c11892d78c524b5a61bc1ed02020a54889804b002a005c009822f01fe44dc5d181ed192a30dc6a3c211264603746a3532396120dbc7914c3798160dbc6e38c3707711f2605d873f8afa0f3c3e4922e8e77107420c85248b731cfc2dc873aa52f0efc14341ed83da4dd244ec3d9254e1f6a145c057067107b644e82d303d9093e014801b01a907f60fe932283db22741f7824f07b21eec0f6828b060e493c5ff8ba31c6a338c1e59243108a21eca04868b02424a5aa04c24f07b2103430c428b881a0a2a995c3d90eba161c3ed428b83da071412783d9113a235414585890c321adc35287d70e922d2c5ff8a43148e32545d18ce307d21784047924319aa20fc9f384d91f664cac06b9388a4ab09049c0428b849e23540f6889d07de0f645ff8a43148e338c71a92430796162430c86a5108a1f5c34591cb105e21ec36a811102160a2c26680d704d64952a03c19b27fd50160239218a8070f643a887e1268550062c284aea7ff4fa40258338a7fb3f8c92253a3a7460b229fdc6d1236d4fe634b8e169c77090c71d53f7889e12429fac3e107f94fc62ff85fb067d093e0f6824f27e233ea9f9c44926d54fc644e82d903da4c469888bfea7df43e4255536b8b2e4daa9f6c42920254fae13c80b8a7d30ce49db8208996b181435f424f8202093c5ee8cb9113a) (q (ReplayFast.packedGroup 6 0x32ec1bc83bd19ea33ec2028feb114a22a467188411f7621b47e791371f920514391926519aa191404782528633507408081c505f50a2671a81ed18de2ffc1e2892b114a21e4443858905124bac8bf4205a30608148149400827b1cac6304139a83a04f40f681e905361eec1ea911926fa364492a84091e0607141b78b111912505c0618319029e396c1358ea50772013c09c8160a4ab04f40f481ed07aa4df408082f51e06030c92a537d9c6e460c3ea525587aa0fb43dd8d911cb63fa4127937d1c72066411592551c654df61ea937d1c7208ac1b3542185fe30daa0fc3d52231507611c813c86570ef4195541b877a100aa0cc77b0a0e151275dc6311d75505e1f48c94a82b09b41e28870850f21e4438831d050d504e7da93f4a82312ec2565137a26e3f3aa06c6070ecd30de1e38c36a127181c8494c37986e08c29ebc0cd05414f3e013802101fd18ee361863b0dcd0aae1cb82fd27ae0aaa925c17d06cd05be3978ce0827b05bc925813c970321047dd8b80a7570c3c1b153218aba1322390c50b0e41494e739864aa4470db496251fb8ce647e20b7c16f174509be1ed932082e70f04201416f82de04048fd813d05ba32ea0b7cba3038a04f4137925307b6488c17087f6801305cc004816ea54b11242484e838b323a0a94fc7bb0b0e140425e8546a4a709bc0e28c3b03da4a946378cf919764eac67d83c124a509be1378c3a86ab1d3c7f3426fa79e4a7c0e2813d03da32546378a41197629141e082ff06da0ff445188a5111621047dd940d19f61edc2be922f1f9e225c05e80c1028e09bca0887f51f921f1c3378354a8230f0494f83fd114a21047e78fbb1f921c8c19387b504c63c0aa07c84104613fae1188feb20cd0d562f687230e52085c1aa87b0a79f071409e81ed279e30ec6378cbb254a50361e083db0d7a200467184031fc608c2a05cecf1fcd50261ed9222a1b705f486d48fb91f61a6a456c39911594f863c187b2a7a30e6445253cf838a04f40f682e10fea33ec61d8c6f19760f2402d88a510823eec1cc8fcf1f920514193817d1e0609840ce51198b0e446261bc14f186d4f2e0cf87bb0b3616242b78fdf1fce1af4282851b1ff2034c066818726c94e4e1868364a6470dec20052838d621f4a09ecbff2646040409e81d2905b104c822413d83da31bc9c993cb105a030c1e5888d0806229442081a5028a0fdc0cf859b240203f40b1813c911b0f8464a413d879604f43dd8403114a210494192430b1209ac1cb8fdf279e497444653cf905a04f416486d50da6290c67187590a5614a421985030bc122361e5820f111a32529e5d32319754f1e054819ca77f1064127914ea1d31624874431981860c629d9c2bd09964f4426453ab99760dec67c53a98b2233aa9c9d3230202074c964882ca5d71c8c975537d8f0238e29bbc7150f154c8e41682d31745439e3459190905b2ffc8738101105a074a874c6b70e9a1f4a71cc5890c321f5c35286b721d10c6671c8318905b04f41ea939903da31bc4168c3a9103189c2f0482d84da030c87393b3250620b44268b4b19ea037496d8881021a33ac36084cd09a6343c66a53198ce247e2873d0e717fd4c462c486b124394bbe2c486b127954bb63a787d2910309b49418880a5d71a2c3e9528381862104941855523694b5e023804f03390c6606183cb236a06942aa8318a1cf07b463781c51876030c1e2826d254a4b5c8da85552506439a96bd2a51082439e452840319750c66190831921ce0a1271cc3c51c714a961f18cbaa53f4efc61d52838796210443c8871034a0c6e18d8284a1833ed487e413d827a33ea822c071208a44e209ed0c1027a497e08091fa827b32ec98882eb0279430667d81c5027a4c440f690c118dd49761b68c9487330f3c1cc50c1a1820f3c2be88411f76499c91782310f8e2fb48b8c0bb22e14636186924ca183229416b925d19753d0616182f69c7320fc422889710f60c5e1cb831705090d4e1078352827b040409e829b03a504f609e8ba10afa2d7c8da8841114a211443d883f01861edc0f68b77078e07145c492c916d60f8c13683fd231a0a1214dc29b174531a62ff820a87270c3c3a18f4085370a6c67d4329856a4302159c1b5028a058c952429b85660a6c166832917fe07a4634869719e90ace16c829a85270a4c637429b838a0a6c67d42af85660e4c157429b827a38e42069377053630ec92f8b4b0afa4a0c1188dc51b8e33e46718fe5241a24d46758fb325b54a0e424893f115e33e292fc57d07924a7c7e7922f046202ec5a593b324be338c42685851f760f243e387c50d161c8c1939257095e1ebc3da8f030c161e0433c429b827a4ddc61d928305354ace3c181850a5a34142a5529fa76620fc4248fb3127e419c5a5925f81ba497a941d3b316960f3c06e92831f9e08c41928fc9126a3ecc92fd2db036e497c0d8528381ba20fc4248fb3127e4b6c0db81b120ce497e675858b02c6338c3c1904c9c7307b4172925f18da30e45fe83c703d238e443b887d1f6620548da8551038a2d2497792e2a4bf0b9492f527f8d1612aa92fd377079e30ec5ff928324cd3a1e39187ae9c7307a49e74d47830a311e2cb904c85374ddc149c37d19f104f65d18cfb027a07b471c83dd1a8e0a6c1dd8e87188e31ec1688293080a22944208fbb1f9e3f2419387f51e05) (ReplayFast.packedGroup 6 0x7ca7fdcf171f463d34022912b1ff6109a5d6c6690f5217e43d594ad17594e8e1cf839b0cd2199c25a84b127460b243c18940a95b0f543ea54ab8afe3efa945c3d703ee4a2a2cfc57d0b3e3ff47e4526b8fd649aaa54c64306ee1e92a53c3072249457e1e1869722be4f62a52c75128b9528e372881311c952863589284a7330f549cc541f8fc2507a942c7dd2509527e3528688a93b0ef49915479878e06a2a37d479098d432e97b90ca8a73164429c532f82ba4cba950c3f7254150161e0946e99130f6c644528d87d24a32390c12528090c461888720a6631b4c998549b806e3c321d4c575075152261e09488a9330f8c1f08c18a92f390c2348e4ea92b0cec8348338a9270f343e25491879606aa83dc18520f51e4637a8790a6a705749a9548f8b1e2b8aa45c39b06c91e463c8811d0f221bfc2759321291551be1e5946ea91b080419c548b8252487285fc1e1217d522685181aaa217054c885546d8bfa51b2a43c58f0b1a2d0aa14c0dd28512a3e2c78a7094c72a3c53152e381ba4b8aa42c58f2385520e2b384c8a903165c2a3547f8aca132a00ec01d00260352a3ec6350bc11e463c8859d21d551ee1f293d8a8f342cc22c52c186be151213ec27d0d111e4637a8790a0d741ac85a460d8eaa080c30642778bc209dc9605477a8ca519e72194671c9d51d62e28458a8e70f2c0d454718aee4a4aa2ec3d90fb5466e1e090d38806434c45250db87ea436a865c35f2196466aa25c3a507360cea3c8c79127855096a1285a68f231bd43c887eb289602223c8c7910b3a5172877d0ef0a4d51be1e78be0a897512c3c8545d8dfe103499587f282af14140ab545b88da3d5a938c19f24e14e0e359932aa3eb15dc4884991a2020a5425547918f221fac2ce81d30f221f743f5945d07ae16740cf859b01fa03e426e86b5098647d42bb870505c234149c1945b003215844c884a68f235174172945d07ae1e442ce87f30d6613742c493b528b212b43ad946d80a610e2a35c0bb28795196a328f5b08c23db2a34d4651c86519e22f8e46a8cb119c2368f52a8bb51743f587050e1202242cd80fd23ea0bc4a1f9382a8c74404255510b8a12442aa30c3e327b1517e880833ea8bb1674977840d0fe54bbe26e92eea88f06149bd54418bf617fc19d50098bfa10e23c8c7910ce2138c8048490a69706dc7dacfb527b140263c882d705d619c420d859d2696402413481df03a64e0ea229446a697074c1839447246e0784a225293878239e2907d1c317c5228628988a11155426e8da8af68f231e449a5920f05ca138c3c8859d2136130a907c4e30f221244907902309c61e4487786f924ad483e3c884e3092216743c880190036138c87786f90cae198c94993310bc2483c18587f307a24e0c02b805906714e0e271879109194a4e8548014a41f006400d91d187b2472c3ed4791a5260b4468283d723a21e443ee85770fd61c1403f841b09c61674249899183a603cca23920f02a65114744833b1c5a1c8c4c851d1a3a21e42949c7910fd6167494982f08f231c1437f844b00fe106c271859d081a074c3f98791033e06f407e80f307b23fa417894452706510494e920f04ee472c1a0544187b23fa424983d900a6510415082772395516e0e981bd288e3fa4a2254598b12129a9c5c3092715474633691d0a7170ec4185938aa8af0f048ec543f83be0784134499192fa2644a1f8982a8ab033c01741578612055a302c6052279442e184910aa8a70f04a28c3e508052a3e54590fd151d513e87c8527066e149200ac015002603faa26c33f067a0f5c104544b82ba511aa24c8c70a253eb67d684029e3f3da47c084671c953bfe0b5828c9def01e402580aa851b163c14681b49c7f012c9814e318b1a168a717c06d225138b67188e3f1c5e08fc1258e2c9c7f38c412682431c5938be71782451de138c67188e3f0476091c7164e3f9e3e08f471f4e319dfe3bdc1208e30a88f06e40ce544582b251129c1c19f07ae3fa41478201270551160a992b6a887181c3b0544187ae014c02b928aa87f0f8c939543d878206aaa1dc30902a6050aa1cc17f0a8d50de2ba9360a53b3fa494e83b8a86b3f3420254338ba217143b04e2383be0794711543180f601cc0ce5273878649cc9b04e238bbe1734711542fa4660f0c437542d8b1e0f94910542b8b1e3ee2a14c3eb23b5509e1f1805b27b22bd2a12c8eb2847205c202484b8b1e0f94425541d867a1c54968d3b725a1505e1df83c3150914d62c68534a6eb007c00981608e871d0c9ba52ed81a2137c6db52eb899215bc28193e69fc73f8c9ec52858b0e4bb293ec3e51695439e2b190e70241495626f84a8a31b10241dc4f8b926e188c7c5517f8e5e30da8a4c139039a2b427f8c5f91fe105be3048762827b04f40b78c6c827b1cb409e4d93a79e364c2f051198cba1eca788cf111f9f009400f80fe9d4b3f7c942856e9c6b0de41be8cb69b27365c01480fe99131ae43a687d498c30df477f4b1184220ddc93e91489257161c292431982ee463214dc3c306da419c7e683fe85131d5c8924139a83a2e8c18c8b4b027232ec1f2829b281207b4637837917fe07a4144429b82720a4ea0e892b174504e614d940905360f54a0e8ba303da31bc5ff937d03d2364c781813905250a6ea0e829a863350745d181c506325024495c1ed18de))))) (q (q (q (ReplayFast.packedGroup 6 0x46425a8135023e0eac1d187bd076a1efc6ac84b30bc238640ef81e109320a846ca8db30592385c14182a91335047e09a811908b6424401e823929761ea431287ab0f2a047c70e8d7d0372471c6d8821d04ce349210ec34b006644ec9038d908373015c026819c823f116c08c81b9238e047a0dcc119242a116c848905c826b126c01e87ab026a097472e413589361eaca5d845b0232424472c8d430f5239c46a2803d04721e54107834b023e00c402c913b1cb5047e2589091024e1ea431284390932125c2908fbf179600842598c84823300f413387ab0f5252ec01e849b04723e8c08f8e6d006604646a588628233047c3d5849b1cda00cc3ca87a9024e52ec01e823904ba3e8c09a8119068a44ec653413580663ccc0318fa308b610e48808f17225644ec42e834b104202440808103026a0a8c89c8f74826b3bbc74e81b90029046608f87ab093639b43ca87a9297600f411c825d1e66125c7d186250a1e04640a2803300c6076422d92071e2e0c8c2fa912b2276215442d834706920d2c73a8921070e16e439e87b7078617043888403114604d43fd80b1112d046628780330f561ea47d1803d047252ec3ca8fbf1d860c9408c85b70b7a1cf4491880d19ad04660318239222e0874151803304723bbc6d080910206046474e4da1806608e440e8d4ba05a335e8958ca784c63c5a08fc7ab1ca9046608f81b91e2100f63d5803d0232015c026862521e6116c8f787779caa3dd42328f888a834e04120823b1c65046601e80190036049c312845b0cf21eac3bb8be704ca416c3bd8541249209dc26485e102321bf49988015038a0bc2132c2651ee91dde093862508b643ea01ec1270c4a116c33c87ab007a1ddc3838be79caa3d942358f888eef1e543d586250f52049ca5d803d0eee116c33c84390b0a39547d18e0f1eea471c8488f331dde09041a586fd17ce13342568bad1e2e317601b913a97cf049c21c85850c4a19e4a5d87a90f561e5487986fd1ed637dc7c884ad2122471c5d68ee71e5a526c786824122751dde22d86791caa1194386c4dd1f1107be72a84611ec900f609386250f5600f40f78b9304cb3d9422e8f8883df1eac0f78f75024643da0f7c7ab1eea43dc093803d022e189422d867909d6416c2a091b70dd612aa01ec1270c4a116c33c87a9087216143bb81ef17ce099401e905b03363efa132c6b525d900f63d587a91efe049c312867917ce10e420c94bb04ca329c01e823b1e5201dc62e403d864617d4733803d0a1e1e54895885b12421cf4386934f12fe2d6435082831ef52f9e09384390c4a19e4a5d87a90f561e5487b90c721ea3ca47bf8e6700ea3b8c1a58be704ca329c01e823b22752f9e2c286250d6a43cc25641ef8eee1eac0f78bad194d07be22d877717ce1294a5d87a90f561e5466b827f01a243dc86390f51e523dfc7bd80750bda0c8c77181ef0696352a66bc45b0246480a4c0c98113060db44bf4be7a9761eac0928be6994f36546c892151e152f9e87b90c71e5208ec5d68f0a8eef116c5f38127093610ec3bb81252606131a5f3c45b024e10e42c286250cf22e4c5f34c858b0a423c7df85650ad6140c7528689075a0e9c1b0879298bb0b6c8704be78dfa12b25d6c29521f1014614a80509727122413390fa97071cf42de9116824f2e4c095866917262e0c5d685fd0bf2198417c82fb21ee049c02384aa97072e0c3d58f7497071eac7a687ab0f522e4c0958fa30f5617fc3308669175a41cc5c983a10c4a17f47b2845d17ce21547e187951e2e011417c82a3227644e41a28b8297cf2e4c83985f90bfe2f9c09781251e1a3e0c0f88e6897cf1eac2ff86610bfa19a45d690731eca0bec13f8da11e2d2e4e2fe87ab1eca1eac72a87ab0cce0e847a690730cd217fc3d4803908c21e5478b8fa322760d14a61412784e619a42fc85ff024e12cc9d182a083eb01140fa4421899e3e221d0cbad0cce1eac1d0842121d2327a210c3a10cd2199c3d5842121d22e4a210c7ab0cce17e41d094b9084243a462e4421a462336a1d0c3a10f561ea433385ff0bf219a45d684211942317ca5c8b948843328419f814508420f841e192fc884348b42108fa91082238469c8c870f063332210cc85060e3e74985869717cd0e86330866719ae1eac2fe8f65084252ec65387ab0f52199c2ff86610cd22eb431292f90f060c1c19d94b706760e8c1d0944b1eea3fec22e8f89025e3f4a97ccf171ff608ec5c1d3711e651086a5e842129761ea42ff87ab0cce198433492f91caa1184a5f8b8329873dd4848900329833bbc1a58f32a97f1e541a28fa322763c5a97cc7a90bfe4be465354bd8bfe1984653934f19c952ee3d58f4c994f19846538c70a96b21049cb4ca78f561ea42ff85fd194e52d4295819b1ff552d63348661174d329e3d587a90cc219a487494b5194e52f45cc4ca78f561ea43308bad21d252d4a5d8ca7297b1cd47d154bb8f5652e61bc8f4ca96f0e6c1ce909112820d82a5ac66119fd52ce2c9914ca96315942da54af833614aa901c01d240552b62c28524a2071e0c8014ffb9e9a3fec78b4bad975a41ce2ff87ab1e9a3c5c123823b1caa3ccc334862500ee08d43c1905b0bfa17e433390730ca61c8498284ae9ff7091c72a4bad8f561ea42ff85fd175a178c3ca8f651f463fec7b287351e9a3c5c1fd80452206) (ReplayFast.packedGroup 6 0x36ac34086db11f634920d3c8fd0836116c3df83b70ace15840ef85e30c7e179431e881f1d7623746e7800307560ec439f9101034e1d5c1b18dbb1c120d345c248fd910211a4236845b1a32000c77b812f1bdd22066fd803583be17fc01a48698de637a2001c2550005207e3df87bd083651f2328c7bd0a8718cc3c444258f7a4f0219bc45f0849069e2f285e71c2a12646f940319092069a001c0030061087e3f781d10fe105be2d98dee806b1efc3de841b1101000e6888035047205bc001806520a6119c30a821f0a86194210fc46700ca3b2a001c16f006a36ec001823903be0cdc6cd8dc900c6185c10f80971f8623dc40f846f1b9612cc6ea8d251ba60836380820c903f185c4938543a0aa1b641068dd2843f37243de8dd90a46150c31890910bc61e4c22d8345043d0cde11c816f08da17a419b882111fe12c46d143378472207c6d1416f806a36ec3de87bb0f2a1e7470386090ec205bc19b93ac903f018c66b45238f7e0edc2b385611bb237241c2c41b1d7500d66dd83851a2200d4291881b8f3a381a291cdbb070a344401a84670472368c43480330a4617942f38e1510364782291c033123100d601a8523103d21a643485e50bce34f42528e1490d308e41c28d111b46119c86884b0806b00d46d1481b9042083447f86d90ca100d623380650472206c01a8d62903f119c032843b0e7a183c305863904c208e43de87bb22021d843b4849109de1e5418a81f7066e126c24c84f10f3621a4049891d103e0a8c73a903b05ed21a66d488678bca24623cdc033006a34b21c2c73d0c1610641308dbb0f7e0edc2b383ab0ac20ec40ef83851a1a344c75d862d06c6348c690879b069a341c6938c970e7a183c130823905c21bfc8148d1f062a349489a88fc870b0e144338de3041a1bfc6f44867870a36ec30584190f7e0edc2b3856103be3aec6ff8297041a40a437f8315170636cc4308e1e870b08e46dd83851bbe1cf42b3860b03be10642b087bf076e3aec2f2860f1c12368c3cd8901012d0e1636c820d083e350436d8dfe800736ec00180308703025c4338e75069a1eec43083810f2a0fec70987090fe100c61318dfa8007000c0188da3070a0834360879b0c2634443b6823900c6025c4348fc3104223dc6928861062a32d466b8dd2996b083413182390e7a18dc81482951a7600cc000809108de040c6f8864b896a35521c2c79b0c26344411c86d905c20e14328864b08de11b42f288dd196a372c3848dda996b32d481448dd9b3e366c24c8da8870b1e6c47b88fd11fe3f0c73a8821012e35bc030834f070a335c18a90291b3500c60018d11047200c446e8dab0dea36ca46ec8dd00c6249c2368d4a996b0c54430403191ba083465a85e5006236a265ac79b0c26192c47b8fc3196a11bc04b8d671b5532d66d1806311e923763cd86130db208340188da91ade36ac2f286e100c2359c32788f711fe3ae441088dd19ae32d26b3c46d08ce32d64918d9c841b1efc3dd8cb48063018c04a8fc311ee21a4410879b0c26218418a8d6711ea024c00090550bc600c41068297052a34ea6b3c063012a21a44108cd71a97119c6a049238c5a1cf44914d419bbe373c701862d0e7934461308d189a0f1efc3dd86d90db6347c65ac2971969329e2598d208007098c1d883ab06c2098411c80031a32368c65386311c11335e2369048994f018c20d87bf0f7a077c39e85e10bc618246538dfb1a0e335c3c94d079af6386c3ce912899af018c3de85670ad615243c58795225235d2653cdfb08da373a001c26307620eac1b082610472329c39e8be71c4e1ef468380031a3a34346918d1106961e2c2f48795043d000e683800319ad341e3de8d771af635cc6b887110f261e2c2978795088a413c2db40038696000c46d90791bc1000e3de886710d20d0c4108003012614bc01c87931bb1335e3de8da71b3a36bc6cd878b0bd200e43ca8918994f368c30782611c4e098c11c8ca70c5638446918d7b1bce119c83c88691f86208447b8001012617cc6a080351c360a548d28d66994f183c1308e2704c60ec41d58361047218dc653834b1a0e35dc6b984671a961e347658cd69a97159c2b58546994f159c2b58547194e377a692c5e50db6192a653c78d0472183c84a8fc311ee098c1308ca719af341c6bb84670be635fc3d38d78994f329c22d9026994f321c642cdfb08ce34625f3cd191bbe11846e74bcb9b9e11a46f74b839b8e1e6c70f49238966372a406cddf08be373a3bbc79b1b751cf63df87bd03be106430585e08e23185430b8d9c8b7b37fc24c8dee8b73399422f8e6284af01dc0258257015516de2f4845f205d12c630b864e871b0f8c201838d05610d2626a80dd0691125e1f2858f11a10e861e6869707510d262c7857524410d1e2c783a8843b19f41d086250cf107be1ec858322ed047e45588c5126504661ba93f4807b1eac08c811f007904d60f78f7482331e543d587a9297600f408c81350472116c3128f651f463e2413381ef1caa3dd401c90911dde0d2c89d92071e2d04d6266826717cd046601e87ab0232047e12e8f3282331eac08c811f0eee099c01e411f8f561ea47d1811f194e00f208fd4bb0f56116c8488eef069600f411c81270f2a0c8c2fa811f0872143c1c28891111e247c7e18b82823f00c489d41198832049c31287ab0936)) (q (ReplayFast.packedGroup 6 0x106c7b4845f1f0221a683886788bc716dc29185e31c96106c2f9845d1c8d17ce20c8e428bc716dc291841b0832178c2f988e10b4e219e23584651ea5178e2db8523079e10644c5808f12a6070c0e6896f140e51442f188a48f930c1c1eb91668b6f16dc3e48a368def076c0ee88708b6f137c26686f70b4e23847dd8d150d16210491780bb08321374257855d0b6e219c16689b524ce110c4aa48678bb2174c20d80230052071407f86d709950d261f583488b6f13742db87c108321fd47b246f79fd61bda2dbcfeb099a16dc47085a70def137c37b4523944e1bec3e48523145a3fac30586f68a47148c513482d8b66382a0b7c16f1c1d1f2620c841d20264b7c39d47b98e464b72305c41b0832182a37dc6fb0b4e289c20c88e110823eec9178d1501761a2c93c473b8b0a1cea3cecdcf1b9a3f7a3cdc84120311dde395859e8e7b1364513460b89ca182a291c4ed0a451bee23f8a268d5702a433b45238b02148a23fc4cd0832106c355848d014e148c2c086f71fd611fc51646f792a607b44ed46ef8b5a16c47ef46ab899a1064355862f0bc62382355c4cd0832106c246858b0d5606648eb46ab8b1a28f2317c57d0b4518760c289168c17029c24645f38832178e4208fbb245e345405d927e8b6f21047dd93970a223f22291c4190d5612a43458483817648aa23fc419083a161429293c509521c8c34587c888fb00f433a409182060242030c061006e478a23bc75d294d110e1e686970aea1f1a1afc79d16f50cde3ce913a841b08345cf8cf30c8a3342106c20d173a19045c7420d8c86191c66740558c62239a001c00300a9081e3bf85448007000c01ac5b31c1d000e1038003006a1cfc10687571c1e1eec38487ee841b000c01a873f040e36ec89987bd07461eec1d8910125a212142418477093612643ca8d191bf6377c6ff879b049a219a103c035040e01643058e90840f000c01a873f07460ec489241978eee3822092c3cf10de345202ac5e3006b00d4266820680a30aeca41403580a2081c1068055006a37840cb8d1c806b000c2ff80351a261224092812f066e379202ac20d040e01441af8de100a2136402a8003240e36d41d583b10c4a18a46f3861d1b390d7e440820d80a20d7c1068dc912463752106c35f040e083422180511bbd110e0cb8ca6841b0d7c10380510886379410680511bca021c31c8055000636d4126848f10d22e42106c039041a179402880550f7e1b642de8d9d0e22018c6da88f51bce18ac89086d688870d7c10384b31c050d7e103844306be184410686db1a3211fc45885b7041a1794028805503be36ec126864d11ee3f0c23e8dd70c12207c29180971b3511f602a803908f916de103820d08861b6c308835f1a3211fc34080031b761c8c2f286390f7609343ce85b7174a2ea438487b48b6f1c8c2b585610a4a383c384898f0c5d11fe30886db0d02179402a800311f224343268d4f049a366483b8d0488870d7c10680511b92344c01c86110db601546da824d241640fa1afc051032e377a19bc04b0d82000c2b393030995065e0018196841b08346ff419788fe04b477b4051840e015400180510b6e1bbc6e78dbb1c121e740cb824d048634646d18633041a194c85d8dff1c0641ac6a941979b761e7470486150be623e447b88b11f863ae419b84431ac634640cb8da306be44546ba462f931a23bc5cc4197a0f2065a2dec6f70845110e30a84428b6f01447048e070c1216f43d38e0e80a301443848e0e80a3373c37780510b6e380a30ec36304822dfa2dbc5e900aa000c6dd87770c5e16dc47b8eb90df6368c163861c8df701c447a462f8486108c6d14197832e35d230ec05520a201ac6a944238f7e0af43174051841a1bbc3bb8dcf0bd218743b68051082601546ff86db0d0242d447b84231c0e1ec43878a4911d9108e02a86ef0eee37fc85a88f91162373c2f480032266358c02184228ddf01446fd463f881a1fd204bc241012d16f600187bd0f7644cc9d68760824b188c3774051840e000c2b0820d00a212ba02ac5bd024a116c02a910117cd081e00185610952081c25340558df618fc001805502ba31a2383c7071bbd1bee31f845b00061cf433e80510df51c1e68c84651bdd1bee00185610e0e43e425486fb095d1cf62de812500061cf439f8be68e7b15842b5923c8e0f158435a8707095918fe31f85bd024a32146f0463f8b7a049468c84671bbd16f62de83ab00ea01dc00183b10c7e36ec1b08da31aea0d2c325c243170d18fe6fd85bd00e6049422d85670bfe48422dec0030096116c055812d0b7918f60ec882c8b7b116c001804b015604942b0856b034e43e439f910101a20b9c8ae84ad0cfa1a2c1c0cddf1bf6118c2de41a79b9e377c22e8dee824b116c0018561034e346477b9189025e049425641a791fa00d40d38dd10702178e00185611b1a2eb42564381834e00d447e8dd10ace106c0ef85610f7e0edc3058ebb1c22207c6d380030e7e0c546df82410701069e47e846f034e18f42f1824d048a373c0ef860b103e366231ecdcf0eee159c20d81df0ac21efc1db860b1d7638222f1c00303be373c87c860b0e7a09fc40f860f0c5a178c701873d0c1e000c31e8d251b1a37fa31ec00321f209fc47c88f7120a3f0c3dc863d0d021b6c34d463d800618f46c68df08c7b126432545e391ba) (q (ReplayFast.packedGroup 6 0xd82291c8e11f76419a27cc379080912ee2c789788973058c2d444b7a7ea27e2250c259140e00e437d8589142d09660e7825904ca13e400d84190052160425392090951103e20c919e84b309642708595081e16d42c1842688fb0f047dc440f84b2138420d8419091a103c2e985cb084e1f7c3554427806a297a12cc40f0072174c2e58675245a1f7c12c440f8836106413284e10915099601c8a2684b300d451141358ed21ed2097c97101ba270a096c97901ba273a07fc2ff1fdd02562c98546807f00d450b40398072106412c847d007e099c09a406b8b06164c2da403f84b200e4133847d04b200e420c80ff08be00fc1308f04807f01ac01f841908fa03fc22f8f5d012a3a2c0968531083647dc12c82390072116c00d841d050616e490c8f25093e15bc25b8f5f0db61a04154906d122644e2035c47d0832025407f845f1d1601ac30a803904b208e41328f05081e003442a8eb9088e11f420c845f04b200e4297812f1ec614cc0cc8ed4881f106402085ae825f08e420c812f04b63c92097c8551f86174c2ee8fd520c103fe09680950a62106420d91f7007e11f412c82390072116c00d8f5b1d2e3e4c2f7826124323d1c7898f2f008a188407f8eb510aa3f0c88b811b83323ba207fc621083a0a0c735849f0ade12dc7ca8681055244e4432890f0d8d025607f809509763e5204ac41901fe3d6c01f8f930bde00e408d8531083647dc23e82590472116c2e9840f0036177430d86811f36098490c8f471e263cbc0eb804500e212e47ef849f1cd60a0c0f8885510b221747e18eb911da241c4599061012a111c34e8427068a3e6429787270f1e1e9c7cb40ff89ba008c01c811b0a62106420d91f7007e11f412c82390052185422f8f5d025e03fc25c84bb1fbe3d7c36d825b04c23cdc78281c505ee283413f84a113e248dc1ce83ad093e0a82250c5e506ea0db49438d24825f11f422f8419025e12ec7af412f854600fc20c847d08be3d7430a803904b208e436d868104b63c940389086807f1284097849d04b2148c01c841d0be615bc01f84b704ce3e52096c12d007100fe01c812d093a107412c8523007204bc2f9856f0bc612e42fa8e6b1d2e00fc05786ef1dd2066c75f813308fa096411c803908b6103c00d826124323c4c79781d705524112377c199007117d601c826704b117ce1338dfa8bc7096401c841910d104be24e825908fa08e401c845b0036106431c845f0f3a04bc13092191e6e3c1479284b71ebe12e474582a92272218c8168e930b5f066c7584531883610644068dfa8a4700e420d841904ce47da23ec03904b2106c23e825b1e4d11f620d82651e0e096401c8f3904ce3db40cc819b1db23acc83c8fc51d25099612c8261007104be097813484b3006c011845b0072069e09580aa826b04d47ab845f1f0104d6231845d1eb500e622d85d30b96106c20c82650b5e519401c81350cf100e61328419083616bca3281350832106c2d794650ba6116c377912d0e76106420d85af28ca172c2e9845b0cea1bbc3d5912d0a4611f43ca8239034e17cc3fa87c1007209642308f731ee21c3c2fa82631e0d096620c841b0b5e51948f58265099a2f9c011801b1ea63d8c7b0870f0bea3c1412c85e31e4a0c941a6861f13da16342988573100e429428a45f5806e44ac2fa832310b6248439c40398832106c2d794650b96174c22d86750dde1eac89685230f2a08e48f58be7068a00e47b0870318ba3c12381c4191ec2172c2e986750f2a008c00d825906ce178c19281951d6100e61a28419083616bca3285cb0ba6116c33a86ef0f5644b42918795047247ac5f38023003600e42308f731ee244ec783825906ce3c9c47881951d6517ce20686ee8bc73d8c4308f248b5727940a7947888fb11f4291c5af0836106479c84611e6d11f611c8419083616bca328265034e116c2e985ab08c211f47b1825d240e3c947828097006e218c816912b1ec244b42f1852288fb16bc2e585d30832106ca32845b08f9178e09882648b57172c20c841b0b5e51942e9845b0cea00f420c841b0b5e51942e9845b0bc616ac7b845e388363dcc2d784191ea600e42e9946508b608e4132825d240e3c9c78385e3012d04d638181348b5f09942d786ef0e0617ca377c419083604d22dbc74f0b6d17ce20d841928cd16be22d85d3083610642d794690b56393a2d7c5af0e7628da2dbc419083a24aa2d7c419083604d472885f30a22389422d85cb0ba6106420d94691c9e19d42d787ab0836391c7298533032a38aa2d7ca3d0832106ca348e4f0b96174c22d8675083610742cb803d0a8916ae89681348a4704e44a941a78832106c5f381a704ca10742d54265883610641328e431c8e1174725426588361064433841b08323d5c2308f68834f106c20c91eb1a2d00d629185b70836106401a8265105a377201ac41b083200d40d342658836106420e86ef04ca16ae2d785ab0add1e7620c879c8bc73f1489545b790e2148c2db846908ba11ac2f1841b1c8e099c7b645b790e2178c2db852308363da4230845f1c96099c7c04871883216dc7ab841b08323d4c2f1852308c6119420c8e4310d3099c7ad45e38b6e148c22d85d30b96106c011801b0832178c055811704ca21c47ab8f5308c621a47ad487188b6174c2e5841b10e2117423488691ed921c622d85d30b96) (ReplayFast.packedGroup 6 0x181c29340458b561eec6dd8da31aea41e443188b1205a3a4c6b190691b9e0114757882c82df000c6c58199012e0d3425d8e0f02de10946dd8da31aea206c71744258f76177403c83ab07620d841a687bf0ace15ac6d18617092e18b436b903d0546152421287950bce36ec7478d74892f2f2c31c804d00f2159c2b087bb0ad6103409587f10fea02ac3d8819b038e0da429490b30a9a41f490d80b3213905be1d583b106c2025c1a684bb0c72383c3de85670ac21eec2b58547081a1fc43fa87950f621e4c2e2862b02de125c406416f8e22193c47b8fc31b46187c038816f215a380a30fcdb520f235ca1a6c249047e366204bce0f1bf61c1404b82670cfa1eb41a6819b0fc9179e6dd83231c0d125e026904b08710d366fd8e0f0e0a025c133867d0f561eb41a683b100060e8c19d85ab04bb0ec41d583631b76368c12e8e08869b099c2b086290e42417c33c85fd095d025e04b8d1884bb08ec8ef40978006362c6fd8e0f092e097411c80370c3e1c1c42e85e7012e0d346e188571b5d0d3601b885d0bce025c1d883ab06c6000c1d1833b1b76368c191834d1889025e6e08dad1c36478476d80968bcf0eac1d8909106c2179a42ec0371b76381c6ef8da3219e44aa42bd12b10ae4782383cdfb1c1e1c143dd87ad043d187e70787bb10d237ec70787050f76087c3828627225a125c12e87bf0f7a1eac3348d97127214bc6dd8e071c12187c6d144978e0a19f43d6885d099a16ac24b870708d63d246e7449780060ec41d1833b1b76381c123849690d31774383485d8f7620b62ee8dee8fcb000c3f28d871b1e0c946ae47e59aca0c8c1938d608e2b336c62f8feb199518fe5968b050c173fac592425f8c52097c9b845e78f5611fa028c25b0ca601422eec7090b6618fa2ecc5670ac215ac69b44bb800617ac2f38d8e896f34642378dee80a3014468244a18c0e207a24bc32316e911fe3de9390883b2dc45b9837516f5106e1f28419878215dc7d6440f89aa2342137c7bb0fca439c1dc4265875a0e7c19c40cb8036032ca2a4259894a50343ed424f8e2a4eaa096c4e5092500fe1f2828c806b0dfc202401b84ca00d44bc8259148e093c1378a370ae604b412c8a47007e006c20d85971a1e21a4265426f807e00d44bc83e504b2291c25d826e849f00fc12c8a470aee0f0413280a7006a25e412c8a47007e106c20c848d099a125a01ac03514be093c0cf87bb0b0e4e7a137c03f078215dc00d841b0832107486988d1028a1334877424f8386071c416812d948e15dc51e803514be09bc12788e111d6210440b812c84df291c1378fff1a7109be4b18a47007e0f040d591c508fe09ba096c577007e103c1e08fa907b21d440a2833d067e0c1c4fc84b707c20dcc4cb81f727b226d201fc03f0c1604b442e403f825a00fc3dd825903a6067c250939e807f04b401f45d389aa50922e5c76d1fb5109e2ba802c84df04b4213826f136911fe05d8419229e109a127c5770036106c2d185a70b164bc2097c4d50b4d04b60e68963038a093c1668259148e04b425d88ef003617642e985cb083617746c9812f138613542bb8035138e16943f0941f11c24c144dd8841007208c44f2412f8ba617642ee85cb1b2623bc12788f1025e133423f412f91de096452388f112e20fac25d812f036e3ecc46f922491e3096452384bb12f2096452383eb01ba06dc7d988df09aa4892096ca5911ea1e5447785d90ba6172c2ee88fb0cee07146c9840d132e23c4321812d1d3d23ee16e824e91eb0b3412748f18ba617642ee85cb1b2623bc0978e9c91df4e6421348e78e56524a125cd0b047a092c79a48dda7be2382127c259148e093c26681cd038a258c2bb89b512f2163c8de48b3849a0924719478f8fd619b43d946f3a02222ba127c1cd0036106420d824f21e116ae0018d8a881f16ac51b401b8036109c20786f30f1d21be7228e4908be395a39ec3e308051aae068901e88ff106c20c8edf098a12a4253859501a21af45238a4b08fe21ba2dbd4a30b4d08268d78f5880730f648ba401b803600e439e401b803600e420d84190412289a00dc259148e00e436085d90ba6106c20c86d70b6e12ec00d897914a2289c50f848b07ca18e40b988a311523ecc40981b70dc6035c3458edf094d006e01c8a2708361064246848b0ce6006a2dbc41b0b3603f4262401b883610740cc9481240200d452f87e100350e0e25484ab0b121afa104c209091904be09789548413174c2e5841b08321aac245402d878639e2014c36d077a504c87e40238aee22ca00dc5b70f2a0fec2e5802d00363d34014802307060c540b0820b1d860c8478b40238ba600b40118345046a064ca60402988363dd401c802d0046006c0148891111e22c475c8209059a42fc7878f32841310647b280390b96006c1048da51e2d22ce1e08496910315d4438c3c30ed521be437895509a22882437c4d5099e2532434c0d7099a50b2433c84f08011e3e3c79409277d21961ba840490bb00e44fe485b8dae131a42cc3f524d120b620d841d0bc5201e1ed86b30fa91e761ed91448f1f13dc207c589081d1cee118870fa2ae145a381c3070d391bee2c387e50d664642377c7e511a91b1e1e891648d3b1d4430dc3d9067917d63fb81388be70f2443790668bdf14cc77645e38b3250e22dcc5870a4d16be183853187da)))) (q (q (ReplayFast.packedGroup 6 0x7940ef9084947b13f439d48698e462294434833e83930724517c94d14b6071c4da89bb0afa29348af89dd07ae26c24efd26713610d0652d89f51362257c1f093fd24cd07261a085df0baa1e2452d8a55039229540f081e503be0dec1b189df13c107262be81e303be07244d88a3d10823eec9178d15115e02ec3458a2f13c128f61e088a523b2271a0e4c57d0782101c4af8a3d114a47640e48974947b15f40ef88411f764e5c7e488af028a1c8c19f89e086830f040f281df14b628e44fa8a5514620f844328e7d11462294391872d1f6621044f090fd272e25d40a2834107ae26c493381c912bd28de05d916a946327d41ba8a54945f0f5c1504a2d8b1e4ba24efc39b13bd289e0b593a692d70f941f0896a94474e5c510c1452955287e7508eed064e3b1a497c90d0a191e863d0892f0809285e2ba9272941b01149064a07908247124fec3cd0d2e133c1d449f983ca077c4efc33902ba388a4eec1e503be4b8419d49d593aa294c4ef872f146127564fc89d50e5627721b7c36f1e0527e63968735145d0fc61f883d51fd127c60a7897e932f16544cb42718d0a09c24b4c36d080925360e8894d14b625a40e3897514360f941e489ed880627a645289e590823eec38349cf9f7621041e489ce93b7165492349cf8732462a4e3c1c712e9270e3f4924693771fa49164969929a277c0e881c713a625a41e0857d07ca26ec91780bb22d61a2c47749bba56a25a2298c1e103ca14c24dbc595244d26d61f28974932f1fa4913498f8032009ca0480d4931b3c54783498b81524de24bccd2b064234ba4b8ca1b06da27d24b7c36f06f227a24b1c1850a59255642088a528a5254e3a78fbe929b1f7c916492d9b8e3fa2495c1e103be24ac1908d6d06963602495cd5f0696356a493c96901ba26da491c7f7200924863d58676923b030c4bd491986da5082489c75d2219243e11188929063043c41885a4921b165c6a4490787ca4b1c971427b84f6527a482c4df095924063dd920c91fb13442d348fb8bf6401a47cc831021d23de2c68758831314240c4854891eb163c97148f181864dbc8e248ef87864a8a458c4492901168627e85a1214a145a434c145296921767d985a890af160c41dc4e1210520b64208fbb272e3f5c3e2470f8e1e06a239dc57b029e1cea411c13912a120768ff90dc8bd3028c04e802e89633fcc81c40638bd2018c1228cd7104612c200dc0b3009e006a40dc33f21f25002203d29123690246311904280bf1a1c31681f08067017c01980908217042c20381aa901b12ac8148f0c8fcb0f0ca2847598ae6168a3a1d3971cfe48ba388c83f126a1c1e9178d1501761a2c8b546db89fa163429b46cb87621eec1d1800306721da209bc1770302032a00dc01b026d09de00d82768d8b006c8e846a380365112350c01b25391a7e00d92ea8d03006c3a141878036061a327c01b2179187e00d8e388c2f006c9f3461380364eba116c01b0459183e00d92fe8bd7006c92445e780364d922f0c01b1ef9177600d92b688af006c22b40f1803603c22ecc01b253508de00d82368767006c1d945bd8036479a25dc01b0d4512de00d86ca8943006c928418f8036063a24dc01b2029125e00d869e884b006c35043818036472a134c01b1e79097600d875883e3006c2f0402f803600ba0cbc6fd213d025e03c847b08b248342a64061809e44ba028d0e106ca08ba022c05103e2011404b800307460ec46c58dbb0bd609240308ddf04d240bc47c902d1d26358c834833b1c0e179c8958b75006e096c68c40618006362c02881f1008a07841d183b1103e181c19d85e718bd01460f88045012e383c0018d8b1b76373c12e8381103a23e40cb90911aea018402841978006362c6dd82490bd6065c70486130c9d0e060018d351b1509760018d8b1b7609242f58ddf04ba09a63de85670ad61e54496819684bb40bc69a88f883e3011404b8e0f03e220346e7846d00a3014468c41f19c1e025c0228dbb04ba1c8c24b800303c2362c12481f1103e180c6ff80510006362c12484b71a3212cc01b8e03225618447398d2483e318e46ef861508c60e046f781f1205a23e469285bd1c0507c66ef8639190a000c0f88d8a84bb09746dd40518f761774028425d84ba34640f080031b16381c12482691796203431a881f096618047018dff0c221b6c3408425121a40b40f8c1f10e421762212c0770d8a0a8c12d823284d3006c0018d8b049217ac0f086390f7e1ef43039069103e3b742f08d630702380c30786331d261b6c0cb925284bb0784233846d1c0e377c2508dce808b025c31c8003069a01141348425096e368c6dd825d1a32000c1da83a30ace15841d8856b08da362c7038dcf20d2126424d83391ac637fc1508d3706420a0c5ac425d800618e41348d1900060ec41d1872306760d342338d8b1bbe00dc2f3912b04ba21548488fc320f235d224bc81b1b75109604b8639000601141348496808b383c2b080450dfe1c2421282e105da12ec25685ab808e408a25dce0f008a159c9ca4425808a383c3848097069a000c1d1856707560ec425d8bcb081a04ac02693030332066c1b081c1067236ec0e987e9084a1f9420e44bb812e125e5ca834d8006125c1a68d86892f000c12482431b0505be30b883a808b025c707816f03320112212c7bd0ac21eec2b587630eca) (ReplayFast.packedGroup 6 0x3fa406a89478186351204bc59d0032009c06a809704de251c00c802701aa17340e282f105ee269496c92290e461a2c26e8219095610e44ff93070e5628424a3c1c5129509be4af89cb04de15dc7d889b084df00ac0e4894312a226f496989aa812f43ac20682f70e121bfc37a91fd005628fc137809712b509be015840d05ee1bd437f8709147e26e413789470432253a137c02b081a0bdc37a86ff0e1228fc8fe80978baa173425684ab043242a42b0809704de01b251fc59b23fa17542e6894b236e12b425590a9037a158404b8fe904de0f72496c40d0812102c49643a189aa0e824bdcfb311e924764bd891d0d2e39ba4a3c3c3080622947dd906714a2251a51cc57511dd00ae015895e9463140482691030a8d28be280859708a6081a322d0032581187e3f083d50c3d0d6e322808f08e90d5e1ad8357077120ae09980670ff50d9603380af10550c3e3be830f06c928b628190328ea7049c3a9403d8f5e00f43da45ff8c4617fc131908a9457238469c4a2987ca4a4a513c37b0ecd288e3c18d469443161493646cb8f7a1b2a4c0c3e9144d25be4b7898093d7000c98a49d9800643fa375c6eb1fe1254e2c38952831316640c445f787da224a23bc3d908ed07d62fb81f487670e9c1d9481f83c2207a4eac6a924c127460018d94850f0f14143421783b2085a1a8c3e706a10e461f38b1085570e44155422d8baa08b24d0c597253d267e1fa93ca93230f1c89b498f87c646aa13bc5eb04ed26161d7938a92f30a5c4c8438b85764eca18bc38b062d115e2ea8456854f0f9c15343b3876a0eca096c429014e04b24b6c4df241a43740d181a108aa032c01784351d6d24ae26f90b290cf134426a8b908fa31404458476790ce168a2d6c30d02ee4032195c36d05fe0caa0eac9d5147106fe1e083e50b1e008c20181051f6d00ae2d681010f7600ac1ed81bf1fd247f42069408837f102401583db03c6077c4c289d1037a0fdc2ed85d5037e1f4436b876712da00ac1ed85ad020202ec2c486bd03aa0be4a1f808710c3044441788e50b4d1f4601583db0202078c0ef86b305424e544c743f1877a103a015c1010032009c06a802a84df1e440f641d58c321f6c3d687f6805716b408087bb0b1209bc8fe83f10b364c442b781d5100a21843e882f70056177c9009151032a14ac28648618202078c0f283b907ee0bda0eac58907e2166c08085ad04de47f43dd856f03aa173400c886109323a4428d87d290c3162408085ad04de47f41f893110b361eec2b785d5004200ac2ef88610a1a39dc22c84c51e8242a2430c5db0baa173400c920d22a210e436b8d0e83ab09bc50d83f103aa2184493c3e113e9218613781010f7616b48fe88611fd20eec20188ab118a1f343b38589095a13342d3486184de4c441f883f702020bda3b3c5ad14850fc64e8826f8f760f54204840d1fd2439c13782d3123a350a137c10107e2102420687bb07aa3fa42c487d7273209bc2e6801905ea21840cd81990152276429889790ece507c21c8eb7099a26846dc892b133e249c8fa49a1818626824e9cd691b220c846e2476793b204049e785690ada17342ef876720263b5c74e81051be925e608093cf03be34cc6948979124d2186080939905ea0fc49e783d50b121f5c68b8d03287e13642ea85cd003200ac33a8795283e1d443d4816110c2040c6a8486183c2077c6998d311a7e25e443049d18b5a40924c4c5771f6109be2d6810103c6079420683d50812208c175826f131125be4b789d306e627424ecc1e503be41fa258c449096126e61f189ca8b5b48b43f38a1b038e1f8c08085db0baa16b44bac6d7279e48d22d6c1c7136a16b42d989b90baa173400c85df12ea514c1e088a3114a3ecc42089d90f1627d451890fd147227ac826854b146611242bd843913f206aa4f5c163033206d40d88551035604140818e3c93b317540f085df03ca0fcc4ec81850f120d8a4ecc1e103ca40324ead20d146526e60f7894c87e3067c3dd83f0934f035c7e049858d7a0a824b6c4cd0991250e0e48a3e906707841e9840d081236cc6d88fe88d0b07940ef83d7067101b64f0806d005600640b089d50b9a177c3b48a33029e3b02036c5cd0bbe1da44ec8a5b00da2782152c3c1042b0f942c7811f823e100a036c02b0032058403641d583c2079491b406d9fd60784036839906da23844f589631a7228a2036cfeb042a26141e081e103ca20cc03691d927ea25b491b89ea80db3fac4a187b7078207840ea81e5114622944208fbb1f5248bca1b8d150296051c3998729063e01b40e19237129e27ac8e280bd07c2269c44b86850596085c4dc421586f220cc10a92911f5108561bc8feb12861edc1e081e103aa07940ef814b028e2884780831f080a228c45288411f7648bc68a806d038648dc4a789eb238a02f41f088970d0a0852036cfb3128607544b683e50b1e28b40db889700da0a9405782811cc128861bc8327286a50da419c1e103be3bc46478f20842b084410a883293b3072451f89d91fd628aa4fcc0bb203d271e3918a2092d745fc420839122610726517896b0392296c4fc83e5138d27e62be85cd0bbe1d8c1e0840324e622944ea8841144525ae52d81e1039228bc4fc839b288e071c4b58a5183be21a62be83c1080621a49394a4b8af63eba4eec3d713b92926a1a88ca948f)) (q (ReplayFast.packedGroup 6 0x1c1e4528fbb108248b43ef870714b9228639188a091af3f941bd943490b71cbc39d47e7860e4d9a08cc1190907071c4bb4431a39a1a2c2418e7681ef1124a408b4526d6141c28486ed01ee0e0c218829a836311242f1411990b604642c18a1d0fce20ea08cc3e510b6160c3dd84e10b2a20ec493892d147611241e0945302323ee445188a50ada3fcc2a88fb3108217640d888d702c61b3a496c59108f9249e0e7896101ba273406b885b0b0616542708417082a0f04a2988a3114a2104486829f246a28ec22586d30b22247451a857b113206ac0828dec923b10a48e681e50d6e49ec02f485b90b6297246bd43d0176504483e806c823311241f290390a8e058c0cc8185036212444fb8fb30f56228c08c8a5691a71cac9394853882e10542ad8853109206dc08281aa90b7208c419c9e928a5208e0e88a1c8fff104420b87cf8e5615e476292328a6f105c209816b0a6e234c42990fc8ec71dc41f4816b0ffd1bf62cc914c8de30f4477046d7860e4edc12591228d8b18a40ef41c181e20702351c7230f491a7e0f68ace82af055c1c046859e9e395c1208f348d031a047b384611ef11a0623684671ea9193e6718cfb1fd631ba30dc3070c35187e1f391808c2f105420b88848c27136c769460fa4ca14ac847903d0866140c6cb45eb879e0ea22f4c6a503bd179e03f89388bc3512c9bd413d827a31ac66f873519ed177e2c78b3a8bbb136c26245db9fce1fd22ecc59509b6130a2eac4d5237d17362af84ac8033006430f4567803225b200dc0190035150600c85e8826f006409b405f8032017a065c0190195015600c805484ef006413b453180321b12275c0191d49130600c86a28977006434f44b780321a021c2c0190709061e00c818689430064327449b8032267a24bc0190c2d109600c8612881700643074383803217aa1c0c0190bcd0d0600c85e0853700642ee40f1803203c2137c0190975097600c84b684970064250423f803247c20c7c019031d08f600c849a8423006424b4209803210920f8c0190701079600c825c83bf00640f8402f803200ba036c0190d0e18ac2608ea4805719b421c40218b124a0a00cc0190bb617340158131025201b416f8383003201b40158131023a0b54095802103be176c2ea885a8043006403685db00560b5408e81310baa008436b946e83c33d641048f8d08da39320efc479287d01b60368992839715f4477406d803204ac00c81310032047401581cb00da08e42ed85d503c2077c0f288d72642131c2548f491c59079601581cb003201b420681e5039e1fd43dd8fe90f9e1f3448241e583c2077c68441cb83be07840e581e38a823c8c781823d1c8107569908038839704ac00c41c984763cd204bcf4f1e4608fc781402b805601b609480188057072404b806d003213ac0f081df025600ac01389050de24c820e4c01909d601b437a93210dfe04a4482409780320bb44c9406d823a0062015c1e103be1bfc37e80278496342c77c82451e310066036801905b2286c03680190da200ac4da895f004e0f0c1688403114a21044ef402b83c2078c1fb9386804f00ac52d40198056296c4af81e5012e16740e981c9149a0754015806d0bb617340f080190042077c013840d0812102c16681cb04de1afc06a891d0a82495c05541e5838a072450d41d580da0b4c50d41c9812e0fec2ce806d005607940e981c905f64ca40ef81d513c2249c43441d587f625c41a041c98056025c2ce83fb03a601b40ef82cb0fea4b244ee89e112de273c96240978056072420687f50392103401580971286285204bc40d0056025c206802b0fe227744a641c98056208c0e8806d03aa0b2c14d82110a62159c0ef8d910bb617542e685df0bb207244a6876313c22854508872d1e35159e03685db0baa3c2415f9234842301b4165802b03a20842298c82303a201b40ea82cb03c207940ef85311e4615040cc819b201a1a144b7453180da0754165823b047a08fc2ea85cd1e9e390433b819b0d0a253214dc02b03c227446d982110476371a108c1c91305075601581d1012f07244d28a0b1296498c50a406d812e01b416e85311066272c4c9821113e9072e2068dc5125901b629889f5005601b417c8531012e072c3fa91fd1046286c52d89b903ca15d49398723224e26e41e185751396257c52689e1081e25c414d858d1b8e07520e5c02b039514c6298856703c2079495c4531812e1034204840b05ba14c40f0819903be065434289471fd234244e9897e928f07840ef856b008a371c6b593ed0a8227c45194567838e176c2ea897500db025c172802b1436272c52d805b114a21047dd922f272e3f2468a80bb028a1c8c3458a47043201b2137c5610ac63fa204bc95f04de102c204840d0056006401380970ace3fa406a92051a85159e4cd89c50bb617340f08db313a2371c11d897d05d61afc9fc89c0812f025c2ef85cd0bb617546c9826f081a1024205894703c203744a7892d1fd2159c0228db313a2136411d84c912ca0bac36b494f92ce006401380d50186350a4a3cd571ab23fa2137c0970056074c0e5c1c91435025e00c802704de253c04b81cb05ee252c4d28a0501aa160427992290d1612b20e5c19f0032009c20684090816072c7f480d512a2251c4d5409784de025c4a7c19f00560064013895b142a26bc20684090816) (q (ReplayFast.packedGroup 6 0x16948df88df12f62bb24a9c4d1237d1b5e1eb819f060e05f41fa90db261a130436b4349959632cc0e2834886fb190c1be87a4929b4b8c3bcc779238909361268e3a924b0f3428a48198b1e206447a434999d60d245a1491f8856129a476c3e1191920ae1f28b428b7f16fc21c4005800a20aa1b2c00506c91d0e0028742842f001410b4803800a200a008c0050021202e002880a8ff700143fd48bf800a22fa460c0051181170e00285c291a300144764809800a2022162c00505892286677872b19b920de8b59161203d1ffe8b5901f002a45823e1c0e90a0a0d023b9c5b31ec91cee20f8512850f3eec3db82870f851ce602d8c328e6f0f8c619441b91c223ac1cc9422837f06fc20d47079866241c659434999e230cc1a48cec86df07a41b7461791963f3492245c18b123f9c35e856f0e2e2014256808b0c0e3a442dfc0170a1916eea0594088a2b45047fe875888e70f8c46844178d66166c3dd819f1fce162498884dd28b23a54303808b01a60e0c13b8439089642a220ac8a50fc9104e4f4805a8823019c06f82079082081a1cac8df0c5d081e00283cf0afa4e5c0d58133007644720d8c585019610d425440dd817649ba007c19f2419001606e800508e626942bb8411082e287452b83c1001e28d438387ff14ba070c8a88961139a3ec41f189b3080622847f3400f800a067c00787bb0b0e06c47418a3a836306c40078473143a0f0406e8a57134a15dc20b84151c6243944a688eb072a0dd44de41b1801e1eec002819f241a26e208cc5010361003e239811901ba1fcc52e8005033e104c007920d008a11246f440dd934a15dc20b841501ba293c10389b90a2a43943db8a5d0fba1cea103c473143a0f0400289a5040e28d48a889cd07c6434c0a2895314ba14042398a1d134a285c29bc723211d081e06e8a4f000a166c2398a1d078226942bb850f22a205fc0e189cd12c20f8c7d7840321a626cc4528145029e137435a884113c606ac95480bb25e6067490e84ab04ee157c2a6820681bb11cc50e83c1000a269406e9151038627344b083e3080622ac462812e81bb11cc06e8a1c8a2b11cc50e83c1134a14544e683e30806434c45288ab028a231429b8d39147514de2398a1d0782254c5c08a5c8a2b001407e851514ba1eec2398a1d000a067c90680dd93720f044d28577082e105406e90e48a2b00140cf800f241a24340224005800a25da239c00508e5003e4dc89a50aee003a1c7c4d9086103761ca8e78800b00144d2858f0aee2974007c7b70c2e23844994005801e00144d2857712b60e3c2c785a311c221040d4814512a6295c4758817072a14042c38e0d0a521d744f19323081a2872007c9a50aee0374007838f12b503764d28577072a256a007c9a50aee163c2d188e1108206a40a2828d02c6003c0d78119081a074c4d285770b4623844638411082e287451a894d0a2a144c4f1872307b245944fb8373132a02940ce400f934a15dc706895a800b28ec002850f134a15dc4ad858f0b46237c46780dd0f82170420b85bf0b76104c29b85350ee6249448f873714ae1d3c7024005934a15dc4ad838f0b1e168c47088410352231c46f88cf01ba1f042e084170b7e104c51d85370a6a1dcc4928837123e00141188a34800b26942bb85c10822003c00284170b76054439c851281bb03744af8707934a28743838a3a92bf26942c780dd0aee256c1ca828d02c6168c46f88cf082e104c51d85370a6a1db451a89f7133e42344f140dd934a163c2bb80dd1382280c4af894c938303744d2858f0a6e15dc4ad8395071e38c447589bd902e28744fb932308ee278a06ec9bd134a163c2bb895b23860e544d991db01ba0b344e649bd839a25824dcc9a50b1a28ea108d2a924621d44108877f0f5d14564d28231029e210c46485148e77105c51a85890d6200e43e987230e76278a4dac77f0ef6077a4d8c0bb135f1a2c48249ab8f76067c87484dd26221624358856f094e141c284805308170e0c20549a781764c42296c1850a5a41ec9aa8a30934b0464522499f882e216a1b8c2ff06e245fa4cdc6b90fb5264e2c2894e9307112426c8b4492ff028418c809b005d25f62788e7692eb13648e6401b8a0224349f6801b1ced25c622a948092df213487e496d889608224b3c68b14712596a0c848b08560e0a28ac411082e15cc28a495f86ea0dec4f7847713ad256e20b84150b1e4392383ca350b1a104420b85730eb21c1c4a688e10f3251224a6c417082a168c4a688df071e22624a5c94b206525463918fe6929b105c20a8767072a43924a5c505053523de2438f6c904701e4a3a854c8e0f105c2098535200223da08cc119104511ce0e28976823304642398a2489073eec4209397138e3f22239c4830b2a04642c0894d12a21f8c0228473129e28d438387ff14b911ce4a689510fc6252c52e8473147525464ed894d929a293a239c57d08e5253e8838501034606844a7818308aa45324a7c23d23ca00ba4a6c7070c82252ca2984d3115220bc40986e90dce1a2c360916b134e48d24a5c1cf12c1226e3ae8fe68acf04742b344f389e6160435887e3262251643e9885380a63f1a239c3c30f6e104420b8413082a0f942c888531136226444288bd107e2134239922f020606da4a3c583132d250e3f19246924f1f7ca044707838e295c383945312ed) (ReplayFast.packedGroup 6 0x74c0fc940903c207ec07384cf15362b0c7f58ad281cf07840bf886f22a207e45648f89074e115425984b51f3e039c74e8f3305522a247f58a9083f316740fc81d283f72aec54a8feb157907e60bf859d0bb507862ce81d31336165c0f085470a0e15b42b5855f0a9607ec24c89c513aa07e431589828933165c265923b122d07e68a8899b0b2e07842a385070a9627bca0489d50c56189438a8b4503f2126434080a105f107e60698805009a3dd472a84671f3507862ce81d30892011422a845303f6266c4f794090b2e45440fc89f5031227a424e85c90e3a415c33a84390e2a127c25a819b03c1127e990819b093e3a7472a81031cd9127622a81f913ea0624224845313de50240fd849d24761e2a0fcd151033e11240228453133627bca04854920de27b482b81f9093b12d43bd41f981a607e424e932093db034c22986a913da07e20fdc99b13de16740fd81d3074f165c2a3856d0ad6157ca0c886f281245444ea89c5121a0e9c26549d58abe1aa406981f9100a50444ea41fb8b3a074c2ce89ef133627c4224804508aa165c4fa89e903f6127ca04877b8e2a13447c443a79f1e1da401e871483f721bc22a89f503121dec3549151089250241d384ab096a07ec73d43a79f8e10e409387b483f70e6c1d382a105f2098c0fd813493eb0a6c4de49f190de034c2a4877b0d5227b40e981f9a2a207e473d49ed8d52034c25a84bf095627564ea843703bd07e61cd83a7054207e417c454981a6165c4e5854913da141c21b86a903be12b425989d493df16744cd85db0fed27a60d093da8bb7176c2a5886f0b2e176c2a485070d5215b44e591a30892115402289e9137a0d0425a89c51ede12b24f4c9e903a5176e3d385da93db272c2a484af0a0e1aa24f4c0d30b2e067c3fa86bd1fce3fe485c905c9337167495d474d87b61d344cd40ff86da03fa4f1cc5f029e332a4dec9bd019a00ba4f0cf2b06963cfa4efc58f2441277614a8f0c93b7138c99349d792322cda4e9c67101524a924e8c9d118a6330c39a8ca893a332ac62a872b1899273e4769480939b0ef43b549cb8abe443a4e3cab915b62b649198ac88d77080c95586ae8d531aec35481de937b26f4017424d849a1a1247cc8f90b4d0cb6001832c938b0a6c28484bd290121be229877f0a9507061fb81c08d031a0443749c18a0212dc4da8433295926f613480b893730c341b049b3a8fe52024c4c185222123b60c188ec8c1b112483d426f84de09dc330860c92d714042c2915c92331cd43958b0a91db05e401740f789c603da415c707281205d239bc1c508311c1e20684188c5b040c740460f84464eaa2eec6a50495115e1bd896b248510665658419196623b40ba84570e0e2464415859516862fe41e08faf28a61cdc2a888a51f72210406b81a50bba48d40a2862d0da60794307470781862fe222bc82b09b616542c187bb1fce1af48b584a70176034c066860712321d1c04581a10782100c45288410e0e4cc422b81de8e0f2d0c38385512879246641583c10806229466e8841262d1cde06183c10e6e30cc7d793d9131e1554452868b10824cac0d2831b18cd244600f845891db071c20cc41919d5200674a84248833074c20c8cb310022b2c91c8c3313122fe220cc80102ea32cc16887370d62162490e80bb083120064008cea863721e41de83e304da0c6ca0a480199da05d456584d5136620045fc84d50aee06fc4888faf1686035c86d88ec90030f6c4dc858928121af47f387f7100252943918cdd18ce06fc48c8b43259232324dcc3db0e6e502435e8fe70fee20043a88c67077a100c4528841046233724d9c175159647242bb91bf0b4a2f6c47083db1082502435e8fe70fee20043a88ca30462313a4d2c38b0591267e06b90da932b05c44bdc3430021258638d813f0a191ae635c86a703bd257e26a8577103108b61e381aa82eb33c40ba81d1045922862e490c28e73181c820421d8f5e00f410e87b486931a2c402422d82ea32cc1e181c7105627b20bac17507f60d220bacceb03a632cc39c8acb02ea0b444af92c911d905d6659873915961fd40ba8bf924c633b20bac27312c20fdc1e180fd25924804476819502ea28e450b84030d161c8c45288a126622104847852b245e140c21a8433017608b40ef496195960f0c96488ed142e100c39188a90f5e1ed440992a10c721b0467684d50dcd1ce667583490e72074c56589610e6e257a4b0c73712c20f0c20188a5108248bc05d8a390d16086466e8feb18cd25861e18403114a210491780bb14721a2c50b8961043222824b0ca390d160f0c20188a521a6051450b872307ae210491780bb25e63d148a58309061648741c1829b09ba4c824afc5751f5e2fe239cc34915961ce445588c5025e33b2460c6bb0ec10d261a48cb305b233ac56582cd038a257c4b0487390e623024b0c575290e1694470884124ce2fe24afc4d519d9256e91c81d286930d24659895f038a33ac56582e512b62be4a428bb892b715d41e7948712b6133426889610a2a25ec47a884d140e2fe24bdcb3108622c9a4b0cb3f12c22fd24bbc4dd24ee36da4afcceb159607144af49618ef223d24afc2e5290e257c5dc92d9237e1c8c268926b1851257e2ba895f09a2256a4afc3cf0aea257c47a884d10823eec8e287c517ca1c8c935495f964e2bb49dd926a92b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5439f8315070e225441080011cd9024e043852f02f2389c0ce8161062a0e1c44788951d7220842208093006e3c2a364c90d002a093c367807b0abe4cfc0bc4191a6d24b543c183ed211a064213bc4370d02002417282dd040608742fd87a904ee19e412784530c4618a42af947f00f64e3c0f18297267d1ace26c86a923991a06340800905ba080c3d9878326d21ed421b82e507a61acc4f58245012e012c1479113065e243485b918c8d67112426c890d0922035c04383568d03080c3d9877f0f6a165c34084b70d0b1efc4c9468180120b7410187b30f064da43bf901d086e0b943548681271e072404b827683930a3c14a8ef72202012c40280b9139d025e04b81c90486092477c468185ca0b74126c277048b1a141268e41048a3c8a2a7cf331e9a090c7cd41c983923c6221bc1c500110d5e2bb948f106213545d3434f9f66237c499427790ce15dc571881916dd09be2cb8993216613147c7905700f2153402f834f015509a616e8008826b407409a42658c1226d2127c7af0f6617ec127407b9ede01ec22a854a849f165c3d985452072114c33c4203881a00220c8c7830f5e1ecc2fd87690ba2093c96a830e8317343c0224055831609a41ab4009832200242ce80548323064455c859d03a609bc13281910012080c268854f1941080e13782030e1909be0c88ab904065024132819104ee32b4662849f198d0996132820304de0022132c191157216740c8827704ca074a13bc4d519810996101940900124aa40c883d7221605fc3bd886f290227541c083a5198e452c80c420384061674987420393de00242ce8203270605743f992f325521a02101c00913de1e44885859d04061fcc35984dd26223f9ca2c80d3019a15047e342038f22442c9548203009a099413b817f0b8a10da35dc58712251956245804d0921178e1eb8fd88bb7157c25342778b2e09dc1c1845301cd09be97a92a904de1dfc13b426f8f5e1ecc3aa865504ed09964b58597064e137410184391f8e4ee435d4203a552165c13786cd08a61c2426141918b3a074c8a881910b3a002402a81d30bb6178c36487752812153c1eb80450f3a2b2456c8adb200e4f748b6820324e2051413247758d9206442ce81d3082e1fca364c0090b3a074c0c885e3221605fc3bf8437a5521b2413782030eaa10dca2583808bc706442ce800903a605fc88589cb0a961ad490e845501a627d20c8c5db0eea1674004805503a606442f187f728124f743cecfa315922b643958ada8bc7167400485e303a51dee22a89ed13e91dd62ce81d302fe002488590370a96141c22a845313aa27d237ec6310c4a1242364c86f04ed176e004859d0bb601562c2850103a6067c2cc91d30a0205740bf90372026423c02a86fc8d0328bc13b45db8b3a176c0e9466187c22c52325c5570eb1176e2ed82d10012192c3308191a47613040c8466187825264201419187ae0c1c1fa8191232e52341c0464b914a21047d481450aee50f405d86610bb6002435a84dd0956153c32546618bb600243f3949900120f0435a832709ba4b2c2bb943d1f5202ec0a284ab0c97440492c45dba2a2192c1e080090bb6526442f80090bb652641e084030b3a1fdca0486810cc1176e2ed923a8d0304bc4528fbb19fa48cc67f4661825e3392325c0090bc71f9ca4c83c10806229442085e28c6f189c2a545e39f5205142bb943d01760024954817f10de1aa47e592588bb703cc07c83d722161304017820101a63d1419c925906161af4460454f89c611248a8817f05c2178c9f98b450a964bdc28381bd288e245a2a4c5890a6112ce452873c893f406c764449d962e08c45814499a43e1dfc4e043a7886a0d3e06984aa864b32b41188c56845f31dc1188ce883f731d41188ce682331f74a04400fa56619bc9f040098b3a074c00481190b3a003c0e940e789ba130a007c00f0013022407384dd0d6a165c0cf80090892260c36486cd02fe178c2a5855f0ad6247c275400981ce105c0fc800901ce105c3b282d109ba1ad42ce87f3064a274411781fa864b16743f98765069e0e9c7d1872f06490e9e6738feb1a010d3e3b28c6518ea31dc3958715045f13447c8400981ce165c0048585064e01144a7418f8d664a12004c59d03a60024073818f03f2039c004818f064e13743bd418f85a2165c3ce8c89100e157c3a0827707061dfc32a84530c6e153c04082e1032208ba004c0890012039c0cf8a0d0892138c336818f085e122a004c59d0012074a193c4dd0b2e112433689651305002607387dd03f2002407341fb993a312c7f58c9e81ef0d3c656400982fe03dc3ee871509a207ec26e800883f7137437a90a880133cfc0fd8f8102fe3b9416884550012157c4e591d51e963cac17089e10c950c9638a84d10aee31946188ce907c6466c9398325064e522478680bb28c50d3e62b8feb198d07e60fc8ac883f705fc43787ab0cc240dc2838276801305fc77280f7008a06bc0cf87950a5e3cfc004906f1f0d00261a78775107a00220c7c4e30892165c07b818f01e613120f0c597008a264a073c0e70b3a078408c81d283c316740e9800f808a003a073c1e101ce07eca0487651f462a5c5628a9d05533fac56b417982f2060c476826927ad07ee073859d0fed039e2ce80e703a507e65508feb15b5039e073844903f205fc1d340e78b3a) (ReplayFast.packedGroup 6 0x3ac076802f019612b4254868b083e10d402b855700b231bc1ec93d911463ecc0db8c3b0ab209b41a890e31929155e1f287d90aa2155c61d8ce304da08c40a788451086210443d88c9114a4a5c28c832307f91f661f281b7109a210411881ea8d8b165c26f892b098a080c22a87d883d709dc67140a587ca33ac4788c9511820f0467583e50b1202941ec8477060e07ac3a88703294a0cec0a2868b03ce4f64452884110f206a494b857b04da30b20f5c58907f61fdc3eb90050e461a2c61d83e527b22294463898f19c6137c05d857b09fa458a052c3c119d616441f28c6f014a07ac9ec8c3b09be1d3c1f28589114622947d981b502c60c6c05d84ad20fa1774352836721be1b143d8431b908252440d28555063517762c484ad20fa17720f5c3e519c63f8c11840a599f233ac1f2859127b2228c7d981b502ce019c0b18c6f114a210411883fb0fee035c1bd8c3b19c6037c26f88f3014a08e417940a5948204045d180a506ce390412a896503d63c0a479cc3b07f61fdc2c488f3098e18c484087d70fa61a2c4c780bb24de52da4cac149132923361fd88cc825b18e4096820c93273ed40da48cd9326233463547d9819612b22a4c6b70a9114e629c87d92519272e13c84a093830c1c1f982230a9e4934a23876d02c64e94675475382a61d4a05bc0b72895113e227867c911f0f04447499b813200ba4c9ce3506f62e7a38cc4e5014e1c62195c14f06551c66224871880cb11c40328965858a47a24a7c15302b200ba195c72f0655244e92e8c6e921f15f48af48fb84ea45ca0fec1fd005d23de9ab823091e34304a3d48dd89fa216a466c37f16ed0776126815083b7076c0ee8896918316449a54201840200ba182c305002122562f384c8905b0f3c416488f84620de4851455d8aba45e238cc7191a1d1d0e099874290cf1cb41bd8ff4806300c4466485f860e3eec42092988f5309e43d4484797ae518460c483d875a0e7c19e4829858a20a241cc771162920c626785a686a70d4c164482b818a0d92411c8dd0b4d1ea61f98ee08f3f3ffc9124769908e46d23aad2f5070512263f58f8886b7134c1ad43338b1a1222101d05704050cb6199832c8c1f0fcc307475387ae45a2378c47b11ed08463ee821087db0fb437846cf8f7a28b2330c3e50cc11a16000882a8c3b11ec41145a18f5223ea2a7c3f3121d12262b985a088db0f949744409879623c219bc249066d0f4e124910486b30f8c1f28afc86af0f8c1f28b0084df0f8c54942698aee0f043b3424f87b207c43eb424d90720042120c3bf07fd082e2cb89012285080e7c7805e83930f1c81a4063a80a06aa004c46d00c5000600482cd00120b9400041918c4e1512084cad915b62b2403ec3cf0a29015677d8f96800301541348597000234149b481852299000610180550aee01f400081e10fa209040cc824480fb080c2cb80550a0209a4517824f0ea61a140c84001800209a453b405584d2015400483d326d20fb40c293691a0a0d6497b854a80ab080c03e800104d200242bb8a77021211241208245012e066405188b10a9601547c790590b5e082a084c67d0a9d01f61019409039200041348009040629dc2bb83d3081204240cc88b10abe15b402a807d0d0e122424384a682130004134810914ed072600082690012080c53b8045043a07e43aa92a902121b3c0cc81c910de1aa45c98830848311242cb82691f1601544588545030a4e1202ac44900120714000947f1a1e035c2668a7100aa0fac54941c98d9e09ba0bcc6430f3d049e75f82431d51042672a8f3304823d3203ec7b5012e05e43048127261901564ef8a7080030024166826900aa260c48682c701ae112426c800905ca080c00081c50e32021c04e8f6f24de01f482b8357012e0a5c99f855f1162187481c407da1b2042202ac59704d2002402a86cf00fa194c68284ca82df090c0b7407d801209a402a86cf0b2e01144c981c505ca000433e8203281209bc266807d012e0a5c0e4407d8aee169c4708fbb15c62eac40c876880ab00241018045038a0b94000826907a620f400a824d231e01f468d8d0525ee015241ec1c505ca09349b481851a0a0b941e9840906b1093633e824c9063072404b4821830625c2220c4410a95015602a854a889f113c33b480991da22c2403c8b31cad1e7633281de8d0f1a1c3118d8481b7036c06c88088d9308ac364477b8e5e2ce21acc5970a96151c4d983590c6615b499d4775a83a42323b4cb6d1d922da22dcc5010b71113e22786250a951c66248848d0bfa24da386c6ed0b2e276a33fc5c90cfd1b3e0e2938e8d931e1c1b346818ce2149e27192a48883141c3c54049809a0124293443780ea01e48a642778b2e264a132c19d12e208f2000c009059a080ca048000832326d425b87ae82f31ecc13287b4824f1c64197876880030004280800905ba0b943408203049e049c86a93e4824f1dfc09386788127114c3118b44800310dc340859700120b7410182770892196ca0c819109b2243435480010126042624380731ede12aa049c5970892506432d86a909b210dc00482e505ba080c1e981e3052a1b24a5d8e5504823cb40848e5c800309dc48680d70012080c16e84370d02196c0c882e506ae13642248087091a24347e780150b2e506432d86a908b60b9416e879507a60fec36494bb0126)) (q (ReplayFast.packedGroup 6 0xfec17b46118b120f6498e9311276a1e442d5880084331d7446a93b50fed04be016812f15b60f0c2bb83fb07c6100c50b88a511561c8c7dd88c51c62106410c89c6825f14c409744d78b1a51c2097c3e30782100c45588c5005a04bc2ba84d71c6205d226bc3e3025e285c39185750782100c4528841043211cc469926717e111ce6739243180d08660ae9362825f0f8c1e08403114a046642084d6805b00b40978119268a2a8208cc12f005a04649a28c0e82331a142c683e30d324d1408c8c70825f00b40978a9315421d441ec83e30782466c2018145114a0cfc43c81e7150e09b49ea9296825f0864016812f09aa0cf62bb8bbd1f5e47d44cf9498825f0f8c09785771f5e2f1a097c75107b20f8c1fd8699233616340a28419067e0cf4885817f074a04ba10cc219152608640168611153629e43ee83e307f64f64455859b1356231423946118aee2b541e083fb0422185c20c4219805a086460780391879086601682190aee0f047d8873d1786229442089a728791026136840884330f8c1fd83c123361cf40a288ab118a0864239cd390831086634e8309074a1d4419f817f025f06740258380805b0864016812f0d0a16342398a9f151215d41e1861088e711cc607412f843200b40978a79153e2a242218fcd28c104be10c802d025e30349318bae825f0f8c097857522be2f1a097c3fb206a1cf44528841238a2f12016c12f0d0a1b5c01644738b1a11ca34cc5770d3100b62c694990aee00b456d86998782103a239c4d5078215dc239412f825e310c5de9263152504be1e083e3080622944558841118a135c2ba915f025e2a1a26bcc09238a2b6a10cc219181e1a6436b86852932310c1e1857509ad1a665498c430d3205d42c6870fa3862ef234cc5750fce52647d78bbc87271df41c946918eae0a24a5387b50f5e0c2c7f046178b1a18461f18e7884330864298c5310d0900b62c6802c8a631634208c3e328e108662088aa10822086456a44d78b1a39e210ccadb07c628e43458577282e100c45588c5114a21041fd84dd287a21a405d82190956440469c83270831104620883fb206a1cf44528841238a2f1a208c41107821cf4452884119fe499c601441187821cf445588c5082234e40ba441187821cf4452884107c625ac2bb8fb1287a302405d8a3910d21374193868b28c50cce0fb83d70672449c0a2872306650c7606b93c280731f742c48038826f04dc0aa80ca814b14c40528cba860316146db8f770951084e1f2805b114622947d981b7082206d2096c3e5121d0296637802919f6070c93e812d06020ef416780a5114a17cc0688fbb0426338a096c12d24fa0c02096c12d19ea49f41de8403114a3eec833884109be185c68a922f17da1a2c4854301877a0a1a109c585135e3452096cc6f038632ec16d82ed05ce00a4818927d04262d7c5d0812d050f4f44201412d96d609b40148ba10f6e17cc0528b97114622942c2889710f23eec096831d1f91084e0148cfb06f20b6c01482e7206202944528fbb108249f42f9821317da09468a9897684270de493e87b705b600a41739031014a22a443688a510f2228c43f84f70db204040f4870f04da4f3414380bb0d161a4434c880d04261bdca0a830109ae230c45f421384260ab4308825087bb005c009819287730f741dc453185de14c2385d4971c95038e09e8f5080a301441b0406980d220a40714029845200a22eec005223508a606886bd0b122412014c02917fd033e27b9311070646b4065402b817200ba014c1c3005600a4358932b19c615ec9cc8cbb0b12529467c927d019e32541ba89a72911033e01583d900521ac49958ce30af64e6465d8589294a33e49da8723060e033c675910b030a4c4405d80cb287a08a44208c3b04832294a3040cfa4fa2d2c1df84f709fa17740f380cf06fe2e8c4e08c3b04da518445288790259033e2bd948928ae02ec45284ab118e1cea015c02904821ac43ee85890fa61d04a5090e909ee4c442538383019e00ac385424197fe31bc0e6802905b633e41208c3a8e1f0b6c61d4155861a05548ac4241878a00a465d837b048222944d3831a87ff03bc2cb83fe8bef0c1ca208677273618942fb45dd8af60c1c871833b028a1c8c387455789e24732014c1cd005232ea298c40d229100a60148bfe87ff24ac2b78507092d0dae1ec94a5124504b694b89b1050902961ff8c3a805300a40e18b4a805302941f283fb0b120f04014812d27b22294420836b0b16154426f80ef125606ac26286d30daa02ec127853120fa1fdc954805e86d70f9409693d911463ecc0db81b5114a210401480a505460f040808a410d76338c2bd81a9035607ae099814d06c904b601480a518de1eec09681ea805302941f28589275200a49ec88a31f6606d40b18ceb21fa32541f9830722220b549bd889d04561d44840412d87ca223c16a8ba280530f949a580d7014a04b46758c6f00523252096c12d07ca4f6445188a51f6621040da816318de0b545d18ceb07e60c3c26f85890462338c0f48129095a41f42ee926f2306125c1b58941131904b61f283fb0fee4f6445188a51152229c7d9884110da20440da82d5119a31bc16a83f30462338c09681630b1233e45d187a503d21c8c12887d7041e0e741b0435193d21b12052c0a507ca16241e087bb09be165c4f486c501ae) (ReplayFast.packedGroup 6 0x3b4075894f019600bc19f80590951108626a881886071c9427f876f06061c4a034c53100d210843668cb2840f15dc1f5858f051a476c2d1806701be23847dd8206884314c4034873b0d8a1b342104557825a084a1c6c8511f66220c451838c884314c42c78421197e32f41e78515079e15d450483eb09cb163c146855723b510be280859708921394053848d085e202407584c4876f006c1db856683d71124053890d091a03b407581ea884316743fc853107d6163c2bb828d23b6168c03380d701be238408084df121a10847dd8c9f13f6081e46582068d9b0fac38f43518b2e1eec2c483508d8b14c4034873b0aee16243dd83eb23b6035c2cb8350849f190426786e880d300b45a1802d0a621cec1278b2300d22d42357c01b06d70edc13b406987c616743fc85770782466c20188a3114a22ac43f88411f762314a1e85a7099e0dac03485b79c16006a1b5cb531656457c38c82df15e501a6080806905be1c645969233164901a61f180691672457c575406980760f8c919814915ea2cb413680bf13061b04034424f805a1cec5a8910b0b3a162426f87f706d61b1434586a501da03ac12780cb005e114c2548b45085a1b042db84cf165d079e2c781e70eb114c6607803f807e00b4366853105ca1d0c2988b01187a07342c785750d0a2a4c26a85a511be1abc7d990fd183114c65de87430a622c042c781cd152646fc96c84d10e4649ac61545318e862c040e687c10b1e14c23a1d40318851ace26e92a90eaa42ca0b4c3e90b1e15d42d1828d23b623840b48841040e02bc917462f8b1a470a0f3c57707ca163c46f81e711c107ae216802e83cf3ecc420919b0b5206dc0f5943c807f310401f81cd005a079c01f8b010c5e1acc17286850aea38c446f8fb321fa239445e88e11f7621041e883cf229606ac68a8fc905ba0c1c05d868b0e462d9460b8a8b248250046088741883e0d6a359c6850aea38c446f8fb321fa23841e88fbb1d92452c1838c128c5f00b40f3803f16020f4431783cf02ba163c2ba85a311be23847d98fbb22961f14183872326c61e92317c58f0c5e01f45db462f8b1e0f3428a8a8d237e134435946118c861dc41bb87a2807f00b4580803f184222040f3403f805a2c0401f81e70786163c1f283951f6616a40db85150aea1edc2d188e110821bdc199403f805a079c01f8b010b1e15d42d188e110823eec1e781ab1d92306c8b88d14807f079c0168b010b1e00fc61083e5084d10564208414807f00b40f38b010b1e15d401f89bf183e0f941e183950a2a3ecc2d481b70aaf0ccc42088e10c5d0cce0338743035100fe01681e701122c04080858f0aea168c4708fbb007e21c43e0859d0ff23b2468a8c1b0d160b7c2ab8b670cfa190c7cd403f8b1e15d42d188e11f76110c42087c10c2226641e1884b007e06ac03380af040d079e01686cd1602310c9cc81cd18821e6c2c785770b46237c47088e51f662104463881303ce1a1487e8787187a306454984fd09aa0c1c1998b6f0c864554373868b0d821ebc1c481ab035202ec0a286c70b121d023d7c3d1036a06dc0b180d7211a16bc3198d0521024c143ed41e78b1e079a3d2c58f14c6470c5dc90fd17611e6e0e6858f0002079a0eec03b03b91e1e60c847718611b3601686cd16011df61e59491017e06a401d89948e831c8c8ee85128e7700b4044471f8b1e51c2387c1850f0e0d9c31a854a8d9b163c61283e528e11ace618838f18551abe47083d1255d187e01d83648c23308c2ba880f183e110c5d9453195262ef461e83a11885079e3878a92805b079c01682af838a309210dc21b055d13060e28c56881716348e18bc286271c7c18941e7838a079c0168c568723470c5e243498aea13542f585a50d16238494a8804863b13548fa42a7a45e345405d834884231b3c35941e7838600b40f381c50b3a084417b800107ae1a1415383f5060e436c0be90ed26f613048b390ca854f33143fb878d19061dc47d242119572331420586850aee38c446f82e1171a0a9c1088c82854f1dc4445887f07220c74445887f06ee0e44153861e88172f8c8e2884111c215dc718841905e2169c26684d113a63282108c3f526fd079e0e2802d03ce2ae466084d50aee08445f180012392169447092ad268a331a108d2630812331c34583d90ea24f4a0f3c02d03ce4d74663868507ae34e44708841229648bc1d6830b061202ec26e86b50d5e178c20541e795722f8c1e5826d238a030c422887b050a079c55c91c51082238469c84190422331c96c8723067e512c2608e7a863b1b0418e44f189ba0ab407344079f7621041e7922f272e1f1c05d81450d16206a19ec4ef08610ac626a879b2389006e906804509b2006c3e8418b89ba4834156818a805b070c016421987b20862156c6cd0d9e0e0c1048433278909d6278843082af162435e836a825f09d405c4069855a0ac40ec8068805b04bc607812f152604bc01681570e82166c0cf833d09aa184461e4157825e14c40ab868507ae34e447088eb102e00d44328c4316de30640fb885e82af15dc5de8c431f5e101c96c83df29320dfc391872b02fa2dbc99a8157186114c60168c41025f04bc5508531025e15dc7d88bc6825f1cec097802d0e83105c2ce80010b361eec0cf85890d7a50242e0932b2362261414c473b825e067c2cd86110c2f))) (q (q (ReplayFast.packedGroup 6 0xf7653f8ec915050cbe003817b14de29b41e784248573033c2c78a6682f701f40bd858f0572470c604432d84ee05d2194c10329250ae62c78575057105ee03e800702b205ec19482d909710ca603e815d05624eec96142b1800e2bda0bdc5770562163c0bd858f0573168c47082b79f760ad67e48723080d0ac657491b32385046608c88e083c70c1c23993fe82f7470c5f0407d82f6163c8e1858f00f905ee0038b5702b2001c0f1817a846b0c1ca0341e389fe2bcc575849f09aa0b64578417b962e2ba44448b1e82130ac40848ec915e505661fd81ba82071c8c961408187d205ac3b18553051900ce003859d2042040c3dd8329006605640e983ef056e439c0f182b5065a05ec12388e90fa900ce0ce81d50652040c2ce80072042074c01982b721ce02040c183dd0f7608d431482b9048e0cbc9a142b78b3a001c87540338f760c1c2fb840d21ce00ca081c59d03760fbc0ea87ef0652040c0ac81e3056a3fec705832c8207040c2ce81d50fde0ca40ce80072042020415b83dd848a1a5433e408187ba4fa40f183090102064a194c1d5000e0cd215ed0f90e720cfa15bc2bd056d091e12388071c81091e1238bcf1e05091e12388b31e310ade2cb9003057651fc32241038b3a001c810830703760754081819508e64444806856b008a22c4328410387e616743f7830722ca438c9db8003020650744498e0b0571040e001830707e61d2c2b384cb07da08dc19482b70205132e2b68563289d11ce183939d04be253a19ad48f174e29dc2ea8b6286632aa43bb8aa48593510433d425f83461ea20eac2d90377167400381d2819f2ad40678ab6800f070c00341038c62040a0bdc3350661040ea3f9305289d00ce15c8244800f06ec0e2859d000e48049ac923903321fd475393410066125c3a2901d067e4c1c2ff40fd9e9a3c5c124823b1f36097c799400783aa08e4900819922a203f40dd81c5035e0a8c0034033a40205ec8a8859b01fa0fdc26484cb09b2250449c8fbd13960b22003c4190b1a16743f984731d3a39540818007006511ce2bb85a311c22104239844083ab071475341bb83761d443a183f703aa4cd407e92010b364d64250869d268209e41858497134907560dd875107b2071407e82fb0e021f7436881d48e8716640bf910b03820564649833e837748e40dd47098ae634e427e90a68e031c2438087d4837707142ce87f722a223541ec87bb03751cee5f188e71959172e0b185ca8e4b426c538471f89aa133c55e47198c6e2f22389c66127b11b1680192168b8f03bc48645498b8a171c2a446b389b2124234ac90d0586260a347d35b11c1197e9f5802e8c7711947b64007904e001a299cee50a663da20ddc5890fae06ec90041e3848a44240f14637879615dc0d445c38cbe19ac0ef45678ebe1d2c24b41bb833e06ea272c8410aee1102239c8e1108215dc8da922f18111106917949115091026220854686d711cc56c42b1966a110c575410988860f341b540e7993e133c65f4039805a14c401c801501ce07342bb94291595039e1e881cd159605d4383868515da4cb4204407d981201f4603401580720734158853101ce00e4016818b000200549cc8577021101f603e8bf08213163ca148108856300e40e682b086070ccc0da42b18a62039c158857706062b541c1c58f069e4b8a181c42115b6257410342b18072039c29894030d7615dc000858f05620e0c2108ac885630ac4a148ad48563108400083eb0b1e476c2d1828d01ae037c07088e111ca231456c895d150e2434420881307962afca4881a90efa133c32080c502920c0c31d86e910160ac21c1cac3129a2fba158c68f0d2a170a073c039005a0ac40e680e68413027c4cd40e78002139400ac7eb25ea25ac954859709ba0c9c3598383002a4f24073843908a6082425544e5a80600045ab8b5114e2498c57b42b1839a0ac4272800103160f3c57b84ff084a29b227fd2d92386177c3958b5489cb4e645ab42b180022d4453882b115ed12e65a78a6f05622bd2212ca6b151e14521b5cb4d0a2a2cd2128c3cf09c9033e53e8925155d01a64208fbb04a100e601c85310d9a32cc03480cf0a6200e42bb83eb23b6035c98486f50d65033e01c85310d9a00e40348597019e03b42c7836b0eb232b21b5c8e11f76331c6628ec9195903b626e85970f760f6498f86b10b124c44a2c93b50f2227a40298749084a01cc065c0b3005d00e60348531005a032c0768b1900722d0402d88ab118a521c49940ed805a14c403480cb12d601a4016853101962c8c26e832706d600e4076942686d70b9c34240ed81da22944208fbb16ae3ea4a1e8d15286e051405d868b0e46517c25540cb81962c641f181e1a90e51c2065c0cb0317165c067c36b0315032e06580ed019e0f8c20885df16aa234c5ab40cf81962c84067838f03c1033e1e78b1f162e46cc28a40cb964615dc88583d9276a1d243ad80cf0002032a034c069083214c40168b4307d632cc1e0919b080605144518fb30b52058c095819c86a33ecc25c819c80d300b4298806919821b345a840eb8c6e1ec2034c531005a01a436683e3221602240758173115623144188b2e83d72bd40618a6e81db15d42b98b38819729c47d88af680d301a42ce873b09be442c06587f501d63e242678ca081d7137c0f540cba216137c3a8858906a2) (ReplayFast.packedGroup 6 0x2bda03ec58f00fa001c2bb85a311d6205c0768109029a05e61e08222829b01f407680eb28062f8a076c58f0aee28a40758be3039a0b4c01940eb829a001c075857700fa05e400383cb07b21eec3588549276a1d2412e827b03e203b4a4385a303762384183939d08e6097c871822b108216b4a488e89017612ac27b87248377168c4758817044505e616c8b22829b01f40bc814d000e042433081e125520fec3a883d90f7615242c493d30d4a077c4da87b10cba4a9c1d783ff05f505e60a683fb000e03ac03e83d90f7616743fb8179162a0c1c1f9847322ca097c87193b70e9206ec0ea822b1c1608da0eac307273a0fcc1b185ad218a00bc0258fbd048a2b8a0ddc3d90f7611cc18393b721c60fcc0f18185227a06720bcc577068a0f845a887131f5e22aca3888c514e2521c41885c7165d0536075800716a2001c2bb8b23039a1c94538884109aa4062075c1bb00fa03ac2bb82d90b1e470c2d18ab911c22104a4880bb0d6213dc2c484ac82130f643dd84730e0503960df857707ca163c9ec919b114622947d988410b5206dca4880670266031405f815101ca422441a40eb837603ac2c791c31592073465640eb80fa04242bb858f2386168c470884128e6051434e8703061605340e6858f0b46237c7d9875107b2320c2a493d307d243f4352828d1966077c4da816301d50536a018ab88213042411a858f23862b52084c58f2386042456c81cd198904262bb858f0b4623844209473028a524405d88e51026237c467807d07b216740ea81cd0fee05e40848c8322ca1c8c65987090b1218640a6841f0d162e3495891548213163c2bb85a311be3ecc8e183e921fa04220bcc1cd0aee163c2d188e1108251cc0a288e310220a8c29782b5057a0f7c64181e3131245945c6876d0e4605e215ec58f0aee168c470884123b60a340338a190ef90ad62bb858f0b46238442094730292524406291c307d2476c1468a1906c907562c785770b46237c46791c3006607545658981029a2ab20eac58f23860a8c0ea8aad042b0fcc0f141d58aee163c2d188e1108251cc0a49491018a470c1f491db051a25741b241bb87960852084c8df1f66163c0da81b70aee238442094730292524406282a314020d9203ec10905620a9408481bb00fa042454341bb839a2f8a084c10905b60754084c1bb00fa001c15a8a71039a042459182bd114a238469c8b4303ce1c4a15ecfbb08862d42084c00700fa06ec15a8a710212521c5a88b550b8e2cbc267849f0bbd04262bb85a31ffa042215ac1bb000e2d5a0ddc1bb05b60ad215cc58f0b46238446f828d23b61bdc44b806706090ad60ea81bb837615dc03e8adb039a0f2c3b58cc6837715dc03e83cd0b1e168c47088411f761f1c3b59473028a524414094930e46110c46f81bb046b073466041bb8f6e2acc1e886c722964b945534159839a0b4c0ac407d857206ec2c785770b46238408081bf00fa05d411a8be307a209c69578c08846b163c15a85a280fb06ec15c8577020201f400382a303ce08d41e88c090b1e168c4708fbb10821edc68a83cf245e452c06080bd05fa2f5c2c785a311c2237c1f4828d23b61bdc44b816501b609c215cd485037508d60808088837704040dd42238cc2100a0f3c783131106ee00381bb05b212e4158926316a1078e111944682f715dc5758af302f624f440a872482f73b2457a414d860e153c2e5924c806700cc0ac814d02ba4cac3ae8605067d05360bd803302b21eec1ec81e3000e0a8c2bb81e714e2163c2d188e1108208d4562895715062aa431b949107d205240a68330846b15dc3dd83d903c6163c2d188e310222a1c470884105b218dc0a28aad14ee2b542a494a9227a4b9a0f3c17b0aee00cc0ac87bb07b2078c15182350b1e168c47588170572079ca3d8ab483cf163c2d188eb102e0a8c0f388651571079e5518aa51292079a15cca7d14fe25140f3423582f6001c538417b8572163c8e182b90b1e24cc470884106d60ae42c782bd02b20f6416c893311ca204c0bd910b00661eec0f18007065208d433e8c03066a190c1bb8f468653021c5ad8bd109aa190c8aa88f910c21b9c34580d701761b048dc85490a9a3fe215ec2b90b1e06fc90742b982f6442c01980070aee022416c82b11046134426a8235165105ee0bd858f238605ec01981590f760f640f182b90aee2f4c5fa83e91dfd0ae615c870716ba2f341bb8f4c857334e415ac8df1f6643f45eb417b8066021c003857702f60ad416c862f167a030c26a8860856b18bc20c417b800e2bb456e8af31c62238c4758811102e00d457482d902f62bc43088ae6846b165c051844906820a7a0bdc3d1046a00ca0acc17b02b200cc00383150aee0ae4287815d057a163c2d188e110820ad41e893ff060e0ca44ac8a851556110431b83e9017e031414691db02ca00149de4329862a05741e893ff060e15dc2c785a311c23eec28783290aee29ec4a283e904a10ad62bb858f0b4623847dd82b5156d0af60ae857714de299c1e893ff07620adc4708d3906590ae60bd857702b200cc00382a305720f44197858f0b462384475884108820af44ac8a85158e18dc0628149028a4ffc1838aab07d20cc6146836523b50af62c785771082110405d8fbb0f6e0f3c8a593971a2a0bf418381450d160af41ee8281113e12ac1f484cd0661)) (q (ReplayFast.packedGroup 6 0x1f61f58eff17ad00ae2bb8315000e00e401f802b00fa02041f5858d051a168c0b588e111d6210440b946128e605143818c8281030c5400380390b1a168c4708841007e0fac146816b00fa00ac5eb8703028a3ea45f1407da80600aa019c31500f900ae2bb8081062a00ac00380390b1a00b401f85a311d6205c01980e5a8c22c8a040c315005601f6003802d15ed00ce18a8007005a00ac01c858d0b46238442081cd0e4900ae2bb8315000e00e42c685a311d6205c4708841007e0fac146816711be476c07080df006600ac03e850f01025184067d40504f651cca488a1303b902061f58315280a09ec0d481ab135a0772019c577039a0c540038039007e0fac146816307a201f4015850f0a5e00cca53908d0b5e18cc840403387d60a340b5942915562524128402b8aee0c5403e802b08ee001c01f83eb0a1e00e42c6852f23b6168c14680df11be2384475816b1f66210440b803328c21c64a4880c502c900ce03e803308ee0202015c1cd062a01f43778477000e00fc0158038813f07545eb407d862a001c01c802d013e34e4475881700fa00fc067946101ca2c8a067c315000e00e42c6802d007e07342088ae8813f027c18a8007007e033c03e8577007234e447088eb1f76205ca3081cd021103960e6807c819f0c54067809f0aee001c01c8d3911c22104a3981450c361c8c03e803f039a524405d88eb102e518465680e5083e1c22072c58924a9033e04f8315000e00fc1f5807d0aee00e469c828d11d605ac40b9461039a320a04fc31500fa001c01c803f0b1a07341f5947117c5020618a8007007200fc1f5858d0a5e0734a38808080fb0c5400380390b1a00b403e809f019e0f2c8e18a6d14d6145453740cf862a001c016817a813f01f42bb8315000e00e42c6803f07d6027c18380e501ce34e414688e111d6058c420881728e651840a280cf07a21dd2073c77925b503962bb8d392852238453f8a83233a2a1204fc3eb0aee0e0c69c828d11c205ac7dd8aab154a3b24554407d8aee0c540038039005a040c019c315000e00fc01983830d9a2ae2019d3990aee0c540038039005a040c18a8007005a16740e9807d00660c54003803f07d615dc01c852f1c620a344708163108216bc84694730c660514840861a80fb0c54003803f0aee50a454340338aee0c540038039005a00fc081802b8aee16341f5802b03aa15dc77f402b87d650a4146816b14f5001e03e800704ba4d4a003c07d03c2027c003857701ca039c16a802b00662d4c59f82b7145500ce03e81e101ce00ac16a80e50aee00cc04f800702b20adc470814c82b32d040dd8ae081cf00cc04f800701ce05645898b3f07c2135a0accb150aee219445588c5290e168a0a6ce311685039e07380e50aee00cc04f807d000e05345898b5307c2457c0c58b4c829b01f428080e5006615dc0f0809f000e053458a8865114a2d5c2ae882c829b039401983fb00fa16743fc85b681cf027c1584033813e001c01981cd164500ce073803302ea15dc04f8007020738c447088410e49039e0f8807d0d76027c00381590299027e03e815f013e0b549a940e582be073403e859d043100ae10a802a813f057c16d807d062a09740738169013e11dc081850f054603920ddc035109e38c2081c57707820f942c7831502ba143c0dd92c30e46078c3e2810303fe24d20f1ce3117ed06ee2bb83c111be23844758fb31082205c2d481e328ae30141bf8b60813f05a418a807d0a1e0a8c0728169062a01f40af81bb07820f9412e81010a1e0a8c2bb809f046e16a408181e387ca163c13d8394837701f40af81cd0b3a09120b4c58f0aee168c03e815f039a05a423b8be311c23eec0f1416981ce057c0e6858f010215dc0dd815f039a01f4073808104ba163c2d188e51026238442088df1f664cac345858f0a1e0c541e581ab0352031405f816507d22df463e8c7f22aa4cbc2678c7882cb06dc0da80670266054441a87fb13ce05ac50040e784ba0c5403e815f02020a8c35d802b01ce05a40b241ff84f62172081c15d109224fc081943682d3143c072416587820f942bb82370b52027c2c783e50a1e1f9408bc8a3114a210413d409f8b1e0f9411b81b70b5215dc5ea89ad16c20dcc0b294890c3e466a015d10b02ba0c1c9ce818513121b24961819d0f0a1d7c091809f022e0ecc01540e780fa057c0e686bb0aee140412e81010b1e0574287816901ce0f3411a8935127a205418a81cd0aee163c7d981ff036a09ee7d987b7036e076c19940e78aee14046618cbf1902039c5c586430b4a0ddc471908f10221a8a0b4cbc917c2268c0b4425d85aa057a0ddc5a311be23840dd8fb31f7609742218c7d21fa32ba12eccb102d63202040cbdf179202045ed42458fee235211bcfb311464c04602886517a907fe1f48c8281cf10bc07341bb8b1e237c4708fb31f7616a40da83e918fa32044658bc882bf1674003807d03c24d4c0e9934f03fe05743ab883d02be0f441f7828906160c240dd42358a6e524a0f8c18b00f9078e0ac80ec83c30784003859d02b2074a0f0c07d000e1674019941f03a500ce03e875d02ba00cc0af924f269a20f41d2830b061207fc0dd41d5992e175455641bb892e0d049af414d95d22c845338b1d23660e82084ccc70e763312076ccc10886331a075c307249901f603e800701d6) (q (ReplayFast.packedGroup 6 0x7c400d80090fd600641e580fd04623fac0a7884103c623840f088fd14dd03f60038b0f0b1e168c8e188e1153e2a547dd916f007900669cc8062801307c400d8009078a00642b9814f1fd6078c25c4037806e34e200cc00900c6001c3f08f4d003203f43bf87b3223238a43138f170a960c840ca8ec281fb006c2b994870b4600dea0788e08013018c00380fd03fe08e43ca83fb081a3d341c38891205a002478b81f3008200dc761819b1ca907ce0f9912b0be23e8c8d38f9c801340a412a826104c63d947998e5500123e6a0ffc007003607c42ce81ff21d608748d38e371f3a3c5c7fd8283240639b207ec57300c607c43f080190ba20f5400d800701fa0b4c88c865d0efe1e049928f9b043208547cf86df18b503f67a6800726fa0bd478b81ff01fa08ec1158f3283ff523c0ff40fd81fa3fea10cd1190cba18c47cd821508c63dd210ac531161e206455041ff94e617545bc41f1839a018a0f1c58f0d1e168a0f0c60b165907762c68a2683ab2c340f48ae08393239445e88df119e14d48d484708377148c69c40ed855a1f0c90d4063803602242bb80ed00c6035c07781bb003603b459141bba3b6062e1f58c2482f714c41188c1a81db006c2ce81d30782018c06b942b01d905560bb815481db018c00d8af701de03b20b4c40508060dec1ac40ed8aee006c003835727b22294420943d01762c3c0ac897d008a09dc07640638036167403181d2829b033c1544067901e4662031c01b00ce46cc031814d03162f8c2bb85a311c22104a4880bb26220426663810b1965019e152801b00ce018c0a6818b01db521c2088b0080cf0b6c031c0630212019c080816901da33020b4c58f0aee168c4708841000e268c5df8bb3045a51e41f5803b23b60a340adc0df0bb903b6084814d0b1e15dc2d188e1108218dc0a29491017625f447288131f761614031806701da137c482868b02b6054607482031fe5018e0a68067021233042bb858f0b4623847dd8841000e16140a881c900c602ec482868b0f8e331a0a8c5770b1e168c5f184df0f761614472881311c221042bb86372922051405d926f120a41f4345815102b7056c662824f1941056e3a7908e82a315942b684ba8213006c5918067829a04242bb850f0b1e168c475881711c221041f2828d109651ec4e68067000e26747d4943d007604cc0a880af049904260a68109099a056c2c2801b165e029c214827512ea4cf42468b570d4a24740f280e92959056e00d8109099e2d42084c5770b4e23ac40b88e11082161400d800709be04247d4943d017612a48148f0d064210120a6c14d0aee001c00d815b0b1e168c47088410649056e58b849d108246cc4708758829b0a9400d8109029a05661ab919b029e2cea0a6c01b0aee2cec1188841114a238427c85a305aa523a084c007161d039e0b081a1213100ce2c285290a56141421a81c08037039c0e18033033e006c39b41038b0a067c2cc817f0a02151c82684990f7e41ba073c0e70066040c0ac815b099a134408481c5078e05a40a686b114422faa0b4c43117b248e403484b3176905360cf814d17d10596604843117d5056e0e2815a82bf163460486f3180d056e2bb858d0b4a23ac40b8159000e056c5e383c701ce2f8c60380350e7a2d8c16b8bbc82b715dc2c681030b4a23847dd884111be0564019858501ce1b6400394a10392018c05e8c090f6e34543e2882d0bda13ec44c86830d3621d448141598c5e040a0a6c59b0d9e0ab4261896d1441042e0348a2a821348e40164103838a070c0738ab90b1a104491c8a9281cf0714073858d0386027c0e192c905ed039e2c681c3038a040c073920f078e15dc2c683e106da1d9a073c57701ce38c2081c1c30b1a001c550840b0baa2f1a073c8eb102e25a455c40e582b610d429540cf84622104470864b10b500ce01980cf038a32b2067c577006603940678bf11f6230c2072c033019e15dc5f88faf07c24b2464540cf8066070c5644033838600cc2b98007018a2114420882f10f6238469c84c1078e033c0728737038a48ec6128ab917c6035c13680c3063a043408582851982134404381e919421a045c640e5800e031442088e11a7213047f583c7107e1cdc2cc81c5184a2ae45f18cc7190609b41b882ff07ce331444b85590baa01f466040cfa2a2001c062884111c234e439b4033838600cc1fd802d046221044708d390832166445289691fd6053c1e088472476035c067873d177a310c18e8457187a01f462040cf84de466a019c1c307f600cc0038d3911c22104062c2311542490c5e3407d8fba26aa019d151083100ae2ea8a70800f15dc03e803300560c540038039005a00fc2c685a311d6205c072407d839a0c5400380390b1a168c4708841005600b43924033806600ae2bb807d00560c54003803f0072039c08183450b1a168c475881728c223847dd884111be0fac146816723b6038406f826d280a018c06780c5198e1edc7e487270571040e18a8007007200fc03e80e707d6163414685a302d623ac40b94611905039e015800701ce0f4418a803f00721634a1485a311c207349578ada81cf0c54003803f07d600e4a14828d02d60734556407d80fa039c18a8007007e0fac01c858d25262f8a073c02b062a001c01c8d3907a209c4470407d862a001c01c807d007d020654384211805) (ReplayFast.packedGroup 6 0x3f62c686f28047002416781cd004601142bb8ca118560f041f18403233622ac4628e310072333413b89e28047002416781cd01ba03246628cfd099e008a064c0fd01ba04040e180c9184a33046638a19040e2c8a064c577078203243b580ce81930d5c1bd80c904d2163c5ab40fd81ba16743fb94090011008e01181c316a903761738008819f2c3c067858d0071033e5918b5706ae109a064d49d1f9a4662062c4dd0559005e00980168057166c01540bf87ca062a00ac52f0029027e2988c0a803309fc00c4039862a00e204bc14106250206066812e807f0c5401f407d819223ea033c04d08f63f1c28d8079047e40ca032c19f1389018e2bc88d2802f005c0d8403d8b2e01f2015c19f1295006e3dd85c0801300ac00d800900322fac26c81648057002400c87bb04ee2fe4004801b0aee00640038e3111c221045e38beb01ba08b200dc01b08b60114004801904ee2fe200dc0630012006469c88e100ca133c00c803d003615dc015401b9a722384004806300320194004806307aa16149cc8d3911ca204c45e88e11082237c7d9858d007a07c42bb801b0032001c2678af721fa019c3208a87178e020409a809f28f208b40a38155029602ec05e86e90d163fe43ed9331083e10d40f2835b08e211d41a0822b0c7a18b2033c019180d00f622d804503e2018c0048019283e09dc0ba8d3911c200f403380691805019e5428c0109a21374244403d800e0064004801b0aee018ca0f81f108b6011413b81751a72238401e8fbb1082161436c84cf18120f3c3e2882d0e4613ec2818505054e039420f8433026a0d040e48497087651fa01ecfbb108216145728af500ce20b44c8803d1df9019e572839915e90196601939900d23022015c00702be2f1a00cc009005615dc00c858f24de02ec8e09490803300ac2c781f10032470c55f403da0520a9a00cc02b03e2001c00c803d0b1e254c2bb8aa100ce033a01ec019005607c4031806505d6018c00c87c103e200ac2bb8009000e01943f5803d0e46524c49e88c51a7205d42c78953040a14b45508a7706de2ab2032c58f13fa254c56a40198056163c4a981f115b60064015858f12a60f2c2bb81f10012001c062809715a6256454f8ad70e3e19042d281e30b0a2384472814b028e139445e8813017602fc07e823900c903f6015858f12a607c4062809715ae001c54f8ad3001219f453a82052329025e01581f10b1e254c56a802b0aee163c0f880cf0b4623844209491017e02ec4728813117a001c004809701fa0f2c0f18147029608e42c38953099e19044ae806580ca107c9b684ae80cb019423a40fd8b1e254c55040978012161c03183d50056163c4a981f1000e45f4550867d005607c42c78953012e033e2c7895315b1025e04b8a76818b00ac2c789530012018ca0f802b0aee163c0f88ad30e3e04642d2409783d2191c630402b8056018c175802b03e2031407e80cf003615dc04b814d115e24f440a91c514e1053607e801b16ad025e07e801b16aa006c0318009005607c40628007040a05343f5926b0cda1e3c3918fc9127a20548e28a61012e091c319809d05b208ca0a6c1eb16a62b840ea87eb0cda396c3c78097003a0b6487040cf8012006c003833d16190316003801b03e22c3c06780fd0aee03145ab40fd80c64e6401540c5915e031449e40cf80362d54031802b019e07c4004801b283e1fac33787b50e462d5c07e92d914d1033e00d80cf16a903f603187eb007a0314391893d1f91033e00d8b2f000e006c031800903e22c3c01582d9283e15dc3f583c5007a1c8c062893d10fa524c0f581d5279a2bfa062c01b0aee205446280c50b4500ae00d8b51003607c4067802b029a2a3a067c01b03e22cbc5a884cf0b4e2384420802b018b1544392400980122fc400480c501fa3fac60440c58032018c0e68009019e163c5438573000e300c06284d5237504d60408bbc81fb001c5e340cf80362bdc004c0fd0012018c00380cf03e64e648e28849127e31946738fe519d103f600481f100c6006c00381ff03f203f42c78135238a46fc41f84d11f6623d467492d90e4649ac16c8c2681fb15dc5838b3901fa471496c88410e46238493585df0b4a13440f041ff80c64e640f9c009019e006c07e81358b1e175467240fd966a177c2ea40cf801207c45644009801207cc0ff80fd019e419c49e88152389033e0f9800903fe03f40678d0081fb006c00380fd079a04d42c7851518e904d648c92d881fb001c586858f0721002600480fd00c649ac0f987eb000e19b409a86090e461e542b981f107f608541e687c51276232410c857309fa3d347cd8f1707a6145a10ac00901fa07cc0f8821504330c9c0ba421583e207cc3178ada83ff001c0f881f903e7018c9cc80fd83e6163c0f891c301f907ce0f880fd00362d44004801b0baa05362c59487063a112406b829e81fb001c00d8a7115420f1410c40098036001c07e8009029a521431f414d801215cc0ff400981fa00240f8801b000e0f2c0a6858f04322a7428a8a9e829b053453240fd801207c403181f32732001c00d82150ae603f41e28823019e086426a8b4c842b15cc5348a950796085210cc573042b053c0f141f38ae607cc0ffc4d1104507ce0f8801b000e15cc54785a311c221041188aa081fb316c54a8b050b1e1752004c0630ae6))))) (q (q (q (ReplayFast.packedGroup 6 0xb341eb8ab9198213542f585a50d1623842f18841245e02ec15080031fa203c404084a1240100ce067858d004615dc01983c100720f8401b8009000e0054166859d02ad00e60048007002a09cc011800100360fdc01682cd0b3a055c64d403795b6103c67f40338012001c00a82cd0b3a055c663402d87ae1b5c938817d10b219449bd401b8012008c0038015059a0222004c023003600541688008803700b4067858d003600545508c7118ae06fc34c8b0f07c24b24624401b8046006c01b8039001202fc2bb80cf1a7223844209479028a23ac40b8fbb001200542ce80c51f921c8c84780e50aca14140e9817b006503166638969193502fe1668014807300b401c40378036005400482cd002a0b44062402d817e005200dc15f01ba0054004803705a2006c1658379005903760678577002a16342d188e110820c9405fc2cd001100e600a859d259900b601b8b9a803733942e98ac8802b00b400d80150b36067c05f8008805b033c01c8015005a00dc61840cf8046057a00dc039187a00e400a85770b3600b40cf800900461a140008a930b1a13542d288e1108208b405d801b188605a4157402b894e25d421a802a818b16742dd40bf89ba1ad40628975074e4f0c015c045005500e600a81c5002a00b401c80bf07c6008c004868502ca34e205fc015005a00e401180090d0a06ec00087c1195a042400a802d0046002434281bb195a161450c8ab90b1a0f242ba87b7198213542d283a911c21a34420882d245e4e5c27d83490a0a030405e8147110a10d44fa849500ba200a01cc015005a00240118039077a0f8c342858d023d00e600a8039038a002400a859d198e50247f384171d9d00e600a802d0072008c0048685198e25440a64039838a005601180bf00121a1401c801514e2033c59d80dd05ca2c8a06ec357142e35348cd872309a205149328b2e819f1f040048685007200540dd82e5019d02fe00486850b1a00e400a8b570aee4e645918357252500e600a80df0072002417280dc8073037c05f8039002a23d47d988df11fa2134004806919b61ad44ba40df817e00e400a80090d0a042c56d40bf8072005405f80df0df6002206fca9301bb06fc61240bf801200e400a86850df6063c9c183eb017e2ae4550813515b100fe0c08224807300fc06e8383007e163c0fc8adb000e0f5c01c834f1a7243f447092af155900fe00a859d00334e640e94015802a2d440af858d007e006426a801501be2c3c003815d11362d5c2bb85eb0b4a1a2c47088e510823eec45e922f1f9202ec391928b248250045718741165d037e00a89730b1a00fc00c84d50aee169447088411f7651e41168145017a037c5ab87b701fa3f2468a8b550e461ccc394868d0a564994847841f165e13ec0e4843d10e6439206fc015007e15dc00c84d50b1a169400480df1646238c4088fe706aa1c8c5aa837d05ba2b8a01fc15f003200540ad803f000e0f5c2c684d5167634e447088e511d621047dd88bd102e05ac5ab805b1646452c2cf922f272e345418382dd0e621c9c28880c1017a05243468b1515c60d6c10b8b2f09b2456c795416b967634e4472882f11c2231c46f88cf0ae6001c26a85890d7a3f9c3918fdd0e12051420f84a71ff2136405d8b2f0222118404392bf0db5056e00c80150b1a135459d815b161d037e1ab83f0803329c400ac019007e00e400a80bf91ea3ecc46f8d38802b2b5400c803f12be0054287803f07d60c544ae80bf15b615d412840bf9136001a00ac03f07d60c5400a803912ba2b242b9828d02c605ac55680bf000e16749a28fe702ae1d242d78543211902fe1038ada8033037c00c858f187a02fc34285d5177902fe06f8019187a06c461880bf188614c461e84d501fa31042ba858f0b4a237c1e488e11f761f14394872310820d1c34686930f6e16144e4922f272e20b405e814509f60d249328899083e30ac0e4843d10e502fe2bb80df003230f40d88c3109aa163c2d280bf11c62044a0f8c410a6200247f3872306fa0b745b741b18a6213542c7815a81bf0e0c00cca931542057c2bb801912ba0fac1e38e3123b60a340f188e101be052c0028841104a031c0d540bf8a62163c05f83f11849062e1eb825f08e60c1c871939d040105ee0788081094105a62ba84d50836169205cc39f017103f62ba80fc82bf1a14004415b8f3e08c20acc62906cd053651e8cac825f16242cd92ef10010466136876881930e74a454023839a0024167800900460464064858f0aee0064080812f0b460f3c3db858f11be23847d9884102f64e5c91783eb0076076c0da815b036d04be1148cc68047002408c80c9004604041aa82e7198e309450c82071981046615280c881bb14c46188feb188503260e18b230782070c00482cf06ae100c45588c501ba056406440dd80120b3c0e1811906ae2d5c4b392ec8193053469c80388047002416781cd01ba008c09780c90202057c5078cbd0232081c661415f825e057c011c0230192002429880d1045249bc61f8feb185d04be0e680c903862bf458f83e3025e135c01c412f8192008c0e18afd163e0f8c1e08577025e05a48cd88a5029e210459b943d017625f20b2c3c711c222b4475415f87d6008c05383c10806466c451814506a103260e680c8829b070c5874135878e15dc0ee412f83862c2a08cc2290011) (ReplayFast.packedGroup 6 0x22944208fbb0072057c0f18fe50462029a01cc3e307821004452884104d204bc26e80390176522491785710af6129c358821480730f8c1e08401114a00e49888176825f41348a685b90a56405c25a84bf0fe64ec201cd31109ba12ac35a8038806706f407c80f3038a003c081823d006604bc0324033838a003c08181c301a203cc07c823d01ae45440bf812f02ae07840198219186e08c441f887f0555056e1e080c7017a23dc103412f828a03cc07c823d22a2031c9a482068207070c06740a782b6268410e406583c208a410c837103d900b6007817f037200b422488b10a96157c2b5850700ca436c48b89b2805b071400781c3038e03440bf81b9014e39ec1d2839b075609dc7e39101055e0cec01640a7838a003c0e181c701a205fc0dc859901e60a6c88585090312147ca4084bf0206029c01687bb057900b63f9802c820705fc0dc829b0a1252042298189001e066c850871d0f1500f620b812e801f07148a881c3007a003c17c40598d6e17a201ec19f02fe0b340e281c7001e09c448087bb038645442cc803d0b1222d44f48059020602840ce804f100a1af417b410382fe0b340e281c7001e09c40cf890122a2070c00487bb0b3216244f480e7033a026c4fa82f680b306e4157839b070100f622480a90ce61aca007c1c7059a00240bf9151007a0fd491d8783001e4acc511907b0c1a03cc07c84b50fba19bc15480590372028401b403d820600f216cc1e104323fac0f842d381564c0c8c9403d838e0b3400481c5007a03740a442cf83860492166c1c3038e04920a5c3c102950af60cf858920de42a215cc3d706161d1419d42b788c6393a15ac46f0c750a2e880828b055d0ac60e78026855f45847e393d281c303843da42ad8b220c0a154c187272600ba153c4ed01e107560e4802903a90a963f1885684bf031c20682d904bd09ae135839706a50a7e1ea93d28527245468a428f92ea24ba101c4db0b2a184c10184c8851b136c2c093a122d5099600e903d0c2506362e2818c80bb01740114213834215a42b681a3005e23b403f85468413103409c41ad85ca05220c7c33f01764fba0bbc8410782030c933831b03b9052e1f1934682173ab40dd40d18292033c05f837b0179033e0048124814f1404132409984520ddc0f6407d8cee24dc9c440598296033c08540278386009c08e812b014d009e06884df00b2009c14b8905023a4c82013c05905c60b3c17382df01a2070c13f8d0509be00a4080811d02561324990858b24aa1fd47a4802680b30b3c16f8d05014a0b9c06884df00fa00a404c818f09563d2402c83d705420eb492c8e2d067605143dc816880b3070c16782e300fa029426f80d1031e24142b185610abe12ac97683d712f20164147844d0d4200bca1d817707f1063e16782e70405029e17182cf05ce0b7c06884df0052040413f84c51dbe131c2c58c3520fa1fd482b8687052e16f4013c02702d605b40d681690426063a04cc0a701320824885903c851305ec1bf81b0850b10549cb4283890e013421c427b8c6a42ea000c001257909d6000891280530004014427180020a4a09ec001027909be000864e84d300042fa420d8002083212fc001229104e6000813884bb000493e425580022232128c0011921093e0008c14849b00044d4424780022eea122c00115f508de0008c38846b000467b422d80022ac2114c00118f508960008c94843b0004560421b80022cca10cc0011949085e0008c2c842b000467042078002338a102c00117e508060008b0883ff000458d41f380022d1a0f8c001197107b60008cb683d700045e041e380022a620f0c00118a107760008c6c83ab000454041c980022ff20dfc00115dd06ee0008bdc836f00045f641b180022fea0d6c001130d063e0008b6a82f700045af416d80022b7a0b5c001171105a60008ba082cb00045d1415f80022b320adc001159d055e0008c1c829b00045a4414b8002334a0a4c0011975051e0008cf4826b000467d412580022b4208fc00117fd045e0008cd48217000462c41098f621fc207fd2fb0359015e02b883681fb00040e78cb881e3160c3ef85b481c71ef43df81de81c352ec743936081bf092c92540dd800233ec64a8c6f01fe338a063c001187502c62be83c30f6e515ca448ff5024a228c45287290e661a3443f81db10824e5c0a3814b063e225c05880c7104a1fec3fe88d101c21b0c10d40cf80023fac66440a580020292062c069250102fe0008cf8817b0004637408987ca15f41e09457022e11b2040c429239a1f2c292405d80ba2c1c3958b0c80bb1cb43bd405580aa1c8c46c8efb1f3100e60008bc117fa17cc5f640378e1600dc7c0846b1eb500de237945a8067000465b8c510e5e3292016c0010eca038a011c9d716a5006e2bc915e802b16542b7401180021a7a004c00103d9001e2c8890680030054004800705a2033c2c68033006e00e4019859d0012001c00a82cd0f821fd401b80890aea09cc011800100360fdc01681af019e16341eb89f3192e13542f585a50d16238447585e31082205c9cb922f0596101406080bd170e0dfc8a58c9906121a440788c8b010226f40a484a100ba00441a1816d1ddd02260048007002a09cc011800100360fdc01680cf0b1a2ab401cc3e1084d00de01985750012001c00a82730046006c1fb80cf0b1a)) (q (ReplayFast.packedGroup 6 0x176208ec4a50df200da085ce8b1d1a0cd474b40ff9cd6398c19a8e6481fb07b446e821881ab09e413980d481df042c0f640a58272029205cc2cd0129029626f812481330d8c7b8403d85de00f40e88124807b07440084029a7921ffa008c0110052097c04c83c9007a0b9408f409985d60594172802903d2047a01ec0c3279a4b3c933402985de033c05e4011a7320bbc00882e5273207241e282eb02d207a412f80c3279a21f440a88771f6652442a892e30451005e1f982d880030004014813480030ac404c814705de00f427b82db05da005c05280b902ae070c1238579048a000414288ef08060514452884101de0a04a1e40b98132051c17782b1017205140a4803d07c64bf205cc099028e0bbc0a482b1014a005c2bc8099028e0bb427b82ef007a02e413682db007203be477840324e61a2c4528723031e03fa05cc2b1023d026604c81cd0291026604c80170af20ac41f1915f023d026600b85790562097c04c81c3037e1a5c0ff825d11dd026615883cf002e15e4052809907ca5144477915f24e6229434582470e46210416a8285287a051405d84df26a212aa04cc25f0291005e01482b1002e0bb417481470386086c0148135002e0ba40a4801705da051c0e182d500020ac4174821d121e070c080824d037607540df85570b220edc1024017840e04ac1b5801701de0bbc01487f2802f0dac07784f705de0294158815d1e9a02641838155033a005c094811d03024fa405c802e81df0ac4052836d04be0bcc0778131025239da077c029028e070c0b587f9020219f41068f4f01320c1c9ce816d01fa06ec34b82931f4e13340c6813701de0c04a37416d86fe0a2411a812d03e505ae0bd816902d604b40b6409984a202640b5436d85460734179421b843208540db812d04350dae05282b126a6081a04cc25101310d961938f8086c717bc7d04361834606842a0435b88b619221acc45b0c99045e22d8444811f023c08b408d811a045a1a9c4d3022d0d462358116869f11a408b434988ce045a1a3c465022d0cf623181168677118408b433588be045a199c45d022d0cc621f8116865f10f408b432d88de045a194c647022d0c9e320811680571614015418787ea061a145c3d905150c162c383048227044c2d540fd81fa2ada18fc53f12c10a0e2fe828282bf057ca2e41ef83de0bfa18ec57d10590c6e07184ea85f3027494442f385e60ac417c41758e0e10648c88174862b04e409243138c4a2482184c50b092d0c163a3927a806f00dc24981168607045c33e803682a3054424b80e885ff00a4067415f82be160c06741e783ce4aca17ec027024905fe248817f022d0b9ea3b811685c7009c06740ff90f2210407f42dd82ca07a405e41e58afa0f3c395914109fa24ec49e88c9102a144c0d5841f13f1045e08b82dd1941062e2c98942822f045c0e7818b1856045c0f2841319b5079655f818b1856079408b800f165e0f04a298907114a15444208879287a28dc3458abf031630ac35e8beb077e030c8bd42ad8806228c3db81db0afa235c45288411f660ab499c42df825a2b520c5c2e719b61eec0f2827719960b7c55f82e307ca292c0c542e785c60f940c581170afa3ebc17f42e3822e071c597418b97d60b8c08b81e5165e062c62f82fd07b6514ca0486bd114a16cc420823119960e9c17342fd98be0f940f2811719b61c54433848319b222944b48a23190d062e1718b2f07ca045c0f28273008a442c0c58c8705fa336c0f786bb19b2332c1ba857b28121af42a494890b66178c21c931a85ff073c55f42fd9066045a132c4db051a12b4132923485eb1eec7f386bd07b612b425380d301160aba173c581094e1abc15742e3838e045a16fc1cf022d0b667e8818a83cb045c0e382dd1942333408b8b2f0b22073c1e08abf0b0201144838fb928a630ac06b88a51082165426d89e5098a48d466d86d30daa40f400981e519960b6441b41e5898a01e40f28fe7003a41f468184ba85bb074408b42d98af651aa166c55f2961053e05e814f040d0af61cd839d04b606641b042b78f821b644a38018812f025c1dc42b5a202525210ec029046e097c15882ed02ae091c0a381c3025a091209ec341137901ae3f1806a804704f401189d107ca339c1188841114a506a011c023027b074409e4023827a08740e38022843b31cc631857913a20f0c09e83e5080623bc452868b108228dc0d5403d87860f340dd4021878e0f040f04019826a08740a38019033e040420b859b007a4bbc8db86f500410aae06381e3023d006610e8101028e006409a42a99082488a008c01103b908b627780a9263108a60e2814c843b04d4014812483c70ef40f14187830e26e401741e381860c6a0dec00f03a5062600482d882ff3c7c15a82b71c8d057e2c18028802b160400a415b87c225a41b682ff2912228c2aa8896825f003c20c40a78cb21e72032c5b3168900e60a483e3018d00ce3db8134805b027c1188216801f071c03280330336071400781c3007208b4134810303c20194068802d02fe16640978219029e3aaa01cc03900cb040c05e80651cf60f7c08181c5001e070c0689151033e02fc0ad8867120204d2032ce7b0756436c0e2800f020616640cf921300c900ce0bf8033033900e60199151018e0f8c1e08103038a003c0e180d1005a05fc2cc819f0802) (q (ReplayFast.packedGroup 6 0x4963f4800882470744004411f838e002208cc4e90011043e27380088207136c00441018fbe002207ec7ed001103e62da800881e716cc00440ef8b620022072c583001103762c0800881a3002427a8123006d033e00484db0b021adc48f40c98012136c2ca84c505861762063c9e5001103160cc93f6817b002405b945107ca22947d789e5181102de57b926316ad029e35f80a58bf218043d8409589c20022043c3351ee900b624782e6804320ec0044019a03e0022008c1570011003e33e80a50ce9002600480010249002601080110012021c0f0802d00421b6400c800f05c203ba043c00f020200b406880210db2006420288a510820b84053400f8292409404a80210db2003c00c82d1049e021a053d26702da07aa04ac1010042256c178402d829200b412e800f04a900b601082b7026a008415b8095037600b40a440958292002401082b703ba021e1e18021005b0404062802c804304e4206814902720fec3fa813924be166c17f83fb0042003c12a8403114a2104451888b0fee067c3dd85890ade089405e82750462081c76783550d9e1414072811f010e0a6c0e080c307ee4d640b1815b0a5609ac219849681133a54226900a80cb142404a405d8e1a00f202bc6630df21bb413e831a807b00f426d8049830a012496b803d030a01240dc901e809300f40c280cf059a01248a384550f062d149b5802b0255012601e80cf059a01240c280dd060e015c02e89630f0647cc0648089056a066c08187ad016d017601e82cd03a2061402e87f100ca0f640cd808880af037402b803d019e142401782cd0a0e157c4cb80a700ca066c15e808880cb0c1c01e82cd009206140bf81030a76032415a4057807a03743878307019e142401782cd009207440638597030a02ac0f3819d01e6015c01b802b0592019429d80c880af015c83491010166178491a93fb1e8503ce3f8828b0605037602480cf0abe15ac2cb80e70a1200bc01e80c7030a20dc05986130a76067490c8366819f06144b880dd019e03860d180df834200ba06ed22d0079033e01e85b1008a22d2024cd47030a00f428089710afe52cc0aa804520de068c017823d00920672063c1cf007b0004092803d0379017633e80a5017e056433a402380460172053c02b0df209f405340bf8cfa02947f640b1829a345a04fc04d055d023e02c815e8113164c8f690e3039e16cc025826105a501461f2899280730f0401c8051050e2a82028c3c1024a071c5388051150e0f5c95788a528a1014609281c714e204b44dd8ad4807315f41e1812508023fd401c88a50e461cd47dd8aa1255e071c07083d714e21fa416f8a8680730494564857f0afa0f0c2008ff5114a1c8c7dd8483063a2b2c2b2803904fe071c53880e10b221fa404480b115a900e60928a871492270c56a4033950e049401987e307f62ab41ba83e10f7621944528887114621fc01c8aa10d76442c564857b291202ec8b5901f1d7a014441b933505f501464c1890d085a1b0406b834120562a4a01cc32b04ee2b22019d22d0249009e24b8d0e801f07140e1802701a20494134800f029202fc0678405017a229445488d710da04d43588033010e288416b81650362023a019c1c30292003c01380bf019e02f446b849b0269009e0e2803300a20adc01381ac80674b240e180cf0042049402882b70066027c01c80c3023d027e96481c3024a033c02882b7039207c411b8177048100e69178841114a211443d857d007202f40a480c7023e0ff418b811880a34b2400783930386049413883151d9e161c0288149019e008401c8403114a021e15580bc80a31d341ed87db0d4e1ae406f824b27c5003e07e80dd07ea027c0a381c3024a05f40e280cf04d24b2486d80f301f2035c18a812f010e166c3fa87bb061e0674007810d0176016402884ae801f05f40ce859b099a0d4c0078ff700a306e4073400f81f203cc964800f07ea05f4187819f00a208cc186924b030e14343d584bd0ca9021e043810f06a602a42a0830d00a104be01c8021105e22a4201814881fb071404f81c3212e0c5206ec09f03860c5496481c5024a436c13485c50b9e037c113800a813f0b3c08081c5005b049436c80190f82062436c802d00321f0406780dc805b033c0e9809f017a00b407e812e805b074c067812500424b3404f80bd01a200e41fe88a5108200b411881e303aa105c0db409fa59a033c09282b703aa15ec0e681e1013e3ec401381ea83ab085410c82170afa3ec401381b6839b4b3401c80cf004208c442088a50806049415b8188837f15442bd92e3167500ae01580a5219106ee1de83c903e106c616e811e8303160425640a5836219940c084db014906c613385fd030219ac034418f9d361e6474c4181830216cc2fc85fd219a06062fc85fb0cca19a43f7829f0fed05ee7ab8e4b06763da20a7c7ab02fd05366f5832d1bf1040e2d980368003073c00040699eca3e241a88e5480571bb433e4027804e040c0e1812504e2137435a90db005609ba013c2fd05c6009c12e8271026a0f042018285114a01a40a7402784ba0f040a682011fd6009c59d8125018a09c20b6c8d703610476089811c82d70c9c3d14169828a1f2201ec03d0411055e0bf85b31caa3dd41a48f9a811f023c1948252826f022ca2141318a663e1a095c07302fd04a61a080150612) (ReplayFast.packedGroup 6 0x41a9812d02b603c406b8a7115b62ae4055c3e524ea3ecc0aa40a18332002400084190262028431581648143000420c813101ba0004026812d02b60594078807323fe4c0c022811f0ade1c6c3c980a10d523dda050c07301ba12b40e080cd12fe3dba04fc12d112a0592035c0770032067c08a806a812f4024029813480ef037408184a680df04d400a8053087217242e289110a1901ae375814880bb188c007403180623ce202bc0450076047c024c04701ba056c25380731ede17e48ff8128807705ec01d8e430666391a020c62302c900ee0bd834706a23d4a018cf47066a3cda004c00103360664018804900e2071c2a59481001215ac2b685070076015c02e8097090a1504036806b1e0e3c9c3788eb30d8a4dcc1ae8041068a41ec13c833721263dc2035d0f9019a060202ec049000200c4038804d00d614bc0cd8199009200040188071038e0a0c01d805700ee3aa4242806d1e623b347978f2b0bca01bc30a86e100ba045c45c88ff06b60ddc1ac407780ae06640008031009201c4a4085070ada15ac2a581c705060024026819b0a5e276403b86c526e60d74055802f068a41ec13c80ad21260cfc04f8ee91d7e3c4c03781330141027e04f8ea31d820924191835e813f185402e8ec71dda010419b405d80de017202bc03b00920664000803100e2071c141819b0a5e027c78e8eab1da23ce47a386c5026601bc30a834500ad028683a81d7008225ea04fc03b033200c401e86c51e39025e0248001006201c4026806ba606056a01dc001006201240388199033600ec0358f3880e3013403c847b015501ae026812f0a5e01ac055843700f20a0c7e38ed91d663db44948f7080d711ec3788ed902de3aca01dc049009a00c40cc819b0a5e10ec0388621038e0a0c01d8ed11dd2090c0358485022e01b477288b91dd623fc2f286e106b101ae7748ed10876071c091803d22023f1c19e8a1f067e3b9420e80f30f6900ee02481990876071c141862100e2066c297803b088e0d2c10788b711760d0c4358171212a04cc093403b8092066421d81c70012188403881d90062066c2978eab026601ac08b8541117602b4405803b0082397c5d68efc80d70a0c7a3833d1e7e03cc7a64067858a218c110405d8266015e8238116806300c4024c103009100c6081809b014206640368031290200242e6802f0166056a018c0a901ba04bc07c8045013608fc90a8057007a02840cd811f02461abc0188067220214ec19f87b100aa1fc404f83bb198a088c452884103f5015e054803d013602840cd811f024604bc0c58159021e1abc0368045009210e4880823f1f8e19fc19f8dbd0a12173401780b5019a025c16b83f8809301b40a64031825e077406f88b4804f01249f880490062442c357806d025e0174013862508fe4ddc05f93850812057c02b402780ba047c000806d025e151428380930962009c03d8134804f009c04940578152060c02b848c80bb01ac02480310d5e017405c86250b4219ec131833e817304bc2a281bd0dda2d1202ec06b221601b409786570812038c0cc8183091a015c2a2856d037a141c09b86ed03be20f43444057825e14fc2d0833f03ba3a22024c031025e06542a58625081100c6357806d025e047c02481850e1e0c1ca4080b90a9613ec2af856d0002015c0cd848d083e17f418d84ad00ba113c3f8924d02be1c8c05d814505221a24360890d01ae03140188cad18620e340df814a806315ec0188518818b29c455c83c112aa069202bc70f030a442c09793f123da4f1c2a080570ced01b609781cd017a072c014850127ca52b49b180450322128c0cd80b08053078435b86bd0f7603740e6811f0002073c2b6850700b20544229816500da125c343854b018a00a20f0c12f01ba03e405e81cd043d063e0c78e8483bb03740eac1a30add074e165873e8127024c00741d19b123ada0c8c12f001e02fc0c841cf81ba02f40e68001025e20840e780450ade27a40d1881d005e114c00780b1047e011c00c41cf9042037405e8001025e11244c19039116242bc40e862b030a19fc18d41cb8c0202f40e6812f01ba04e43e586af2866401c3b085071d2a40e46de800f016102f608f812f01e2072c5ab812f01e2072c0918cc70782073467f81cf023e514c35788a519d221042bd822f03a602f20e5c1d1039e048c34581cb245234545f1893d102a048c357832503a74aa4354886f08a606640b2862302fd072e1f281ca83a3073c09780f1039a047c091868b16a22c8c2be80b711de0f7c3308357030a258c187822b0d51073e09780f1023e048c000868b15b60f3c68a893f102e2ae4a288a70839b04bc37f81468393000417d406580ca3d5c7a9833d1eb501960328f69066a3e02032c333069e3db2004c065001106060c08008838f52cc00440b981720022014c029001104a60948008838b0a9400441c383ca00220e0c2650011062e0c58008837b0b34004406b80d600220ddced30011005600a8008836f0a3400441b1924e00220d6c2a70011067e35580088313080c00440f181e200220c3c9b7001105f63b9800882ef20dc004416d89e600220b2c5d90011056e309800882b3270c0044157932e00220aac711001105368668008829348d40044147a48e002209cd22d001104d68b58008825f164c004412d8b2a0022095c57f0011)))) (q (q (ReplayFast.packedGroup 6 0x14c42980cd121a112403d802f004e4dd4a18405b8002042456d800b018e29dc452805b05962a4a028c12d00022b2408483fb1596047c0578a7100a2002c53b80dd078215ec05583d7130a07dc89380fd0e4605140d4884311923f72028c001159616444ae8109150e0efc9ec8051267222940b3884100ea4c5c151882a811304b408180dd099213140448496821703ac55041098002048c55c4039800200e456d4075800e000430b4025825a00040038095026a005403b81b7243601d482b8025051d03fe0038001023e01b4383818901ae4ce453840fd825a261419c40bf824602fa07cc1d3205103ce094815a810304ac04040ed81ca0962013c123004d01f604a807c81bf02548fc40db812a0be2068c09523f5007e29d801e809b001c026406589160192065c103095903160038ba68097068402540c3800e0722060c00705e502fe003810881730394105407d800e01f2057c001015e0f9455c40af800229c2056c6bd12e902ae0008ac9154207e446e81b115b1022e4bf819c810f04b4078407f9f0203cc7cd407b812a4a9203ac001266d01ce0b28103025a131406e817f007651b425682c30d0d01ae284850700cf0594081812d098a03740bf803b0c4617f403381df215e12b2024c00100920062033c0530195008606e802080971ef42858014808706e480440319d2a181c2b7808b0b7d00b601680310336019408c8123083200b408780731d7e3db47ad8331065e012c789807b10aa3f0c021823904b63cbc46d811a80873f0c78981d71eb6010c0328123005a043c17982a300ce1c8415d80ff021602bc002811a80cf3db403591391e5d012e7ad8043005a095c130804b1e5e0bcc0e48e3f034e07641518295021601d407f80af1dd204cc1a5806680f70c8424081f5047209fc0e4407380e63d4c03280f3010d01ce032833502f901ae018806b0492090c77a83351de501ae789823b1e5d013620681c8801708e4096804d00d601c403d800b002601fc2268149015601cc042c60300bd01ce035804d047204b403d8071010a040c06e8073095902ae081812d0b9210e405886ce801708e4096804d00d604e406e800b089610ac21680070002103417982fb0122175c805831b1d2a0c4409e409183be1aa4998407ba0ca05647a4400b8272011411c804d00d601c408180dd000e3d24058801500f612b483e806d08b240f42e881490b7e10d43e1800a80f701ac026823900e2001c7a4808500e72eb4716406b8206037411c8077095201ac06880070246427a035c239020603742548077009a04e409686270df2435c07880fd00d6065a026c0ab02ca056c09c810301ba08e403d84ad20fa0064026817f0122188c21680e302521a1a026c1390002040c06e8239015601ec00c907d0246001c0ad808500e643d402680ad02520bca056c34d1bf501ee081815b00f601dc01d829d022501ee081811f0002056c03d817f00e603247b7407b8002056c9998053023e001c0b2812d0bfa188c189867901c6084400a812920ae3f3c03d850c8157056c08180dd04720684090868b095a01dc0298341000e048c179409f81c610ac022408584720212038c00100e1021604f8d05010a040c096838b1f560aec859409f82b60b1c0b2403b891a00ea04cc7a70082513200fd23f003e4612037d45316a1003e313800e80d3030c60340638dfa4202020d1870029008e096856e800f02b4020800700c6008c09181c5198d018e011812309c601a421881c31959010600381231989001e01181c5013e0f9403480410046138c36c83c1000e3404218806e800f01a404f806300d20104003933901ae0262031c3e500c60ab204fc11f0046138c1e0809f15c62d545ab837f080a22947dd914108622cea04fc0690082047c17082d716ae2c049698af6813304b404c406f8782100c4518fb324b6059c99c859100de13f41568ce681334fec621406f8782100c4528fbb1082205c45187b70afa49cc933922f1a2a076c2ad85ed0182036c34189090d3501a603480578246011e0008418808300040208047015a008c33884e3015200dc20f8123045a02ac56c404782462ae4023802301ba047c2718a7114ee0f940ab8ad908620dfca178ac8808f2b6c020c1c50047043c01180dd243a1bfc09c402b810624e2011c02b000201bc01181bb00e6027a011c00100d201bc020806501ba12940ba811f0056011c0568fc7087244042e485c50f1206640cd8099067e01540b68022808301040378001094a015a020c06f015a00ac13380411e76053204fd1ff025a13c2015c06900de05fc05681390056027a056c125027101be03480dd015a055c03740ad81ba000400e903d038204e408e814880df047c000806901ba1ad406680d3025a061c022806f034200bc03c807f016200ac264406f829a04b403780ed206501a609780ad00d2037400480450d5e02e405f8053019a40244f4801108aa00ba05fc10f00da037490e40b980d2043c06e806d243a04bc0a3810f00024ccc9c640b5801200da034c009021e02b403480ef021e061c0048705006d02b609780ad0e1a051a056c0090a4d02ae5648ab915b613f43e740a1824602ac06e8157014102ae03c8009127208fc30e83690f6204b4022808a814300040508009023e1064056812d02b603c406b8b5119fe02ac66040ad823e) (ReplayFast.packedGroup 6 0x1bc00680dd0d7a032c0668077085a02b40678fe70016040c00d800f01ae00ac0048449042601ec01380b88057003408e8591005202a44968063000632b429c88dd1906315c01f894f0f9100a623e8b8c801f003406e86bd019601dc21680ad019e3f9c1ed815b02922434044844d0c3a041407089bd01da03f40a9819c801b1e540014005800e01740b24003823e00ac01480dd000600140069451114a21040078975019602ec98b8ce6801f00ac0148053001a51444548813000a0fec001813902061a2c036802d008e4ce406b80ab01e2052436086e30c72003c0268037094a3882007c6bd00dd00361e08028800b00a41e08053024a00ac01494511152204c41780dd005a032c05d80af01ae052436086e7020602cc04680d9114a21044518fb300160f94007827f035606942a88555036a076c0028855001a2772016d4511152204c08183fb0d1601b437280470d824ce406b8148801f00ac014805328a22294454882f1082228c1f28003001e3ecc09281ab034a02cc2a882b28057000c5aa401f8176060200dc7bb00dd000e01483fb020604e400187ab0f5a006c05e801f032a4d8c01586730d2a0302015c09700ed007e05e854b2156311c2ed84790085006e0148053020604e400187ab0f5a006c1fd8047003e04c4015867308f200b2015c6390bce25040a483670d821b9c48d881702f1007e01481030272000c3d68199032a007c01580730052040c09c80030f5a06640ca801f0056423c282850300ce50c40ad401f87f6199c32d926501c600ca00dc3fb024a199c32d80e30036007c0ca9265006700cc216847902ca056ca188107002a03cc09f81050a1900ce339802d8032045c03b401f824a199c32d80e3010e007c016905b033a006403b80db009e00e4375912f029100b6024803a803f049433984790192030200dc0bd0036152c23c814c8037114405e800900ee199c32d80e308f201ac02040038272040c001804500360024050802d06d201e400c8077207a042c14e8050803703bc00880b1006e019400d87b1003e424428e819c803741a4019801a80cb02c400a4003827203bc0818087000606640ca84930922020c03d91cf01be10ac03280e1002a1efc36581130f61019609f831f0a1a1c5c05f4041885a04ac476402380960582001c02907f60194001807b008d000e01483fb0206019424981b90922067409c80ef0a5e01a422680230222124c165819d1316000c07c91a50d5a253c3d881a30081008e2488493014a01c44c5913f00460e8c1da881f022a180c08582a0804703fc01180e702760ae42864071852e0a5409a4069892606e40ce83fb0182030c2978491092603bc226844b01be027c21580e701221d14185900b01321ec2032c02907f602a4060806500e20322032c029001204e402680ef0206019405483fb01820d84051809d033601d403480230762050c4de407580ca112c06380a907f603041b080a3010e15ac03a80e906820afc0a08299003101d605483fb01820d843698075096e52ba063c27b018d01d609680bf01ee01d2096c71b230a16b43c940c78ca6031a034c341097a0ec40a14031825a075200dc12d0061003e034801a800f001c007400180020742095c12d03b9024e003809280bb001c02e40b7816e006a06ac00101a904a609682f4824f00040e0412586a6006a046c08d0035048600081b681cf04b4073411d80021c1a08dc12d0d9d046600080071e81045e0008196822b001c211401d80020072089c12d07090446096838a821f000488f410da486006a085c001025a486a084cd030035041e00091fe820b001c82b4101800e418a07fc12d0a4103f6096893081ef04b474a40d981b2006a078c105003503460038ce4818f04b426440b38222006a057c10d003502ae083801a814f001c63840a5800e000417b406f800e1fc2029c02900a6040c09680f1014a001c06388a500dd02960038cfe8103001c5a84053800e33f2014c123005200be0038cc08053048c662812d0052040c07840299646331c00d926301020024005810302721abc014813500ee014c6628be3171a03dc0668753005e451c22a814e8103000400d92630832164400581551f664b8c807404d8152013203ac09503be1aa421585da80b700bc4de80b3030100e606686a9009600ba00dc001000e04e400d810907f62b5401c87f1007a018435b805a80c304b400087bb02060374030920d05ea0702030c0071bd637f436e86e11c0201746fc405b8002001c00d810907f604e43f8803d0f76040c35e87cb150e0efc02d8015211e066c07f80c9001e02c202dc007000204241fd81390fe21af454383bf0f96006c08185030a0a054402d8435068203fa02dc01900c214aa01ec0070272040c93780cf12ea10a405680810f960c14295806102a100e609c801b020200e401e80010016006c1c78a748073006c0228277000204e4080810907f62b2c08f80af14e22b6c01c80c712de2ab2028c007025a04e4080818d1142040c05280a7092e42bc8d084c8807b02a406840338a7a067200dc11f000e0004564805102120fec56a80af00b62a1c00d8adb007a2b649ec8033114a01d40c28841001608c40858a76807b04b4000810903de06b4550803d04620aa4556405b80a2016c3dd81b11fce1af4096800901ba040c03b813513d2)) (q (ReplayFast.packedGroup 4 0x20e45a14005801a0012000c00f0002048c004800b000e04640b24007801a048c00480470016035c0818007004e24b4017400b81ba049c081815b029240f4009801d00f200640bb810902360212004c00d000604e4022810301ba1abc049806f001202c403680b50022005409a812108a641bc2838853011e008c092800b014e394439780d08047000c7c3807f0f2e3e12005c0ab065a3a5a000c00f024604e402680a5001a04e401580250f961a943e6868b019e0254072802d007a01b4005815b029201f4226810100be006402580290002183c0898d17015637aa000c1af03260674027800100460354160928e8053003400180290f1a063a014c60f1aa2044a005c09500da015c2c8800b01ae03ec07a80290b86012c1a0842d266a006402780330116058c0d9884d1f6621044519453064900ce0d79312805b00ac01280cf012a00b40b281490896016402591cf068100b624b804b012a1acc01b844d097e10b4252865e804b000c00681af0056033c04a87bb0242043c03b815b029224340128015085a0404858808900a900ae006812300de04e2007c1390246003a013c003024a0d92007c00d01ba040c005800f004e1af47f3812900ee032c42981a101a6016c357811d00c237ac01780c5125a026c0558d16804f0034037400f801a) (q (ReplayFast.packedGroup 3 0x1b44528b3b1082007c98b4005801a00040918009000a14bc0038b230006229442083c10042006c037803d167608c40868b0f15ee002c00b80c080130024091800116450026004800382e6000c0008035071219841ab8ae3080a0c641bd8b0f060e153c075939d001e2cec18f800b109224fc9198b5701ca1eec1ec803103f9003e000800f010100260018001114a210404083c100120dd41bd837f162a2c3c571800b1676003e0ae84770f9202da005c0010af604340d4816915ed002600681230002000c04088a710222294420816b004201bc01e8b3b021a2bdc4a887a0800b001408f802700020202003c0010006) (ReplayFast.packedGroup 0 0x23e040c0918001000a011c59180030d5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33234 : (runProg 6 (evenMask 217) (s33234,get4 s33234 0) p33234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h63 h64 h76 h80 h88 h92 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s33234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,Z4529,Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),Z5504,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z6638 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z128 65),Z3538,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1105,Z4808,Z1105,Z1105⟩,⟨Z1854,Z5661,Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R (R Z7100 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z353,Z3800,Z353,Z353⟩,⟨(R u29 Z1261 29),(R (R Z5234 u63 63) u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2110 109),(R (R Z5872 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u88 Z2882 88),(R Z7519 u92 92),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u76 Z546 76),Z4266,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1434 u12 12),Z5358,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6350,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3034,(R (R Z7797 u44 44) u108 108),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3357,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,Z4576,Z962,Z962⟩,⟨Z1727,Z5539,Z1727,Z1727⟩,⟨(R u49 Z2591 49),(R (R Z6724 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3613,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1146,(R (R Z4837 u63 63) u127 127),Z1146,Z1146⟩,⟨(R u102 Z1966 102),(R (R Z5716 u63 63) u127 127),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u102 Z2763 102),(R (R Z7181 u44 44) u108 108),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u88 Z389 88),Z3847,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1321,Z5266,Z1321,Z1321⟩,⟨Z2180,Z6016,Z2180,Z2180⟩,⟨Z2942,(R Z7585 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4322,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z5410,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6422 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7830 u44 44) u108 108),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z997,(R (R Z4705 u63 63) u127 127),Z997,Z997⟩,⟨(R Z1787 u39 39),(R (R Z5585 u63 63) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2645,(R (R Z6838 u64 64) u92 92),Z2645,Z2645⟩⟩,⟨⟨(R u14 Z258 14),Z3665,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u88 Z1183 88),Z4884,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u103 Z2023 103),(R (R Z5749 u63 63) u127 127),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2787,(R (R Z7275 u44 44) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z452 65),Z3881,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1358,Z5301,Z1358,Z1358⟩,⟨Z2232,Z6096,Z2232,Z2232⟩,⟨Z2973,(R Z7706 u92 92),Z2973,Z2973⟩⟩,⟨⟨Z776,Z4406,Z776,Z776⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5438,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2502 49),(R Z6524 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3498,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1027 88),Z4768,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1822,Z5633,Z1822,Z1822⟩,⟨Z2665,(R (R Z6991 u64 64) u92 92),Z2665,Z2665⟩⟩,⟨⟨Z317,Z3759,Z317,Z317⟩,⟨(R u88 Z1240 88),Z5206,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u103 Z2061 103),Z5845,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2852,Z7368,Z2852,Z2852⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4047 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1407 u92 92),Z5325,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2316 109),(R Z6192 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2993,(R (R Z7751 u44 44) u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4466 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z5462,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2521 113),Z6580,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z932,Z4537,Z932,Z932⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5508 u63 63) u127 127),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2557 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z147,Z3566,Z147,Z147⟩,⟨(R Z1118 u24 24),Z4813,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1863,Z5688,Z1863,Z1863⟩,⟨(R Z2731 u101 101),Z7128,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z366,Z3816,Z366,Z366⟩,⟨(R u93 Z1286 93),Z5242,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z5974,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u88 Z2886 88),Z7535,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z551,Z4294,Z551,Z551⟩,⟨(R u29 Z1468 29),Z5368,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z6374 u44 44) u108 108),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R Z3046 u127 127),(R (R (R Z7802 u44 44) u64 64) u108 108),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3384,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,Z4650,Z979,Z979⟩,⟨(R u102 Z1749 102),Z5545,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2605 113),Z6770,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3617,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1167,Z4846,Z1167,Z1167⟩,⟨(R u102 (R Z1972 u101 101) 102),Z5735,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u102 Z2770 102),(R (R Z7220 u44 44) u108 108),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z3857,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨Z1329,Z5273,Z1329,Z1329⟩,⟨(R Z2185 u108 108),Z6030,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2953,(R Z7604 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4349,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1491 93),Z5415,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6432,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3080⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1004,Z4709,Z1004,Z1004⟩,⟨(R u103 Z1796 103),(R (R Z5597 u63 63) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2649,(R Z6855 u64 64),Z2649,Z2649⟩⟩,⟨⟨Z276,Z3710,Z276,Z276⟩,⟨Z1200,(R (R Z4888 u63 63) u127 127),Z1200,Z1200⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5769,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u103 Z2816 103),Z7323,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u14 Z466 14),Z4001,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1365,Z5305,Z1365,Z1365⟩,⟨(R Z2238 u108 108),Z6120,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2979,(R (R (R Z7715 u44 44) u92 92) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4417 u63 63) u127 127),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1507 29),Z5443,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),Z6536,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1039 u92 92),Z4774,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1830,Z5643,Z1830,Z1830⟩,⟨Z2669,(R (R Z7009 u44 44) u108 108),Z2669,Z2669⟩⟩,⟨⟨(R Z325 u39 39),Z3763,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u88 Z1244 88),Z5211,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u103 Z2065 103),(R (R Z5852 u63 63) u127 127),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7377 u44 44) u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z529,Z4202,Z529,Z529⟩,⟨(R Z1411 u92 92),Z5333,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2321 109),(R Z6230 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2997,(R (R Z7769 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z894,Z4470,Z894,Z894⟩,⟨(R u29 Z1565 29),Z5471,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),(R Z6600 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3333,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,Z4542,Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5522,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),Z6668,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3582,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1124 88),Z4824,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1869 u108 108),Z5699,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2743,Z7140,Z2743,Z2743⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3823,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1299 93),Z5253,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,Z5992,Z2156,Z2156⟩,⟨(R u49 Z2901 49),Z7542,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z557,Z4306,Z557,Z557⟩,⟨(R u29 Z1473 29),Z5378,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),(R Z6398 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3050 u127 127),(R Z7816 u64 64),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3399,Z35,Z35⟩,⟨Z984,Z4666,Z984,Z984⟩,⟨Z1754,(R (R Z5571 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u113 Z2615 113),Z6800,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3633,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1172 u24 24),Z4854,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2008 103),Z5741,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u102 Z2774 102),(R (R Z7250 u44 44) u108 108),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z3866,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨Z1343,Z5292,Z1343,Z1343⟩,⟨Z2203,Z6050,Z2203,Z2203⟩,⟨Z2963,(R (R Z7613 u44 44) u108 108),Z2963,Z2963⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z4366 u63 63) u127 127),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1495 93),Z5419,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2477 80),(R Z6446 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3464,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1011 u24 24),(R (R Z4720 u63 63) u127 127),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1800,Z5603,Z1800,Z1800⟩,⟨Z2653,(R (R Z6866 u44 44) u108 108),Z2653,Z2653⟩⟩,⟨⟨(R u102 Z289 102),Z3719,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u88 Z1231 88),(R (R Z4897 u63 63) u127 127),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2048,Z5780,Z2048,Z2048⟩,⟨(R u103 Z2823 103),(R (R (R Z7346 u44 44) u92 92) u108 108),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z483 u12 12),Z4030,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1374,(R (R Z5309 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u45 Z2297 45),(R (R Z6142 u44 44) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2985,(R (R Z7731 u64 64) u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4422,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1527 93),Z5450,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),Z6548,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3202⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3521,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1065,(R (R Z4783 u63 63) u127 127),Z1065,Z1065⟩,⟨(R Z1839 u44 44),(R (R Z5649 u63 63) u127 127),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2673,(R Z7035 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z340,Z3769,Z340,Z340⟩,⟨(R u88 Z1248 88),Z5218,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u102 Z2069 102),(R (R Z5862 u63 63) u127 127),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u88 Z2873 88),(R Z7490 u92 92),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z536 u12 12),Z4240,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1417,Z5340,Z1417,Z1417⟩,⟨Z2329,Z6256,Z2329,Z2329⟩,⟨Z3009,(R (R Z7779 u44 44) u108 108),Z3009,Z3009⟩⟩,⟨⟨Z906,Z4500,Z906,Z906⟩,⟨(R u93 Z1582 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),Z6612,(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,(R (R Z4549 u63 63) u127 127),Z954,Z954⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5531 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),(R Z6700 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3591,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1135 88),Z4833,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u102 Z1962 102),(R (R Z5706 u63 63) u127 127),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2752,(R (R Z7155 u44 44) u108 108),Z2752,Z2752⟩⟩,⟨⟨(R u88 Z385 88),Z3830,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1310,Z5262,Z1310,Z1310⟩,⟨Z2161,(R (R Z6004 u44 44) u108 108),Z2161,Z2161⟩,⟨(R u113 Z2928 113),(R Z7556 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4313,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5399,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2421 109),(R Z6408 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3056,(R (R Z7821 u44 44) u108 108),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R (R Z4690 u63 63) u127 127),Z989,Z989⟩,⟨Z1762,Z5579,Z1762,Z1762⟩,⟨Z2628,Z6812,Z2628,Z2628⟩⟩,⟨⟨(R Z244 u101 101),Z3649,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u88 Z1179 88),(R (R Z4858 u63 63) u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u103 Z2012 103),Z5745,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2778,(R (R Z7265 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1354 u92 92),Z5296,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2212 u44 44),(R (R Z6076 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2968,(R (R (R Z7698 u44 44) u92 92) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u80 Z755 80),Z4394,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1499 93),Z5425,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2492 49),(R (R (R Z6506 u44 44) u92 92) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1019,(R (R Z4728 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1815,Z5612,Z1815,Z1815⟩,⟨Z2661,(R Z6931 u64 64),Z2661,Z2661⟩⟩,⟨⟨Z302,Z3738,Z302,Z302⟩,⟨(R u88 Z1236 88),(R (R Z4902 u63 63) u127 127),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z5787 u63 63) u127 127),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2840,(R (R Z7363 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z499 76),Z4041,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1401,Z5314,Z1401,Z1401⟩,⟨(R u45 Z2304 45),(R Z6168 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2989,(R Z7747 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4450,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),Z5454,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2516 113),Z6564,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3528,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z4800,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,Z5653,Z1847,Z1847⟩,⟨Z2677,(R (R Z7061 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u103 Z344 103),Z3794,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1252 88),Z5229,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨Z2073,(R (R Z5867 u63 63) u127 127),Z2073,Z2073⟩,⟨Z2877,(R Z7500 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4252 u63 63) u127 127),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1424,Z5348,Z1424,Z1424⟩,⟨(R u45 Z2335 45),Z6284,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3024 u63 63),(R Z7786 u64 64),(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩,⟨⟨Z921,(R (R Z4512 u63 63) u127 127),Z921,Z921⟩,⟨(R Z1604 u127 127),(R (R Z5498 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2549 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z927,Z4531,Z927,Z927⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5505 u63 63) u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3540,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1114,Z4810,Z1114,Z1114⟩,⟨Z1856,(R (R Z5662 u63 63) u127 127),Z1856,Z1856⟩,⟨(R u49 Z2687 49),(R Z7119 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z354,Z3810,Z354,Z354⟩,⟨(R u29 Z1267 29),Z5236,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2115 109),Z5954,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2883,(R (R Z7521 u64 64) u92 92),Z2883,Z2883⟩⟩,⟨⟨(R u76 Z547 76),Z4270,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1436 u12 12),Z5359,(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u109 Z2358 109),Z6352,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3035,(R (R Z7798 u44 44) u108 108),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,Z4584,Z967,Z967⟩,⟨(R Z1735 u38 38),Z5540,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2602 113),(R Z6747 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3614,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1148,Z4838,Z1148,Z1148⟩,⟨(R u102 Z1967 102),Z5732,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2764,(R (R Z7208 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u80 Z390 80),Z3849,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1322,(R (R Z5267 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2182,Z6024,Z2182,Z2182⟩,⟨Z2946,(R (R Z7587 u64 64) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4325,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5411 u63 63) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6424 u44 44) u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R (R Z7831 u44 44) u64 64) u108 108),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3454,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z998,(R (R Z4706 u63 63) u127 127),Z998,Z998⟩,⟨(R Z1788 u39 39),(R (R Z5586 u63 63) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2646,(R (R Z6841 u44 44) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u14 Z261 14),Z3668,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u88 Z1184 88),Z4885,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5750,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2794,(R (R (R Z7277 u44 44) u64 64) u108 108),Z2794,Z2794⟩⟩,⟨⟨Z455,Z3947,Z455,Z455⟩,⟨(R Z1359 u92 92),(R (R Z5302 u63 63) u127 127),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2235,(R Z6098 u64 64),Z2235,Z2235⟩,⟨Z2975,(R Z7708 u92 92),Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4408,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1504 29),Z5439,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2505 49),(R Z6528 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1028 88),Z4770,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1824,Z5635,Z1824,Z1824⟩,⟨Z2666,(R (R Z6994 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R Z322 u39 39),Z3760,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1241 88),(R (R Z5207 u63 63) u127 127),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u103 Z2062 103),(R (R Z5846 u63 63) u127 127),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7369 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4048 u63 63) u127 127),Z512,Z512⟩,⟨(R Z1408 u92 92),(R (R Z5326 u63 63) u127 127),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z6208 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2994,(R (R Z7752 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4467 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5463 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2522,Z6584,Z2522,Z2522⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3327,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z933,Z4538,Z933,Z933⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5516,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2558 113),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z148,Z3572,Z148,Z148⟩,⟨(R Z1119 u24 24),Z4814,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1865 u108 108),(R (R Z5692 u63 63) u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2734,(R (R Z7130 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3817,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),Z5244,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z5978,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2887,(R Z7538 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z554,Z4296,Z554,Z554⟩,⟨(R u29 Z1469 29),Z5371,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,(R (R Z6376 u44 44) u108 108),Z2382,Z2382⟩,⟨(R Z3047 u127 127),Z7804,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,Z4654,Z980,Z980⟩,⟨(R u102 Z1750 102),(R (R Z5550 u63 63) u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2612 113),(R (R Z6772 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z190,Z3618,Z190,Z190⟩,⟨(R Z1169 u24 24),Z4847,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5736,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2771,(R (R (R Z7241 u44 44) u92 92) u108 108),Z2771,Z2771⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z3860,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨Z1330,Z5274,Z1330,Z1330⟩,⟨(R Z2186 u108 108),Z6034,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2958,(R (R Z7605 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4350,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5416 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2470 80),Z6436,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3083⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3460,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1005,Z4716,Z1005,Z1005⟩,⟨(R u103 Z1797 103),Z5598,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2650,(R (R Z6856 u44 44) u108 108),Z2650,Z2650⟩⟩,⟨⟨(R u102 Z277 102),Z3713,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u88 Z1228 88),(R (R Z4893 u63 63) u127 127),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z5773 u63 63) u127 127),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2817,Z7324,Z2817,Z2817⟩⟩,⟨⟨(R u14 Z476 14),Z4006,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1368,(R (R Z5306 u63 63) u127 127),Z1368,Z1368⟩,⟨(R Z2239 u108 108),Z6130,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2982,(R (R (R Z7716 u44 44) u92 92) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4418 u63 63) u127 127),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5444,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2509 113),Z6540,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3506,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1042,Z4777,Z1042,Z1042⟩,⟨Z1831,Z5644,Z1831,Z1831⟩,⟨Z2670,(R (R Z7016 u44 44) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u103 Z330 103),Z3764,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1245 88),Z5215,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u103 Z2066 103),(R (R Z5856 u63 63) u127 127),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2867,(R (R Z7378 u44 44) u108 108),Z2867,Z2867⟩⟩,⟨⟨Z531,Z4206,Z531,Z531⟩,⟨Z1412,Z5335,Z1412,Z1412⟩,⟨(R u109 Z2323 109),(R Z6232 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2998,(R Z7775 u64 64),Z2998,Z2998⟩⟩,⟨⟨Z900,Z4486,Z900,Z900⟩,⟨(R u29 Z1567 29),(R (R Z5472 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),(R (R Z6602 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,Z4545,Z943,Z943⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5525,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6672 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3585,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 Z1132 88),(R (R Z4825 u63 63) u127 127),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1870 u108 108),Z5700,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2745,Z7143,Z2745,Z2745⟩⟩,⟨⟨Z380,Z3825,Z380,Z380⟩,⟨Z1304,Z5255,Z1304,Z1304⟩,⟨(R Z2157 u44 44),Z5996,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2916,(R (R Z7546 u44 44) u108 108),Z2916,Z2916⟩⟩,⟨⟨Z564,(R (R Z4310 u63 63) u127 127),Z564,Z564⟩,⟨(R u29 Z1474 29),Z5380,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2409 109),(R Z6399 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3051 u127 127),(R (R Z7818 u44 44) u108 108),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3401,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,(R (R Z4670 u63 63) u127 127),Z985,Z985⟩,⟨(R u102 Z1755 102),(R (R Z5576 u63 63) u127 127),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2616 113),(R Z6805 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1173 u24 24),Z4855,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2009 103),(R (R Z5742 u63 63) u127 127),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2775,(R (R Z7258 u44 44) u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1350,Z5293,Z1350,Z1350⟩,⟨Z2209,(R Z6058 u92 92),Z2209,Z2209⟩,⟨Z2964,(R (R (R Z7617 u44 44) u64 64) u108 108),Z2964,Z2964⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4367 u63 63) u127 127),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1496 93),Z5420,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2481 80),(R Z6448 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3467,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1015 u24 24),Z4722,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u103 Z1808 103),Z5605,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2654,(R (R Z6867 u44 44) u108 108),Z2654,Z2654⟩⟩,⟨⟨(R u102 Z292 102),Z3724,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u88 Z1232 88),Z4899,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2049,Z5781,Z2049,Z2049⟩,⟨(R u103 Z2829 103),Z7353,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z488 76),Z4032,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1381,Z5310,Z1381,Z1381⟩,⟨(R u45 Z2298 45),(R (R Z6144 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2986,(R (R Z7734 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4426,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1528 93),Z5451,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2513 113),Z6552,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z4786,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1840 u44 44),Z5650,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2674,Z7055,Z2674,Z2674⟩⟩,⟨⟨(R u103 Z341 103),Z3773,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1249 88),Z5219,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u102 Z2070 102),Z5863,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2874,Z7491,Z2874,Z2874⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4249 u63 63) u127 127),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1418,Z5341,Z1418,Z1418⟩,⟨(R u45 Z2330 45),Z6260,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3021 u63 63),(R (R Z7780 u44 44) u108 108),(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨Z907,(R (R Z4509 u63 63) u127 127),Z907,Z907⟩,⟨(R u93 Z1590 93),Z5494,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),Z6620,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z955,(R (R Z4550 u63 63) u127 127),Z955,Z955⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5535,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),Z6704,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3594,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u88 Z1136 88),Z4834,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u102 Z1963 102),(R (R Z5707 u63 63) u127 127),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2757 u38 38),(R (R Z7156 u44 44) u108 108),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z386,Z3832,Z386,Z386⟩,⟨Z1315,Z5263,Z1315,Z1315⟩,⟨Z2170,Z6006,Z2170,Z2170⟩,⟨(R u113 Z2933 113),(R Z7565 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4314,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1484 93),(R (R Z5402 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6412,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3061,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3427,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z991,(R (R Z4691 u63 63) u127 127),Z991,Z991⟩,⟨Z1765,(R (R Z5580 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2633,(R Z6817 u64 64),Z2633,Z2633⟩⟩,⟨⟨Z247,Z3651,Z247,Z247⟩,⟨(R u88 Z1180 88),Z4861,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2013 103),(R (R Z5746 u63 63) u127 127),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u102 Z2779 102),Z7266,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1355 u92 92),(R (R Z5297 u63 63) u127 127),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2229,Z6084,Z2229,Z2229⟩,⟨Z2969,(R Z7701 u92 92),Z2969,Z2969⟩⟩,⟨⟨(R u80 Z757 80),Z4396,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1500,Z5426,Z1500,Z1500⟩,⟨(R u49 Z2493 49),(R (R (R Z6508 u44 44) u92 92) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨Z87,Z3493,Z87,Z87⟩,⟨(R u88 Z1021 88),(R (R Z4730 u63 63) u127 127),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1818,Z5613,Z1818,Z1818⟩,⟨Z2662,(R Z6958 u64 64),Z2662,Z2662⟩⟩,⟨⟨Z305,Z3741,Z305,Z305⟩,⟨(R u88 Z1237 88),(R (R Z4903 u63 63) u127 127),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R Z5788 u63 63) u127 127),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2841,Z7364,Z2841,Z2841⟩⟩,⟨⟨(R u76 Z500 76),Z4042,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1403,Z5315,Z1403,Z1403⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6170,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2990,(R (R Z7748 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4452,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1535 93),Z5458,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),(R Z6568 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z4801,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z5658,Z1848,Z1848⟩,⟨Z2678,Z7086,Z2678,Z2678⟩⟩,⟨⟨(R u103 Z345 103),Z3795,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1253 88),Z5230,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2083,(R (R Z5868 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2878,(R Z7514 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z543 76),Z4254,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1426,Z5349,Z1426,Z1426⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6288,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3028,(R Z7790 u64 64),Z3028,Z3028⟩⟩,⟨⟨Z922,Z4513,Z922,Z922⟩,⟨Z1606,Z5500,Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3323,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z930,Z4534,Z930,Z930⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5506,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R (R Z6643 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3559,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1116 u24 24),Z4811,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1857,Z5667,Z1857,Z1857⟩,⟨(R u49 Z2688 49),(R (R (R Z7121 u44 44) u92 92) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z357,Z3811,Z357,Z357⟩,⟨Z1278,Z5237,Z1278,Z1278⟩,⟨(R u109 Z2116 109),Z5958,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u88 Z2884 88),(R (R Z7524 u44 44) u108 108),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u76 Z548 76),Z4286,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1437 u12 12),Z5360,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6358 u92 92),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3041,(R (R Z7800 u44 44) u108 108),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,(R (R Z4587 u63 63) u127 127),Z970,Z970⟩,⟨Z1736,(R (R Z5541 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2603 113),(R (R Z6757 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3615,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1160,Z4842,Z1160,Z1160⟩,⟨(R u102 Z1969 102),Z5733,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2768 102),(R Z7214 u64 64),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u88 Z391 88),Z3852,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1323,Z5270,Z1323,Z1323⟩,⟨(R Z2183 u108 108),(R Z6026 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2949,(R (R Z7590 u44 44) u108 108),Z2949,Z2949⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4326,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1489 93),Z5413,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6426,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R (R Z7832 u44 44) u64 64) u108 108),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3455,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,(R (R Z4707 u63 63) u127 127),Z999,Z999⟩,⟨Z1789,Z5588,Z1789,Z1789⟩,⟨Z2647,(R Z6847 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u14 Z264 14),Z3691,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1186,Z4886,Z1186,Z1186⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R Z5751 u63 63) u127 127),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R Z2810 u39 39),Z7311,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z459,Z3989,Z459,Z459⟩,⟨Z1360,Z5303,Z1360,Z1360⟩,⟨(R Z2236 u108 108),(R Z6100 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2976,(R (R Z7711 u64 64) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4414,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1505 29),Z5441,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2506 113),(R (R Z6530 u64 64) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3501,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,Z4771,Z1031,Z1031⟩,⟨Z1825,(R (R Z5637 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2667,(R (R Z7002 u44 44) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R Z323 u39 39),Z3761,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1242 88),Z5209,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u103 Z2063 103),(R (R Z5849 u63 63) u127 127),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7370 u44 44) u108 108),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z524,Z4190,Z524,Z524⟩,⟨(R Z1409 u92 92),Z5328,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2318 109),Z6224,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2995,(R (R (R Z7753 u44 44) u64 64) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4468 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),Z5467,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2523 49),Z6588,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3328,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z934,Z4540,Z934,Z934⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5519,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨Z2574,(R (R (R Z6651 u44 44) u64 64) u108 108),Z2574,Z2574⟩⟩,⟨⟨Z154,Z3575,Z154,Z154⟩,⟨(R Z1121 u24 24),Z4819,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1866 u108 108),(R (R Z5697 u63 63) u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2736,(R (R Z7138 u44 44) u108 108),Z2736,Z2736⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3820,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),Z5245,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2133,Z5980,Z2133,Z2133⟩,⟨Z2893,(R (R Z7539 u44 44) u108 108),Z2893,Z2893⟩⟩,⟨⟨Z555,Z4297,Z555,Z555⟩,⟨(R u29 Z1470 29),(R (R Z5372 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),Z6378,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3048 u127 127),(R Z7807 u64 64),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3393,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z981,Z4656,Z981,Z981⟩,⟨(R u102 Z1751 102),Z5567,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2613 113),Z6793,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z194,Z3619,Z194,Z194⟩,⟨(R Z1170 u24 24),(R (R Z4848 u63 63) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z5737 u63 63) u127 127),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u102 Z2772 102),(R (R Z7247 u64 64) u92 92),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u80 Z397 80),Z3861,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1341,Z5275,Z1341,Z1341⟩,⟨(R Z2188 u108 108),Z6036,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2959,(R Z7611 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4361,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1493 93),(R (R Z5417 u63 63) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2471 80),Z6440,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3089⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3462,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1009,(R (R Z4718 u63 63) u127 127),Z1009,Z1009⟩,⟨(R u103 Z1798 103),Z5601,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2651,(R Z6862 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u102 Z283 102),Z3715,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u88 Z1229 88),Z4895,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2030,(R (R Z5778 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u103 Z2819 103),(R (R Z7325 u44 44) u108 108),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u14 Z477 14),Z4012,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1369,Z5307,Z1369,Z1369⟩,⟨(R Z2240 u108 108),Z6132,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2983,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4419 u63 63) u127 127),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1509 29),Z5448,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2510 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3512,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),Z4781,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z5645,Z1834,Z1834⟩,⟨Z2671,(R (R (R Z7021 u44 44) u64 64) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u103 Z333 103),Z3765,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1246 88),Z5216,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u102 Z2067 102),(R (R Z5859 u63 63) u127 127),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2871,(R (R Z7380 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R Z533 u12 12),Z4226,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1414,Z5338,Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z6238,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2999,(R (R Z7776 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z904,Z4488,Z904,Z904⟩,⟨(R u93 Z1580 93),Z5489,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2527 49),(R (R Z6603 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z944,Z4546,Z944,Z944⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5527,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z6680,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3586,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u88 Z1133 88),Z4828,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5701 u63 63) u127 127),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2747,(R (R Z7145 u44 44) u108 108),Z2747,Z2747⟩⟩,⟨⟨(R u80 Z381 80),Z3827,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1307,(R (R Z5257 u63 63) u127 127),Z1307,Z1307⟩,⟨(R Z2158 u44 44),Z5998,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2921 113),(R (R Z7550 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4311 u63 63) u127 127),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1476 29),(R (R Z5381 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6400 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3052,(R (R Z7819 u44 44) u108 108),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3412,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,(R (R Z4671 u63 63) u127 127),Z986,Z986⟩,⟨(R u102 Z1756 102),Z5577,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2617 113),(R Z6807 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1175 88),Z4856,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 Z2010 103),Z5743,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u102 Z2776 102),Z7261,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R Z429 u13 13),Z3873,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1352,Z5294,Z1352,Z1352⟩,⟨(R Z2210 u44 44),Z6070,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2965,(R Z7622 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4368 u63 63) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1497 93),Z5421,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2482 u108 108),(R Z6500 u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1016 88),(R (R Z4726 u63 63) u127 127),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u103 Z1809 103),Z5606,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2659,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2659,Z2659⟩⟩,⟨⟨(R Z294 u78 78),Z3733,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 Z1233 88),(R (R Z4900 u63 63) u127 127),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2050,(R (R Z5782 u63 63) u127 127),Z2050,Z2050⟩,⟨(R u103 Z2832 103),(R (R Z7355 u44 44) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z489 76),Z4036,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1382,(R (R Z5311 u63 63) u127 127),Z1382,Z1382⟩,⟨(R u45 Z2300 45),Z6152,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2987,(R Z7740 u64 64),Z2987,Z2987⟩⟩,⟨⟨Z830,Z4442,Z830,Z830⟩,⟨(R u93 Z1530 93),Z5452,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2514 113),Z6556,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3525,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z4797,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1844 u44 44),(R (R Z5651 u63 63) u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2675,Z7059,Z2675,Z2675⟩⟩,⟨⟨(R u103 Z342 103),Z3774,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1250 88),Z5220,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u102 Z2071 102),(R (R Z5865 u63 63) u127 127),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u88 Z2875 88),Z7492,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4250 u63 63) u127 127),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1420,Z5342,Z1420,Z1420⟩,⟨(R u45 Z2332 45),(R (R Z6268 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3022 u63 63),(R (R (R Z7781 u44 44) u64 64) u108 108),(R Z3022 u63 63),(R Z3022 u63 63)⟩⟩,⟨⟨Z908,(R (R Z4510 u63 63) u127 127),Z908,Z908⟩,⟨(R u93 Z1591 93),Z5496,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),(R Z6626 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z959,(R (R Z4551 u63 63) u127 127),Z959,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5537,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6706 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3595,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 Z1137 88),Z4835,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u102 Z1964 102),Z5710,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z2759 u38 38),(R (R (R Z7157 u44 44) u64 64) u108 108),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z3840,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨Z1316,Z5264,Z1316,Z1316⟩,⟨Z2171,Z6008,Z2171,Z2171⟩,⟨(R u113 Z2934 113),(R (R (R Z7581 u44 44) u92 92) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4317,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1485 93),Z5408,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,Z6416,Z2435,Z2435⟩,⟨Z3067,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3430,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,(R (R Z4692 u63 63) u127 127),Z992,Z992⟩,⟨Z1773,(R (R Z5583 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2642,(R Z6831 u92 92),Z2642,Z2642⟩⟩,⟨⟨(R u14 Z249 14),Z3656,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u88 Z1181 88),Z4866,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 Z2021 103),Z5747,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u102 Z2780 102),Z7268,(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1356 u92 92),Z5299,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2230,Z6092,Z2230,Z2230⟩,⟨Z2970,(R (R Z7704 u64 64) u92 92),Z2970,Z2970⟩⟩,⟨⟨(R u80 Z758 80),Z4402,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1501 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2496 49),(R Z6510 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,⟨(R u88 Z1022 88),(R (R Z4731 u63 63) u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1819,Z5615,Z1819,Z1819⟩,⟨Z2663,(R Z6970 u64 64),Z2663,Z2663⟩⟩,⟨⟨Z308,Z3756,Z308,Z308⟩,⟨(R u88 Z1238 88),Z5193,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u103 (R u102 Z2059 102) 103),(R (R Z5842 u63 63) u127 127),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2843,Z7365,Z2843,Z2843⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4045 u63 63) u127 127),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1404,Z5321,Z1404,Z1404⟩,⟨(R u109 Z2313 109),Z6180,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2991,(R (R Z7749 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4458,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1552 u78 78),Z5459,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2518 113),(R (R Z6574 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3533,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),Z4802,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1850,Z5659,Z1850,Z1850⟩,⟨Z2679,(R Z7096 u92 92),Z2679,Z2679⟩⟩,⟨⟨(R u103 Z346 103),Z3797,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1254,Z5232,Z1254,Z1254⟩,⟨(R u45 Z2084 45),(R (R Z5870 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u88 Z2879 88),(R (R (R Z7515 u44 44) u92 92) u108 108),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u76 Z544 76),Z4258,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1428,Z5352,Z1428,Z1428⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6290 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3029,Z7792,Z3029,Z3029⟩⟩,⟨⟨Z923,Z4516,Z923,Z923⟩,⟨(R (R Z1627 u16 16) u24 24),Z5501,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2551 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3324,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z931,Z4536,Z931,Z931⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5507 u63 63) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z141,Z3564,Z141,Z141⟩,⟨(R Z1117 u24 24),(R (R Z4812 u63 63) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1860,(R (R Z5671 u63 63) u127 127),Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R (R Z7127 u64 64) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z360,Z3813,Z360,Z360⟩,⟨(R u93 Z1281 93),Z5240,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z5968,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2885 88),(R (R Z7532 u44 44) u108 108),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z550,Z4293,Z550,Z550⟩,⟨(R Z1439 u12 12),(R (R Z5362 u63 63) u127 127),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2361 109),(R Z6360 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3045,(R (R Z7801 u44 44) u108 108),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,(R (R Z4588 u63 63) u127 127),Z971,Z971⟩,⟨(R Z1737 u38 38),Z5544,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2604 113),Z6766,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3616,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1161,Z4845,Z1161,Z1161⟩,⟨(R u102 (R Z1971 u101 101) 102),Z5734,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2769,(R Z7216 u92 92),Z2769,Z2769⟩⟩,⟨⟨Z392,Z3854,Z392,Z392⟩,⟨Z1327,Z5271,Z1327,Z1327⟩,⟨(R Z2184 u108 108),(R Z6028 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2952,(R (R Z7598 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4342,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1490 93),(R (R Z5414 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6428,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3079,(R Z7836 u64 64),Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1003,(R (R Z4708 u63 63) u127 127),Z1003,Z1003⟩,⟨(R Z1791 u39 39),Z5593,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2648,(R (R Z6849 u44 44) u108 108),Z2648,Z2648⟩⟩,⟨⟨(R Z270 u38 38),Z3708,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1193,Z4887,Z1193,Z1193⟩,⟨(R u103 (R Z2026 u101 101) 103),(R (R Z5752 u63 63) u127 127),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z7313 u44 44) u108 108),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R u14 Z465 14),Z3998,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1362,Z5304,Z1362,Z1362⟩,⟨(R Z2237 u108 108),Z6118,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2978,(R (R (R Z7712 u44 44) u92 92) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4416,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5442 u63 63) u127 127),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2507 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3503,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1034 88),Z4773,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1828,(R (R Z5642 u63 63) u127 127),Z1828,Z1828⟩,⟨Z2668,(R Z7008 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R Z324 u39 39),Z3762,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u88 Z1243 88),Z5210,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u103 Z2064 103),(R (R Z5851 u63 63) u127 127),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7376 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z525,Z4194,Z525,Z525⟩,⟨(R Z1410 u92 92),Z5329,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2320 109),Z6228,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2996,(R Z7758 u64 64),Z2996,Z2996⟩⟩,⟨⟨Z883,Z4469,Z883,Z883⟩,⟨(R u29 Z1564 29),Z5468,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),Z6596,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3331,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z936,Z4541,Z936,Z936⟩,⟨Z1659,(R (R Z5520 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2575,(R (R (R Z6652 u44 44) u64 64) u108 108),Z2575,Z2575⟩⟩,⟨⟨Z160,Z3581,Z160,Z160⟩,⟨(R u88 Z1122 88),Z4820,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1868 u108 108),Z5698,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2738,Z7139,Z2738,Z2738⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3821,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1293 93),(R (R Z5246 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2136,(R Z5986 u92 92),Z2136,Z2136⟩,⟨(R u49 Z2895 49),Z7540,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z556,Z4299,Z556,Z556⟩,⟨(R u29 Z1472 29),Z5377,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2386 45),Z6392,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3049,Z7813,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z983,Z4662,Z983,Z983⟩,⟨Z1753,Z5569,Z1753,Z1753⟩,⟨(R u113 Z2614 113),(R Z6795 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3620,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1171 u24 24),Z4852,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5739,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2773,Z7248,Z2773,Z2773⟩⟩,⟨⟨(R u88 Z398 88),Z3864,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1342,(R (R Z5276 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨Z2962,(R (R Z7612 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨Z724,Z4362,Z724,Z724⟩,⟨(R u93 Z1494 93),Z5418,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u80 Z2476 80),Z6444,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1010 u24 24),(R (R Z4719 u63 63) u127 127),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1799,Z5602,Z1799,Z1799⟩,⟨Z2652,(R (R Z6863 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u102 Z286 102),Z3716,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u88 Z1230 88),Z4896,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2047,Z5779,Z2047,Z2047⟩,⟨Z2820,(R Z7344 u92 92),Z2820,Z2820⟩⟩,⟨⟨(R u14 Z478 14),Z4022,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1370,Z5308,Z1370,Z1370⟩,⟨Z2241,Z6138,Z2241,Z2241⟩,⟨Z2984,(R (R Z7722 u64 64) u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4420 u63 63) u127 127),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5449,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2511 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3200⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3517,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1057 29),Z4782,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1837,(R (R Z5646 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2672,(R Z7030 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u103 Z336 103),Z3767,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1247 88),Z5217,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u102 Z2068 102),(R (R Z5861 u63 63) u127 127),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2872,(R (R (R Z7382 u44 44) u64 64) u108 108),Z2872,Z2872⟩⟩,⟨⟨(R Z535 u12 12),Z4236,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1415,(R (R Z5339 u63 63) u127 127),Z1415,Z1415⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6244,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3003,(R (R Z7778 u44 44) u108 108),Z3003,Z3003⟩⟩,⟨⟨Z905,Z4491,Z905,Z905⟩,⟨(R u93 Z1581 93),Z5490,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z953,Z4548,Z953,Z953⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5528,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6688 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3589,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 Z1134 88),Z4831,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u102 Z1961 102),(R (R Z5704 u63 63) u127 127),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2749,(R (R Z7152 u44 44) u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u80 Z384 80),Z3829,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1309,Z5261,Z1309,Z1309⟩,⟨(R Z2159 u44 44),(R (R Z6002 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2927 113),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4312 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1477 29),Z5398,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6406 u92 92),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3054,(R (R Z7820 u44 44) u108 108),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z988,(R (R Z4672 u63 63) u127 127),Z988,Z988⟩,⟨(R u102 Z1757 102),Z5578,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2626,Z6809,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),Z3647,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1177 88),Z4857,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2011 103),Z5744,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u102 Z2777 102),Z7262,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5295,Z1353,Z1353⟩,⟨(R Z2211 u44 44),(R (R Z6074 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2967,(R (R (R Z7690 u44 44) u92 92) u108 108),Z2967,Z2967⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4370,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1498 93),Z5424,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2490 49),(R Z6504 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1018,(R (R Z4727 u63 63) u127 127),Z1018,Z1018⟩,⟨(R u103 Z1810 103),(R (R Z5607 u63 63) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2660,(R Z6873 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z300,Z3735,Z300,Z300⟩,⟨(R u88 Z1234 88),Z4901,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R (R Z2054 u38 38) u39 39),(R (R Z5785 u63 63) u127 127),(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R Z2835 u127 127),Z7362,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z495,Z4037,Z495,Z495⟩,⟨Z1400,(R (R Z5312 u63 63) u127 127),Z1400,Z1400⟩,⟨(R u45 Z2302 45),(R Z6166 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2988,(R (R Z7741 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4447,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),Z6560,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3527,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),(R (R Z4798 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,(R (R Z5652 u63 63) u127 127),Z1845,Z1845⟩,⟨Z2676,Z7060,Z2676,Z2676⟩⟩,⟨⟨Z343,Z3793,Z343,Z343⟩,⟨(R u88 Z1251 88),(R (R Z5221 u63 63) u127 127),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨(R u102 Z2072 102),Z5866,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u88 Z2876 88),Z7495,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4251 u63 63) u127 127),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1422,Z5347,Z1422,Z1422⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6272,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3023,Z7783,Z3023,Z3023⟩⟩,⟨⟨Z920,(R (R Z4511 u63 63) u127 127),Z920,Z920⟩,⟨(R u93 Z1593 93),Z5497,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),(R Z6628 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3355,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,(R (R Z4552 u63 63) u127 127),Z960,Z960⟩,⟨Z1712,Z5538,Z1712,Z1712⟩,⟨(R u49 Z2590 49),(R Z6712 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3596,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1140,Z4836,Z1140,Z1140⟩,⟨(R u102 Z1965 102),Z5715,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2762,(R Z7162 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u80 Z388 80),Z3843,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1317,Z5265,Z1317,Z1317⟩,⟨Z2179,Z6012,Z2179,Z2179⟩,⟨(R u113 Z2939 113),(R Z7582 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4318,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z5409,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6420,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R (R Z7829 u44 44) u64 64) u108 108),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z993,Z4702,Z993,Z993⟩,⟨Z1774,Z5584,Z1774,Z1774⟩,⟨Z2644,(R Z6833 u92 92),Z2644,Z2644⟩⟩,⟨⟨(R u14 Z255 14),Z3661,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u88 Z1182 88),(R (R Z4867 u63 63) u127 127),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u103 Z2022 103),Z5748,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2782,(R (R Z7272 u44 44) u108 108),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1357 u92 92),Z5300,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2231,Z6094,Z2231,Z2231⟩,⟨Z2972,(R (R (R Z7705 u44 44) u92 92) u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u80 Z760 80),Z4405,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1502 29),Z5432,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),(R Z6512 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1025,(R (R Z4732 u63 63) u127 127),Z1025,Z1025⟩,⟨Z1821,(R (R Z5616 u63 63) u127 127),Z1821,Z1821⟩,⟨Z2664,(R (R (R Z6985 u44 44) u92 92) u108 108),Z2664,Z2664⟩⟩,⟨⟨Z314,Z3758,Z314,Z314⟩,⟨(R u88 Z1239 88),Z5203,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z5844,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2846,Z7366,Z2846,Z2846⟩⟩,⟨⟨Z505,(R (R Z4046 u63 63) u127 127),Z505,Z505⟩,⟨Z1406,Z5322,Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z6182,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2992,(R (R Z7750 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4462,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z5461,Z1553,Z1553⟩,⟨(R u113 Z2519 113),(R (R Z6576 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z4806,Z1095,Z1095⟩,⟨Z1851,Z5660,Z1851,Z1851⟩,⟨Z2680,Z7098,Z2680,Z2680⟩⟩,⟨⟨Z347,Z3799,Z347,Z347⟩,⟨(R u29 Z1255 29),Z5233,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2089 45),(R (R Z5871 u63 63) u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u88 Z2881 88),(R Z7516 u92 92),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u76 Z545 76),Z4262,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1431,Z5353,Z1431,Z1431⟩,⟨(R u109 Z2356 109),(R Z6292 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3033,(R Z7795 u64 64),Z3033,Z3033⟩⟩,⟨⟨Z924,Z4526,Z924,Z924⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5502 u63 63) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33234 ok33234)
