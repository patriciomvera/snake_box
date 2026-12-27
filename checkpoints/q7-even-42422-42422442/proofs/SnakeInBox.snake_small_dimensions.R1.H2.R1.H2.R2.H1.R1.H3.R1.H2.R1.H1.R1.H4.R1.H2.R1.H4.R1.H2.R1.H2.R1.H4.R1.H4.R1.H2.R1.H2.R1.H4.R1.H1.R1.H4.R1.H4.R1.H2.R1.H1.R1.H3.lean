import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s40692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 6051171644292049518604) (lf 57349)) (node (lf 56628540203047) (lf 1008916278633300040) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 131956429095008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 140754333794312) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261111941) (lf 3440993) (lf 7969669061156398088212) (lf 110512261111941)) (node (lf 8707655931444491223180) (lf 6641611578635998052380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062970472097464516) (lf 8264952088618760306734) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438291503) (lf 1130537656821645332) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879424137) (lf 918823944650850332) (lf 972867685371740196) (lf 11879424137)) (node (lf 12282388627) (lf 131952670916638) (lf 12282388627) (lf 12282388627)) (node (lf 1777879) (lf 9371864822732938641460) (lf 1777879) (lf 1777879)) (node (lf 16443547829) (lf 1130538757541249062) (lf 16443547829) (lf 16443547829))) (node (node (lf 1286299) (lf 1144008871808172067) (lf 1071975465952673872) (lf 1286299)) (node (lf 1466523) (lf 9371954882630858309662) (lf 1466523) (lf 1466523)) (node (lf 1585320401323098192) (lf 9371864833728054919240) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 115457101795695841518534718) (lf 140751985139800) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 729663413244969092) (lf 3359023) (lf 7969786150348663422988) (lf 729663413244969092)) (node (lf 8486322024707295297670) (lf 1135024762163740739) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1892567) (lf 7084360466799689891884) (lf 1892567) (lf 1892567)) (node (lf 15638241481) (lf 1130531059214909452) (lf 15638241481) (lf 15638241481))) (node (node (lf 42334217805837) (lf 3195245) (lf 9076861015148939018260) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 1080962877084827676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 1080969475362652206) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 1062934734277804054) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 29139004465171) (lf 810737553727979550) (lf 9076590809066900946982) (lf 29139004465171)) (node (lf 1098981675319574692) (lf 7379481342685233922078) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810587) (lf 9298023804341949300790) (lf 1810587) (lf 1810587)) (node (lf 140204310421687) (lf 1130537658700693552) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10551960982613777399822) (lf 900818892459933748) (lf 9076897092324469669996) (lf 10551960982613777399822)) (node (lf 8389107741) (lf 819750800967778350) (lf 8389107741) (lf 8389107741)) (node (lf 1892581) (lf 9371954907919625748556) (lf 1892581) (lf 1892581)) (node (lf 141304358904001) (lf 1108016360619688046) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 6125057700878335901710) (lf 10000375941)) (node (lf 1044931881915941000) (lf 6641539521041959993372) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 12101532535098123517960) (lf 7379562415175108132908) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1941613) (lf 1130511268139532302) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 3252619) (lf 8560172038198548529174) (lf 112711552835717)) (node (lf 167129056133164) (lf 9298023790048298139676) (lf 167129056133164) (lf 167129056133164)) (node (lf 14832672917) (lf 9371909855430677545006) (lf 14832672917) (lf 14832672917)) (node (lf 1153054011597586608) (lf 90170356006948) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 5838725143) (lf 1144003926154002462) (lf 1153051258119880742) (lf 5838725143)) (node (lf 135801968418983) (lf 7084369466302363254814) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 9371909859828724056118) (lf 8389369885) (lf 8389369885)) (node (lf 1153056760913527000) (lf 1130534361507938372) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1335331) (lf 1144013269854871604) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 1135006073419169844) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 17181139067) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 8707529810309797806088) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 8560172033800502018062) (lf 10134560903)) (node (lf 59926672416781) (lf 963862689703706652) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246155) (lf 9371864818334892130348) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823917) (lf 738675560972320788) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1302671) (lf 3539327) (lf 7231871364596804927524) (lf 1302671)) (node (lf 12953460909) (lf 9371909845535072895004) (lf 12953460909) (lf 12953460909)) (node (lf 14564384919) (lf 7527136372163099492404) (lf 14564384919) (lf 14564384919)) (node (lf 1675407238955302964) (lf 1130500274633703462) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 963870386419851398) (lf 138549740724348) (lf 9076861030542101807152) (lf 963870386419851398)) (node (lf 1007677) (lf 7896107270340352737310) (lf 1007677) (lf 1007677)) (node (lf 15101321431) (lf 9298077853035035983936) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050675347516) (lf 138005084799056) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517413531813) (lf 918839882200645667) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 1144019869743693888) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041038983332) (lf 1130511267736879112) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211535) (lf 1153012773199069192) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548875) (lf 3260709) (lf 7969669056758351577100) (lf 548875)) (node (lf 10847144907794593103878) (lf 1144024264971190339) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713432342661) (lf 139654084231294) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621353597059760200) (lf 738675560435449868) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1006739467) (lf 3162467) (lf 8707601874500905631764) (lf 1006739467)) (node (lf 1433647) (lf 7527055294175667142684) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 7084369475098456277038) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192090799) (lf 747682760361295894) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1204243) (lf 1008895937198424092) (lf 140748494864420) (lf 1204243)) (node (lf 1482805) (lf 6715389548831227346974) (lf 1482805) (lf 1482805)) (node (lf 1843417) (lf 9371909858729212428340) (lf 1843417) (lf 1843417)) (node (lf 69826975031351) (lf 882802294390292528) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 819750800632234030) (lf 1108013059601662032) (lf 1286173)) (node (lf 2056347) (lf 783720904437121068) (lf 2056347) (lf 2056347)) (node (lf 1153045214564942040) (lf 9371909869724328706120) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445881521099734106302) (lf 1071984265065775208) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483101701) (lf 3260721) (lf 8560172032700990390284) (lf 2483101701)) (node (lf 97318121824393) (lf 1135030259721961539) (lf 97318121824393) (lf 97318121824393)) (node (lf 126458200129670) (lf 8264952087519248678956) (lf 126458200129670) (lf 126458200129670)) (node (lf 132506789159081) (lf 1130534357749841932) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11610988683) (lf 3244399) (lf 8560027923010472411158) (lf 11610988683)) (node (lf 131403384971431) (lf 7379517370382741323804) (lf 131403384971431) (lf 131403384971431)) (node (lf 1990867) (lf 7896107279136445759534) (lf 1990867) (lf 1990867)) (node (lf 141303419363561) (lf 1130537656955863062) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 99516339626131) (lf 864780749256523806) (lf 8560172046994641551398) (lf 99516339626131)) (node (lf 1098981675319459988) (lf 1080959578684112926) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1826971) (lf 8265042165009354391606) (lf 1826971) (lf 1826971)) (node (lf 140204310192311) (lf 140749300785200) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8191210140077751713934) (lf 963869282075574307) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 963865989043896366) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 1080987070233313366) (lf 1925351) (lf 1925351)) (node (lf 141304224686305) (lf 140753864188020) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 8560027918612425900046) (lf 13221666949)) (node (lf 11611234443) (lf 7526983236581629083676) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 1080969475228434476) (lf 15638143177) (lf 15638143177)) (node (lf 68726792429613) (lf 1044920335231418382) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 25840603750411) (lf 3187075) (lf 140747555340310) (lf 25840603750411)) (node (lf 106114751783085) (lf 8265042150715703230492) (lf 106114751783085) (lf 106114751783085)) (node (lf 990910679371776148) (lf 1135039059170656302) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7986896947) (lf 1044925283906158628) (lf 7986896947) (lf 7986896947))) (node (node (lf 84023517546408279781031942) (lf 95668787241006) (lf 8560172052492199690288) (lf 84023517546408279781031942)) (node (lf 855784546461073558) (lf 8264961087021922041886) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810637) (lf 1135039059707527222) (lf 1810637) (lf 1810637)) (node (lf 140753999036632) (lf 140750642962500) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 417827) (lf 900819985864613942) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 918834390816620598) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 1130481580922486792) (lf 7852564517) (lf 7852564517)) (node (lf 3514795) (lf 7231799291609604079624) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 1071934784022380558) (lf 11208351879)) (node (lf 90673421238057828838834188) (lf 1144006674798854172) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 9371909854331165917228) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 792718756500865044) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745222795) (lf 92369446002716) (lf 1153012775078117412) (lf 11745222795)) (node (lf 132504104607913) (lf 1135039057962696732) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967038103) (lf 9298023803242437673012) (lf 14967038103) (lf 14967038103)) (node (lf 16980549875) (lf 137999850012710) (lf 16980549875) (lf 16980549875))) (node (node (lf 5972877333) (lf 810742495423397932) (lf 1044942872669454404) (lf 5972877333)) (node (lf 417835) (lf 9371846796239801221150) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 9298122889031309770816) (lf 17114587351) (lf 17114587351)) (node (lf 141304224719085) (lf 17181139024) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125906229469349) (lf 963875884313002048) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047702576) (lf 131954818482248) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047274535) (lf 1130522262853320712) (lf 7047274535) (lf 7047274535)) (node (lf 3326231) (lf 8560172030501967134728) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 6493992581253686394892) (lf 1204357)) (node (lf 96218610196615) (lf 131955086876748) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758931077) (lf 7084333445201925619756) (lf 13758931077) (lf 13758931077)) (node (lf 16175145191) (lf 792718755963994124) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624254603) (lf 3342691) (lf 8560172037099036901396) (lf 13624254603)) (node (lf 26941189316623) (lf 9297942725255005323292) (lf 26941189316623) (lf 26941189316623)) (node (lf 1826959) (lf 8264961095818015064110) (lf 1826959) (lf 1826959)) (node (lf 17114734831) (lf 882790749182656534) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 1134996726765027356) (lf 8707908128071660404772) (lf 10134659219)) (node (lf 3557072917) (lf 7895981169550786134046) (lf 3557072917) (lf 3557072917)) (node (lf 761939) (lf 1135039059573309492) (lf 761939) (lf 761939)) (node (lf 16577880247) (lf 972874286937866288) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478164998020038606860) (lf 1008901984982138926) (lf 1153049062452035672) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 900814494748966956) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 1144046260170244168) (lf 827459) (lf 827459)) (node (lf 17249067261) (lf 140753058881640) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4630618117) (lf 3326259) (lf 1062926485121794060) (lf 4630618117)) (node (lf 128104984289445) (lf 138554572243011) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120437257) (lf 7084369473998944649260) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 698140415144149006) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537246853) (lf 3178869) (lf 1153011674626949142) (lf 10537246853)) (node (lf 7010555477762724118670) (lf 1080963976596471836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309182611) (lf 9371846805035894243374) (lf 16309182611) (lf 16309182611)) (node (lf 132507057856689) (lf 140747891458070) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10537312389) (lf 963859941058854942) (lf 1071947978161913894) (lf 10537312389)) (node (lf 4228309031) (lf 7084360459103108497438) (lf 4228309031) (lf 4228309031)) (node (lf 2056395) (lf 7896125297933001785398) (lf 2056395) (lf 2056395)) (node (lf 16577896681) (lf 972885277557686299) (lf 16577896681) (lf 16577896681))) (node (node (lf 1581215) (lf 1008905279020490804) (lf 1581215) (lf 1581215)) (node (lf 12684992669) (lf 1144009974139043886) (lf 12684992669) (lf 12684992669)) (node (lf 1925283) (lf 1144046261109768278) (lf 1925283) (lf 1925283)) (node (lf 17248821441) (lf 1152998479547695112) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 747675608838094862) (lf 1006706695)) (node (lf 15771984011) (lf 9297870667660967264284) (lf 15771984011) (lf 15771984011)) (node (lf 128106595131529) (lf 8265042159511796252716) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091627) (lf 1071941932995690510) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1215997189164187654) (lf 3416479) (lf 1153040261929697302) (lf 1215997189164187654)) (node (lf 11879702697) (lf 7896125283639350624284) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269854576788) (lf 7379517383576880857140) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16577880243) (lf 1071946881670430756) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488007) (lf 109962438402120) (lf 1062946276331094064) (lf 100615985488007)) (node (lf 1107989974220062870) (lf 7379562407478526738462) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832738461) (lf 7896107289032050409536) (lf 14832738461) (lf 14832738461)) (node (lf 1040507) (lf 138003205521488) (lf 1040507) (lf 1040507))) (node (node (lf 1466531) (lf 131953610481718) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 1135007172930797622) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 1130485978969063432) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 8707538817509052563464) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3359067) (lf 8781623034677966864398) (lf 1368199)) (node (lf 103915728511141) (lf 7084324429206577840156) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551661581) (lf 1135039059036438572) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 137998642053140) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745353871) (lf 810733698323603484) (lf 8560081973902582349860) (lf 11745353871)) (node (lf 1466419) (lf 783718704742776862) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 8265042163909842763828) (lf 1777753) (lf 1777753)) (node (lf 2072821) (lf 1130531060959739942) (lf 2072821) (lf 2072821))) (node (node (lf 172041) (lf 918828887084204067) (lf 8781623064364780814404) (lf 172041)) (node (lf 1548459) (lf 9298077834343338311710) (lf 1548459) (lf 1548459)) (node (lf 17114587295) (lf 9371954901322555981888) (lf 17114587295) (lf 17114587295)) (node (lf 9445872513900345000124) (lf 1062968269717995608) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125905692565637) (lf 131954281570368) (lf 125905692565637) (lf 125905692565637)) (node (lf 17248559281) (lf 1008918477992099916) (lf 17248559281) (lf 17248559281)) (node (lf 16040927463) (lf 1130533257969762312) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 140746615816200) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 8560027917512914272268) (lf 1335431)) (node (lf 100617059360903) (lf 1144026463994478659) (lf 100617059360903) (lf 100617059360903)) (node (lf 1892553) (lf 8264925065921484406828) (lf 1892553) (lf 1892553)) (node (lf 15638257833) (lf 85221547048972) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740957888523) (lf 3260777) (lf 8707836061681529323540) (lf 24740957888523)) (node (lf 61026049810447) (lf 7379508363183486566428) (lf 61026049810447) (lf 61026049810447)) (node (lf 1513262256791060552) (lf 7379562416274619760686) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040943791) (lf 972862741730230294) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 92369916772382) (lf 1153051257985663012) (lf 14161207443)) (node (lf 99517816152213) (lf 9371720695450234617886) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827037) (lf 7527136373262611120182) (lf 1827037) (lf 1827037)) (node (lf 16577781975) (lf 1062946279485440048) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414155484147122316) (lf 1144009973803499566) (lf 1153055659521900632) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 131952939434028) (lf 4094074909) (lf 4094074909)) (node (lf 876611) (lf 9298122895628379537484) (lf 876611) (lf 876611)) (node (lf 17249067249) (lf 1099008061853302892) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 9076861010750892507148) (lf 9463472261)) (node (lf 1044931881915957412) (lf 1144052852273938499) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57730333810761) (lf 8264961094718503436332) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 1130494775464869902) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758603405) (lf 3342709) (lf 7969786155846221561878) (lf 13758603405)) (node (lf 8781505959783715618958) (lf 7527136358968959959068) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443449541) (lf 9371864819434403758126) (lf 16443449541) (lf 16443449541)) (node (lf 9445818464107210014896) (lf 792723704772952100) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1237015) (lf 131952335372318) (lf 8781623047872106397734) (lf 1237015)) (node (lf 65424633258023) (lf 8264952079822667284510) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389402717) (lf 9371864823832450269238) (lf 8389402717) (lf 8389402717)) (node (lf 17248985321) (lf 1130531062973005892) (lf 17248985321) (lf 17248985321))) (node (node (lf 1843357) (lf 1135006073083625524) (lf 1843357) (lf 1843357)) (node (lf 1564735) (lf 918833291304992820) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 9372081019704308629600) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 6493920521460625080328) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 7969786151448175050766) (lf 2617368583)) (node (lf 59926403964965) (lf 819747501627588636) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 7896125292435443646508) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 140747891392526) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171595) (lf 3359103) (lf 1153052356557783062) (lf 1171595)) (node (lf 16174686383) (lf 9371864809538799108124) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151126) (lf 1080963978207084596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329415221) (lf 140748494503963) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 819742003734659206) (lf 123156577935456) (lf 8707836077074692112432) (lf 819742003734659206)) (node (lf 532535) (lf 1080969474288910366) (lf 532535) (lf 532535)) (node (lf 6510338079) (lf 9371846814931498893376) (lf 6510338079) (lf 6510338079)) (node (lf 2056427) (lf 138004547862608) (lf 2056427) (lf 2056427))) (node (node (lf 10773132750418740527108) (lf 1144014371850010678) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292319) (lf 963875884648546368) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 1130494775062216712) (lf 15906676901) (lf 15906676901)) (node (lf 3326217) (lf 1153011673687425032) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11342520455) (lf 3539291) (lf 1153052356020912142) (lf 11342520455)) (node (lf 130304812884133) (lf 8264916049926136627228) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 7084360467899201519662) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 1062934734143586324) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171593) (lf 864780749122306076) (lf 882795692287361060) (lf 1171593)) (node (lf 92487031301390908245950482) (lf 900812295054622750) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510288969) (lf 7896125296833490157620) (lf 6510288969) (lf 6510288969)) (node (lf 2007221) (lf 1130534359494672422) (lf 2007221) (lf 2007221))) (node (node (lf 1261056275651919880) (lf 131952938418211) (lf 9076861041537218084932) (lf 1261056275651919880)) (node (lf 1564843) (lf 9298122870339612098590) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 7896125307828606435400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529118) (lf 1098997066737025112) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412526037914533249156) (lf 1144019869408149568) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 680003) (lf 1008923975550238806) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 1130537656016338952) (lf 16577847527) (lf 16577847527)) (node (lf 3359007) (lf 1153040260990173192) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 7969633027961332547596) (lf 155653)) (node (lf 56628003266567) (lf 131954818441288) (lf 56628003266567) (lf 56628003266567)) (node (lf 11953940559313576148996) (lf 1135030262674980960) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892519) (lf 698136016963354636) (lf 1892519) (lf 1892519))) (node (node (lf 13490266249) (lf 3490145) (lf 8707538824106122330132) (lf 13490266249)) (node (lf 8707709976289488486540) (lf 6715398554930970476572) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 990904631520952460) (lf 1080962878292787246) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1648378493627318318) (lf 140754333892628) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1450125) (lf 918820090991370268) (lf 1044925280483409956) (lf 1450125)) (node (lf 16308953267) (lf 1134999475678314526) (lf 16308953267) (lf 16308953267)) (node (lf 15101272279) (lf 8265105214304626065460) (lf 15101272279) (lf 15101272279)) (node (lf 2023543) (lf 140748628738075) (lf 2023543) (lf 2023543))) (node (node (lf 1302683) (lf 1144008874291871788) (lf 1098997064119550032) (lf 1302683)) (node (lf 2056371) (lf 1135039058096914462) (lf 2056371) (lf 2056371)) (node (lf 17248821471) (lf 8265105225299742343240) (lf 17248821471) (lf 17248821471)) (node (lf 141304358953199) (lf 140754334449752) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1089541) (lf 3178801) (lf 1153018271025725452) (lf 1089541)) (node (lf 97318121824421) (lf 1144031961552699459) (lf 97318121824421) (lf 97318121824421)) (node (lf 1761415) (lf 7379508371979579588652) (lf 1761415) (lf 1761415)) (node (lf 15638241449) (lf 1062934733606715404) (lf 15638241449) (lf 15638241449))) (node (node (lf 9887797112474035109892) (lf 3244397) (lf 6125057705276382412822) (lf 9887797112474035109892)) (node (lf 97318524477583) (lf 9297969746852769595420) (lf 97318524477583) (lf 97318524477583)) (node (lf 7718232147) (lf 9298023799943902789678) (lf 7718232147) (lf 7718232147)) (node (lf 132507192107241) (lf 1130533258909286422) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1946329093) (lf 810734798842003486) (lf 1153018272770555942) (lf 1946329093)) (node (lf 1098981675319574676) (lf 7527055295275178770462) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827027) (lf 9371810780636921724982) (lf 1827027) (lf 1827027)) (node (lf 135805995245751) (lf 1107982275759226928) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 86441664369572064459407374) (lf 918833285130780707) (lf 1153056760375722092) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 864786797241565230) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 1135039061183922252) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 1130538762373087342) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 6493992582353198022670) (lf 11074117765)) (node (lf 1400875) (lf 6715326497336932417564) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 7527136367765052981292) (lf 14564270277) (lf 14564270277)) (node (lf 68726792478797) (lf 85221681266702) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552966797) (lf 3277175) (lf 1153029266813255702) (lf 112711552966797)) (node (lf 167130062790702) (lf 9371810766343270563868) (lf 167130062790702) (lf 167130062790702)) (node (lf 16443482261) (lf 1080987067548958766) (lf 16443482261) (lf 16443482261)) (node (lf 1990771) (lf 137999715794980) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 1144001175226966046) (lf 1153052357631524902) (lf 5838921751)) (node (lf 105015642742935) (lf 7379517371482252951582) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843421) (lf 1080987068085829686) (lf 1843421) (lf 1843421)) (node (lf 140753999134952) (lf 1098986071620747332) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 303139) (lf 864791194952532022) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 1144013272673927220) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 698134917183275016) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 8781316786604770230280) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3293521) (lf 1153029266276384782) (lf 11208302727)) (node (lf 59926403915789) (lf 1008898685977493532) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 8265105209906579554348) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 1130493676355878932) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1433743) (lf 100066497421366) (lf 747687703466000420) (lf 1433743)) (node (lf 132504104607917) (lf 1080987066340999196) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804250415255) (lf 7896071253637961613364) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549875) (lf 882796796832153638) (lf 16980549875) (lf 16980549875))) (node (node (lf 7896026205551422750854) (lf 139649252352126) (lf 1153052358302613552) (lf 7896026205551422750854)) (node (lf 516147) (lf 8265042151815214858270) (lf 516147) (lf 516147)) (node (lf 1843423) (lf 9371864829330008408128) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675216444) (lf 135250333057104) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 95119098552453) (lf 918839888039215168) (lf 95119098552453) (lf 95119098552453)) (node (lf 9371810785588483047582) (lf 918844286421270600) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892455) (lf 85221278613512) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 7969786148149640167432) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3309861) (lf 8559964867118130970636) (lf 548883)) (node (lf 10847144912192639614982) (lf 963882476215304259) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15369576645) (lf 1144052855092527228) (lf 15369576645) (lf 15369576645)) (node (lf 1621353597059760200) (lf 1130493675819008012) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5033271307) (lf 3195235) (lf 7969786154746709934100) (lf 5033271307)) (node (lf 26941189349415) (lf 7895990175650529263644) (lf 26941189349415) (lf 26941189349415)) (node (lf 1958091) (lf 7379517380278345973806) (lf 1958091) (lf 1958091)) (node (lf 140203907735783) (lf 1130494776001740822) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1543675923) (lf 1008892084880957468) (lf 8560262117887677497380) (lf 1543675923)) (node (lf 3557187605) (lf 7084324430306089467934) (lf 3557187605) (lf 3557187605)) (node (lf 1777865) (lf 1080987067951611956) (lf 1777865) (lf 1777865)) (node (lf 13798700558169410289718) (lf 1130511270421233712) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10478020865789331144716) (lf 864786796906020910) (lf 1108015258624950352) (lf 10478020865789331144716)) (node (lf 9224227824150015983770) (lf 810742502201393196) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 9298167929425630068808) (lf 843877) (lf 843877)) (node (lf 9445881521099733975230) (lf 1130534363923857512) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630585349) (lf 3309873) (lf 1153029266142167052) (lf 4630585349)) (node (lf 128104984289447) (lf 1144037461594194016) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 1080962878158569516) (lf 1646665) (lf 1646665)) (node (lf 15638012073) (lf 1098963530625744908) (lf 15638012073) (lf 15638012073))) (node (node (lf 13758472331) (lf 3285391) (lf 8781388851895389683734) (lf 13758472331)) (node (lf 105015105872015) (lf 7527091322972686172188) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 8265042160611307880494) (lf 1728659) (lf 1728659)) (node (lf 132507192074417) (lf 1107970730551590934) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10537312403) (lf 864777994370547742) (lf 1153029267886997542) (lf 10537312403)) (node (lf 1499191) (lf 9297942726354516951070) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 1080973873946099766) (lf 1728715) (lf 1728715)) (node (lf 135805189939383) (lf 140754334122032) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302685) (lf 963869287243235380) (lf 1302685) (lf 1302685)) (node (lf 12685058221) (lf 1008901985317683246) (lf 12685058221) (lf 12685058221)) (node (lf 1990887) (lf 9298167937122211463254) (lf 1990887) (lf 1990887)) (node (lf 141304224686273) (lf 140754334679156) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 8781388847497343172622) (lf 13221798021)) (node (lf 15772000427) (lf 7895918118056491204636) (lf 15772000427) (lf 15772000427)) (node (lf 14564270217) (lf 9298023798844391161900) (lf 14564270217) (lf 14564270217)) (node (lf 68726792233005) (lf 1130531059349127182) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603750407) (lf 3219847) (lf 8560262110191096102934) (lf 25840603750407)) (node (lf 11879702701) (lf 1080973872201269276) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269854691476) (lf 1144046258425413678) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16577896691) (lf 1130531060825522212) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488019) (lf 98967322124340) (lf 8707746005082144538672) (lf 100615985488019)) (node (lf 1107989974220161190) (lf 1080963976730689566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2072797) (lf 1144046258962284598) (lf 2072797) (lf 2072797)) (node (lf 140753864818904) (lf 140750642700356) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1351843) (lf 918834384642531382) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 963870387090407478) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 698139315229851656) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 675614716265152520) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3490135) (lf 140747018469390) (lf 1171591)) (node (lf 95119232770189) (lf 6420241642551826022428) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 1080987067414741036) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 882790749048438804) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911367) (lf 92369916755996) (lf 7231916400593078714404) (lf 96217938911367)) (node (lf 16174686377) (lf 1144046257217454108) (lf 16174686377) (lf 16174686377)) (node (lf 135804653068439) (lf 9371810779537410097204) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664576181) (lf 972868789379727398) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 188425) (lf 864785690750451747) (lf 140750642348100) (lf 188425)) (node (lf 94905178124558540946620442) (lf 7896125284738862252062) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14967038111) (lf 9371909865326282195008) (lf 14967038111) (lf 14967038111)) (node (lf 141304224653501) (lf 17181925456) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125905424130181) (lf 963875879145463872) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575601) (lf 1135017068535447624) (lf 12953575601) (lf 12953575601)) (node (lf 7986864231) (lf 1044920334828765192) (lf 7986864231) (lf 7986864231)) (node (lf 3424537) (lf 1153029265873731592) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 7231862344203410636812) (lf 1335429)) (node (lf 127005338443943) (lf 1135019267223158860) (lf 127005338443943) (lf 127005338443943)) (node (lf 15369543813) (lf 7379481350381815316524) (lf 15369543813) (lf 15369543813)) (node (lf 132506789404873) (lf 1130500272888872972) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624270987) (lf 3178857) (lf 972858889278717972) (lf 13624270987)) (node (lf 61026184060967) (lf 9371729701549977747484) (lf 61026184060967) (lf 61026184060967)) (node (lf 1958031) (lf 1080963977804431406) (lf 1958031) (lf 1958031)) (node (lf 140203907735727) (lf 1130511268676403222) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013707411) (lf 1134992876326379548) (lf 8781695104366632828964) (lf 12013707411)) (node (lf 7852171301) (lf 8264916051025648255006) (lf 7852171301) (lf 7852171301)) (node (lf 1007711) (lf 1144046258828066868) (lf 1007711) (lf 1007711)) (node (lf 17114783975) (lf 1130522265537675312) (lf 17114783975) (lf 17114783975))) (node (node (lf 10537312397) (lf 1008901980485607470) (lf 9076861052532334362712) (lf 10537312397)) (node (lf 4362575901) (lf 918828893258481708) (lf 4362575901) (lf 4362575901)) (node (lf 827427) (lf 9372081006510169096264) (lf 827427) (lf 827427)) (node (lf 141304359002353) (lf 140754334580840) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 140746884251660) (lf 2483200005)) (node (lf 128104447385737) (lf 139654084190334) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745221) (lf 7379517379178834346028) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960523) (lf 1130485979371716622) (lf 7449960523) (lf 7449960523))) (node (node (lf 11610988677) (lf 3195253) (lf 6494001593950499291158) (lf 11610988677)) (node (lf 8781505959783715651750) (lf 9297978754052024352796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564352197) (lf 8265060175009817395246) (lf 14564352197) (lf 14564352197)) (node (lf 141303419347121) (lf 140754333909014) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12147990677) (lf 963857187447791646) (lf 140748629082150) (lf 12147990677)) (node (lf 3691307031) (lf 7379508364282998194206) (lf 3691307031) (lf 3691307031)) (node (lf 1663131) (lf 8265060179407863906358) (lf 1663131) (lf 1663131)) (node (lf 17249001705) (lf 972885282054144068) (lf 17249001705) (lf 17249001705))) (node (node (lf 1843359) (lf 131953475354659) (lf 1843359) (lf 1843359)) (node (lf 16980091053) (lf 819754099502661684) (lf 16980091053) (lf 16980091053)) (node (lf 1990819) (lf 9372081014206750490710) (lf 1990819) (lf 1990819)) (node (lf 9482770506746634698944) (lf 7231763262812585050120) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1543577607) (lf 3424585) (lf 7969741115451901263886) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 9371657643955939688476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044953874296242312) (lf 1080973873275011116) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057873101) (lf 1130534357884059662) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1215997190170861574) (lf 3473789) (lf 8707908120375079010326) (lf 1215997190170861574)) (node (lf 132503030849705) (lf 8265060165114212745244) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 7527091336166825705524) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 1130537657895387172) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532423) (lf 112161460944931) (lf 1071953475720052784) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 7527136360068471586846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 8265042170506912530496) (lf 16980353181) (lf 16980353181)) (node (lf 2072827) (lf 127553751547984) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 131953609695286) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 1144014372185554998) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 738675560167014408) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 1153003977105915912) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3391835) (lf 1153040261392826382) (lf 1122313)) (node (lf 97318390243469) (lf 7379472334386467536924) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 1144046258291195948) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368016167084) (lf 972862741596012564) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9597722761) (lf 810737553593761820) (lf 8707655926492527198244) (lf 9597722761)) (node (lf 3691421747) (lf 810740302507048990) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 1080973873811882036) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549813) (lf 1062940781927301158) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972860937) (lf 918828892922937388) (lf 1153040265016705092) (lf 5972860937)) (node (lf 1548443) (lf 9371864810638310735902) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 1135039060378615872) (lf 1843297) (lf 1843297)) (node (lf 9445872513899808129212) (lf 1130533263338471512) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6641602578041397330052) (lf 131954280783936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231151792) (lf 131955086917708) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577798375) (lf 1071941932593037320) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 8560262102494514708488) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 1153011673955860492) (lf 1204363)) (node (lf 127005875364007) (lf 1008923970718318659) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646727) (lf 1080959579623637036) (lf 1646727) (lf 1646727)) (node (lf 16175145189) (lf 137998105182220) (lf 16175145189) (lf 16175145189))) (node (node (lf 42333143932939) (lf 3309929) (lf 8781623037976501747732) (lf 42333143932939)) (node (lf 34637770711055) (lf 7527082315773431414812) (lf 34637770711055) (lf 34637770711055)) (node (lf 184723389907016) (lf 7527136368864564609070) (lf 184723389907016) (lf 184723389907016)) (node (lf 17114718439) (lf 1130522263792844822) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 774708756708950046) (lf 1153052357497307172) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 6641611579735509680158) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810643) (lf 7896071254737473241142) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 1130533260654116912) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 1144009971319988270) (lf 9076861061328427384936) (lf 1302559)) (node (lf 8389107765) (lf 1135001675372658732) (lf 8389107765) (lf 8389107765)) (node (lf 942147) (lf 9371909871923351961676) (lf 942147) (lf 942147)) (node (lf 17249067233) (lf 1130537662727225452) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 1153051256375050252) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 756691609286066204) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 48933703852041) (lf 1080963977670213676) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 792718756098211854) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758734477) (lf 3162487) (lf 9076590800270807924758) (lf 13758734477)) (node (lf 8781505959233624260750) (lf 7896071240443822080028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564237461) (lf 8265105211006091182126) (lf 14564237461) (lf 14564237461)) (node (lf 1085498367919587504) (lf 1130500274499485732) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2080563219) (lf 131951999082526) (lf 1153040263003439142) (lf 2080563219)) (node (lf 65424633258007) (lf 1080962877219045406) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510321693) (lf 8265105215404137693238) (lf 6510321693) (lf 6510321693)) (node (lf 17248985305) (lf 1062957274601717828) (lf 17248985305) (lf 17248985305))) (node (node (lf 15101075613) (lf 1135006070465912884) (lf 15101075613) (lf 15101075613)) (node (lf 4362592311) (lf 963869287578779700) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 1144052859924365436) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 666607517010395144) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 3457357) (lf 1153018271159943182) (lf 2617434119)) (node (lf 59926403964941) (lf 864783497901375516) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980235) (lf 8265060173910305767468) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 140754333843470) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222791) (lf 3383707) (lf 1153055655092715542) (lf 11745222791)) (node (lf 106114751766697) (lf 8265105201110486532124) (lf 106114751766697) (lf 106114751766697)) (node (lf 14564384979) (lf 9297978767246163886132) (lf 14564384979) (lf 14564384979)) (node (lf 68727329300533) (lf 140748495478820) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 963857191810515078) (lf 123156577386563) (lf 8781623053369664536624) (lf 963857191810515078)) (node (lf 532533) (lf 9298023791147809767454) (lf 532533) (lf 532533)) (node (lf 8523604055) (lf 7896125303430559924288) (lf 8523604055) (lf 8523604055)) (node (lf 2072701) (lf 130852286480464) (lf 2072701) (lf 2072701))) (node (node (lf 10773348923200854310916) (lf 1144014369366499382) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325175) (lf 1008911880922333248) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 792718755695558664) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 7231871349203642138632) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13490004103) (lf 3318163) (lf 6124994653782087483412) (lf 13490004103)) (node (lf 130303739076749) (lf 1080958479038251036) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 7379508373079091216430) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007367613317292) (lf 1130533258775068692) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11879440521) (lf 864776894858919964) (lf 7969876235535350530084) (lf 11879440521)) (node (lf 12282405043) (lf 918826693564137502) (lf 12282405043) (lf 12282405043)) (node (lf 1549291054346977352) (lf 8265060178308352278580) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16980549861) (lf 1098969578946330662) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 131952939393068) (lf 1153051260133146692) (lf 1269787)) (node (lf 1564827) (lf 9371909846634584522782) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348696) (lf 8265060189303468556360) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902529086) (lf 1130537661385048152) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526040113556504708) (lf 1144019866924638272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 131955758006358) (lf 1613893) (lf 1613893)) (node (lf 1958119) (lf 1107970729612066824) (lf 1958119) (lf 1958119)) (node (lf 3408159) (lf 9076861008551869251592) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 6051198665889813790732) (lf 548869)) (node (lf 10846928735012479320070) (lf 131954817695811) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940561512599404548) (lf 1144037461929738336) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1908841) (lf 698139315498287116) (lf 1908841) (lf 1908841))) (node (node (lf 900812293645844612) (lf 3514795) (lf 7231862348601457147924) (lf 900812293645844612)) (node (lf 8707709974640019669132) (lf 7084333436405832597532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464460) (lf 9297969756748374245422) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203907735787) (lf 738675561106538518) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1450121) (lf 963859940924637212) (lf 1098968476817162276) (lf 1450121)) (node (lf 16308920467) (lf 6420241643651337650206) (lf 16308920467) (lf 16308920467)) (node (lf 14564384969) (lf 1080981570393391156) (lf 14564384969) (lf 14564384969)) (node (lf 69826975260759) (lf 140748629696550) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1269907) (lf 1144008871808360492) (lf 1108004263508508752) (lf 1269907)) (node (lf 1400987) (lf 1144046257351671838) (lf 1400987) (lf 1400987)) (node (lf 17248821469) (lf 1080981571735568456) (lf 17248821469) (lf 17248821469)) (node (lf 141304358887615) (lf 1062977065811017832) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 872488965) (lf 3211569) (lf 882782498147827724) (lf 872488965)) (node (lf 92919941079177) (lf 131956429054048) (lf 92919941079177) (lf 92919941079177)) (node (lf 1892487) (lf 7527082324569524437036) (lf 1892487) (lf 1892487)) (node (lf 16175145161) (lf 1130533258238197772) (lf 16175145161) (lf 16175145161))) (node (node (lf 9887797121270128132100) (lf 3309933) (lf 7231862349700968775702) (lf 9887797121270128132100)) (node (lf 131403519221927) (lf 9371756723147742019612) (lf 131403519221927) (lf 131403519221927)) (node (lf 12470512451469747699730) (lf 9371810776238875213870) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 141303419363565) (lf 1071941933532561430) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3557007381) (lf 819744752982736926) (lf 882796791798988838) (lf 3557007381)) (node (lf 1098977826827436180) (lf 7895990176750040891422) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827019) (lf 7527172402059630149686) (lf 1827019) (lf 1827019)) (node (lf 140204310323415) (lf 1130538758212337712) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10671546511) (lf 918833290969448500) (lf 10671546511) (lf 10671546511)) (node (lf 12953559213) (lf 900815594260594734) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 1144046260438679628) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 140754334629998) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 7231862345302922264590) (lf 13221601413)) (node (lf 3154485291) (lf 7084261378811794538524) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 7896071249239915102252) (lf 15638012101) (lf 15638012101)) (node (lf 68726792478765) (lf 137998239399950) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046286980775231620) (lf 3342711) (lf 972859988790345750) (lf 7527046286980775231620)) (node (lf 167130062790700) (lf 7527172387765978988572) (lf 167130062790700) (lf 167130062790700)) (node (lf 16443285653) (lf 9298167915131978907694) (lf 16443285653) (lf 16443285653)) (node (lf 7986913395) (lf 972867689868099620) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650327059) (lf 94569274638371) (lf 882802289357127728) (lf 30238650327059)) (node (lf 135802505322663) (lf 7527091324072197799966) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305037) (lf 9298167919530025418806) (lf 15101305037) (lf 15101305037)) (node (lf 140753999134936) (lf 1107993270875504708) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 319523) (lf 864791188510081078) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 864791195288076342) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 1130480481410842632) (lf 7315693605) (lf 7315693605)) (node (lf 3416479) (lf 1153002877594271752) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122439) (lf 3293523) (lf 972855590743834638) (lf 1122439)) (node (lf 90673421238059478307651620) (lf 131952670900252) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162635) (lf 1080981569856520236) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091565) (lf 747682760227078164) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938911371) (lf 734173611149213724) (lf 8560036937906308562980) (lf 96217938911371)) (node (lf 16174686381) (lf 9298167905236374257692) (lf 16174686381) (lf 16174686381)) (node (lf 14430134423) (lf 8265006135112823734324) (lf 14430134423) (lf 14430134423)) (node (lf 2007283) (lf 1130511269750145062) (lf 2007283) (lf 2007283))) (node (node (lf 1543675913) (lf 139649252048963) (lf 1153056756349190192) (lf 1543675913)) (node (lf 516123) (lf 1080973872335487006) (lf 516123) (lf 516123)) (node (lf 17114603743) (lf 8265105220901695832128) (lf 17114603743) (lf 17114603743)) (node (lf 14020088513050138345532) (lf 138005219033168) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125905692598437) (lf 918839882200670272) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 963880282695057480) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 137997836746760) (lf 7449944167) (lf 7449944167)) (node (lf 3293455) (lf 882780299124572168) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 1153003977374351372) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1008918477656555596) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495621) (lf 6641611587432091074604) (lf 13490495621) (lf 13490495621)) (node (lf 197919140266056) (lf 747682759690207244) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 9597722763) (lf 3260771) (lf 1153018271562596372) (lf 9597722763)) (node (lf 26941189349391) (lf 8264925057125391384604) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663119) (lf 7527091332868290822190) (lf 1663119) (lf 1663119)) (node (lf 16175194343) (lf 792718756635082774) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 131952335355932) (lf 8707836070477622345764) (lf 3422724115)) (node (lf 29140480991253) (lf 7379472335485979164702) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272265) (lf 9298167918430513791028) (lf 15101272265) (lf 15101272265)) (node (lf 17114783987) (lf 96767425773616) (lf 17114783987) (lf 17114783987))) (node (node (lf 10478164980977407000588) (lf 864786790463569966) (lf 140753326932048) (lf 10478164980977407000588)) (node (lf 1548349) (lf 819749701456150572) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 9371954905720602493000) (lf 876645) (lf 876645)) (node (lf 9445881521099197104318) (lf 1130537662458789992) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1409392645) (lf 3162419) (lf 972854491232206860) (lf 1409392645)) (node (lf 128104447402121) (lf 1144037459110920259) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852101) (lf 9297969755648862617644) (lf 48933703852101) (lf 48933703852101)) (node (lf 8855486620552901755048) (lf 1107970729880502284) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95118293049483) (lf 3342703) (lf 9002749780780306956310) (lf 95118293049483)) (node (lf 131404458746023) (lf 7896026204447548293148) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309215443) (lf 1080973873409228846) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363505) (lf 1130538756467507222) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12147925139) (lf 900806791725080606) (lf 972868784883367974) (lf 12147925139)) (node (lf 3691405335) (lf 9371729702649489375262) (lf 3691405335) (lf 3691405335)) (node (lf 2056403) (lf 9298059833138968330294) (lf 2056403) (lf 2056403)) (node (lf 9372058511608756486326) (lf 107762542051396) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12953313437) (lf 963869282075697204) (lf 12953313437) (lf 12953313437)) (node (lf 12685058205) (lf 131953073651758) (lf 12685058205) (lf 12685058205)) (node (lf 1892515) (lf 9371954913417183887446) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 140754334695542) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 9002749776382260445198) (lf 7231862348606289805445)) (node (lf 11745452171) (lf 8264852999531353325596) (lf 11745452171) (lf 11745452171)) (node (lf 15638012041) (lf 9371810775139363586092) (lf 15638012041) (lf 15638012041)) (node (lf 13429788191944845590572) (lf 1062934733740933134) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961448981879698046982) (lf 3375485) (lf 8707836062781040951318) (lf 9961448981879698046982)) (node (lf 132503030849709) (lf 9298059818845317169180) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098997070428668052) (lf 9372080992216517935150) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16443662547) (lf 1062939682415673380) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532435) (lf 100066833752118) (lf 972874282441506864) (lf 118208171532435)) (node (lf 1107989974220161174) (lf 9297978755151535980574) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810589) (lf 9372080996614564446262) (lf 1810589) (lf 1810589)) (node (lf 2056315) (lf 140754334285892) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 1008906383028650038) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 1008906383364194358) (lf 8523341855) (lf 8523341855)) (node (lf 15906709733) (lf 1130484879457419272) (lf 15906709733) (lf 15906709733)) (node (lf 3358983) (lf 7969669054559328321544) (lf 3358983) (lf 3358983)))) (node (node (node (lf 11208417415) (lf 3539287) (lf 8560262105793049591822) (lf 11208417415)) (node (lf 130303739125925) (lf 6641602571436743295004) (lf 130303739125925) (lf 130303739125925)) (node (lf 51132727140365) (lf 9298167914032467279916) (lf 51132727140365) (lf 51132727140365)) (node (lf 130307497500845) (lf 1130511268542185492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671480967) (lf 774708756574732316) (lf 792723699739787300) (lf 10671480967)) (node (lf 16174817457) (lf 9372080982320913285148) (lf 16174817457) (lf 16174817457)) (node (lf 16577650839) (lf 7527172400960118521908) (lf 16577650839) (lf 16577650839)) (node (lf 16443662517) (lf 1130522264866586662) (lf 16443662517) (lf 16443662517))) (node (node (lf 5972877321) (lf 864785697394393132) (lf 8560262135479863541828) (lf 5972877321)) (node (lf 1564861) (lf 8265060166213724373022) (lf 1564861) (lf 1564861)) (node (lf 2089183) (lf 1080987068756918336) (lf 2089183) (lf 2089183)) (node (lf 9445872513900345131228) (lf 1044953871208480856) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517413499013) (lf 1008911880586788928) (lf 99517413499013) (lf 99517413499013)) (node (lf 17248559295) (lf 1144024267790205000) (lf 17248559295) (lf 17248559295)) (node (lf 7449927719) (lf 1130531058946473992) (lf 7449927719) (lf 7449927719)) (node (lf 3375389) (lf 972852292208951304) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 738667310071709708) (lf 1138823)) (node (lf 127005875314855) (lf 1135019264605519939) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026932878649892996) (lf 7527055302971760164908) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789404841) (lf 882790748511567884) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 1044916484390387732) (lf 7453250302387237781643)) (node (lf 61026184060943) (lf 6715425576528734748700) (lf 61026184060943) (lf 61026184060943)) (node (lf 130856783528078) (lf 9297978763947629002798) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194287) (lf 85222218137622) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 1144003926019784732) (lf 1153049058962374692) (lf 14161191059)) (node (lf 7852171285) (lf 1080958479172468766) (lf 7852171285) (lf 7852171285)) (node (lf 778267) (lf 9372080995515052818484) (lf 778267) (lf 778267)) (node (lf 17114783959) (lf 1044931880975925296) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832345237) (lf 131953073610798) (lf 1153051261475323992) (lf 14832345237)) (node (lf 8389140541) (lf 963864889532268588) (lf 8389140541) (lf 8389140541)) (node (lf 942183) (lf 8265105227498765598796) (lf 942183) (lf 942183)) (node (lf 141304359002337) (lf 1071986464089030764) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 8560262104693537964044) (lf 4630683653)) (node (lf 128104984289417) (lf 139654083887171) (lf 128104984289417) (lf 128104984289417)) (node (lf 48933166948361) (lf 7527091331768779194412) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 738675560569667598) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758472325) (lf 3228021) (lf 7969741119849947774998) (lf 13758472325)) (node (lf 8781442908838841073806) (lf 9371765730346996776988) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443400389) (lf 1080976072432517166) (lf 16443400389) (lf 16443400389)) (node (lf 141303419314353) (lf 747687708499165220) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12147925125) (lf 1008895937332641822) (lf 8560262118987189125158) (lf 12147925125)) (node (lf 7986405415) (lf 7527082316872943042590) (lf 7986405415) (lf 7986405415)) (node (lf 9224371956932425629850) (lf 1080976072969388086) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249001689) (lf 1130522266879852612) (lf 17249001689) (lf 17249001689))) (node (node (lf 15101075615) (lf 131953476263988) (lf 15101075615) (lf 15101075615)) (node (lf 16980091037) (lf 864790095776448564) (lf 16980091037) (lf 16980091037)) (node (lf 1089999768121016482) (lf 1135039062526099552) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3162371) (lf 7969633025762309292040) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3293515) (lf 1153012773601722382) (lf 2617319431)) (node (lf 1417261) (lf 774711505353801756) (lf 1417261) (lf 1417261)) (node (lf 12175328511995280900106) (lf 9298059827641410191404) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057873069) (lf 1107970730014720014) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671480971) (lf 3506557) (lf 1153049058022850582) (lf 10671480971)) (node (lf 12953460911) (lf 1080976071224557596) (lf 12953460911) (lf 12953460911)) (node (lf 65426915254295) (lf 7896026217641687826484) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 1107975678689460260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782210711) (lf 112161461657676) (lf 140749300170800) (lf 118209782210711)) (node (lf 4362526773) (lf 7896071241543333707806) (lf 4362526773) (lf 4362526773)) (node (lf 6510338135) (lf 1080973874617188416) (lf 6510338135) (lf 6510338135)) (node (lf 2089211) (lf 138004279394384) (lf 2089211) (lf 2089211))) (node (node (lf 29140078338053) (lf 1135007172595253302) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114341567) (lf 900825489865244736) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 1130493675550572552) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 738665111048454152) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4899020807) (lf 3440987) (lf 9076861011850404134926) (lf 4899020807)) (node (lf 130304007577765) (lf 7527046286976412385308) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939107644646129676) (lf 9372080991117006307372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8855504637150434525356) (lf 1044920335634071572) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171597) (lf 819744752848519196) (lf 8781442902787499622436) (lf 1171597)) (node (lf 3557187603) (lf 819747501761806366) (lf 3557187603) (lf 3557187603)) (node (lf 6510288983) (lf 9298059832039456702516) (lf 6510288983) (lf 6510288983)) (node (lf 2007269) (lf 1130533259983028262) (lf 2007269) (lf 2007269))) (node (node (lf 729109) (lf 1008900885470511148) (lf 8781695121958818873412) (lf 729109)) (node (lf 2056381) (lf 8265105202209998159902) (lf 2056381) (lf 2056381)) (node (lf 53332690018385) (lf 1144046259633373248) (lf 53332690018385) (lf 53332690018385)) (node (lf 9335178535360133824700) (lf 1071975468972752984) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526040113757855906) (lf 1135012670153392192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 1135019267558703180) (lf 565315) (lf 565315)) (node (lf 1908967) (lf 1130534357481406472) (lf 1908967) (lf 1908967)) (node (lf 3490077) (lf 8707836055084459556872) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335435) (lf 3391789) (lf 1153012773467504652) (lf 1335435)) (node (lf 8486285992611741450374) (lf 131955757334595) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909065) (lf 9297942734051098345516) (lf 15503909065) (lf 15503909065)) (node (lf 132506789388489) (lf 972862741059141644) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42333143932933) (lf 3342697) (lf 1153040261795479572) (lf 42333143932933)) (node (lf 61026049777679) (lf 7896017197248293535772) (lf 61026049777679) (lf 61026049777679)) (node (lf 184724396580940) (lf 7896071250339426730030) (lf 184724396580940) (lf 184724396580940)) (node (lf 16040911023) (lf 1044920335768289302) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 783715955963707422) (lf 792724799251415078) (lf 1220629)) (node (lf 134702322458773) (lf 6715398556030482104350) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 8265006136212335362102) (lf 1810635) (lf 1810635)) (node (lf 16577650871) (lf 1071953478740197424) (lf 16577650871) (lf 16577650871))) (node (node (lf 10551960965571011592206) (lf 819754099167117364) (lf 9076870070726705397868) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 1144008874627416108) (lf 4094009373) (lf 4094009373)) (node (lf 548899) (lf 1080987069562224716) (lf 548899) (lf 548899)) (node (lf 17249067201) (lf 1108015261108060268) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 1153052355886694412) (lf 11074084997)) (node (lf 1044928033423917192) (lf 6346391615862070296604) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874249) (lf 9297978762848117375020) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 1130500273023090702) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049477) (lf 3211639) (lf 1153018271696814102) (lf 95118293049477)) (node (lf 1450033) (lf 8265006121918684200988) (lf 1450033) (lf 1450033)) (node (lf 16443449493) (lf 1080981569990737966) (lf 16443449493) (lf 16443449493)) (node (lf 1153054011731837104) (lf 882795697320525860) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2080563207) (lf 1134996726899245086) (lf 1153049059096592422) (lf 2080563207)) (node (lf 65424633159703) (lf 9297969747952281223198) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 1080981570527608886) (lf 8389369933) (lf 8389369933)) (node (lf 16443580633) (lf 1130533261996294212) (lf 16443580633) (lf 16443580633))) (node (node (lf 1843393) (lf 1144013269854748707) (lf 1843393) (lf 1843393)) (node (lf 4362592303) (lf 1008905283852566580) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 138003205521435) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 7969660047360073564168) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9666265043505212620807) (lf 3178833) (lf 882783597659455502) (lf 9666265043505212620807)) (node (lf 26941055082509) (lf 900812294920405020) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925323) (lf 1080976072298299436) (lf 1925323) (lf 1925323)) (node (lf 139104396091621) (lf 698140415546802196) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171591) (lf 3408255) (lf 1153056754604359702) (lf 1171591)) (node (lf 11879686313) (lf 1080981568782778396) (lf 11879686313) (lf 11879686313)) (node (lf 14967054551) (lf 9371765743541136310324) (lf 14967054551) (lf 14967054551)) (node (lf 1675407238955417652) (lf 140754334023716) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 963870386419851410) (lf 16107503651) (lf 1153040263674527792) (lf 963870386419851410)) (node (lf 516157) (lf 9371810767442782191646) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 8265060184905422045248) (lf 6376054815) (lf 6376054815)) (node (lf 68727329366109) (lf 138004682096720) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10773348927598900822020) (lf 900825489529700416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819226783) (lf 131954281611328) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 1130500272620437512) (lf 16443547813) (lf 16443547813)) (node (lf 3244301) (lf 747672310303211528) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11342520453) (lf 3375457) (lf 6493929535256949604372) (lf 11342520453)) (node (lf 6936768500368374268044) (lf 9297933718055750565916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 7527082325669036064814) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1071941933398343700) (lf 1957999) (lf 1957999))) (node (node (lf 1450127) (lf 900809546141335580) (lf 8560172045895129923620) (lf 1450127)) (node (lf 12148170899) (lf 963862689837924382) (lf 12148170899) (lf 12148170899)) (node (lf 15101272279) (lf 1080976072835170356) (lf 15101272279) (lf 15101272279)) (node (lf 139104664461493) (lf 1130537658029604902) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 237595) (lf 1135001675037114412) (lf 1044953867785797712) (lf 237595)) (node (lf 2056383) (lf 1080987066475216926) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 1080976074177347656) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902398014) (lf 1108004265991782488) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368103) (lf 918844280247222339) (lf 1368103) (lf 1368103)) (node (lf 11953940561512800755778) (lf 1135024765116842070) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040911015) (lf 1130538755527983112) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 1153051256106614792) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 548871) (lf 3227941) (lf 6051207673089068548108) (lf 548871)) (node (lf 10847144912193109418018) (lf 1135017065582231619) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13758963909) (lf 138554572603516) (lf 13758963909) (lf 13758963909)) (node (lf 197919140266084) (lf 698140415009931276) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1138699) (lf 3539297) (lf 738671708118220820) (lf 1138699)) (node (lf 8707709976289488437388) (lf 7379481341585722294300) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 9371756733043346669614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194347) (lf 1130493676490096662) (lf 16175194347) (lf 16175194347))) (node (node (lf 96766553849992) (lf 963856087936163868) (lf 1107975676206120996) (lf 96766553849992)) (node (lf 8929043885775664726162) (lf 6641602572536254922782) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101272265) (lf 9298122882434240004148) (lf 15101272265) (lf 15101272265)) (node (lf 69826975162455) (lf 140754334040102) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1269899) (lf 810743601377476654) (lf 140751984590928) (lf 1269899)) (node (lf 2056363) (lf 9372080983420424912926) (lf 2056363) (lf 2056363)) (node (lf 17248821465) (lf 9298122893429356281928) (lf 17248821465) (lf 17248821465)) (node (lf 9445881521099734106334) (lf 1130533264412213352) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 7969876222341210996748) (lf 1409359877)) (node (lf 128104447402149) (lf 131956428505155) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503908999) (lf 7896017206044386557996) (lf 15503908999) (lf 15503908999)) (node (lf 16175145129) (lf 1071941932861472780) (lf 16175145129) (lf 16175145129))) (node (node (lf 10537246859) (lf 3162479) (lf 738672807629848598) (lf 10537246859)) (node (lf 131404458762415) (lf 7084369465202851627036) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761491) (lf 7527172397661583638574) (lf 1761491) (lf 1761491)) (node (lf 132507192107185) (lf 1130534358420930582) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 29139004465157) (lf 819741998096760862) (lf 7969876236634862157862) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 8264925058224903012382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056415) (lf 7896107283534492270646) (lf 2056415) (lf 2056415)) (node (lf 140204310323383) (lf 140749299908635) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14966579351) (lf 918833285130903604) (lf 14966579351) (lf 14966579351)) (node (lf 12953559197) (lf 918829992770109486) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 9372081008709192351820) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 1130538762775740532) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 738668409583337486) (lf 11074183301)) (node (lf 11745468587) (lf 7379409283991684235292) (lf 11745468587) (lf 11745468587)) (node (lf 13490495625) (lf 8265006130714777223212) (lf 13490495625) (lf 13490495625)) (node (lf 68726792429645) (lf 972862741193359374) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1171471) (lf 3449251) (lf 1044917583902015510) (lf 1171471)) (node (lf 97318524526761) (lf 7896107269240841109532) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098999269854691524) (lf 9371954891426951331886) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7852679219) (lf 1130522264732368932) (lf 7852679219) (lf 7852679219))) (node (node (lf 47832447049751) (lf 94569275613228) (lf 7969876242132420296752) (lf 47832447049751)) (node (lf 135801968320663) (lf 7896026205547059920926) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 9371954895824997842998) (lf 16980386013) (lf 16980386013)) (node (lf 135256306680024) (lf 1130538759554515012) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 352291) (lf 900819991971561526) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 900819992307105846) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 698136016694919176) (lf 7852564549) (lf 7852564549)) (node (lf 3449251) (lf 6493929528659879837704) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 1044913185855504398) (lf 10134610055)) (node (lf 90673421238059478307651596) (lf 1134999475544096796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551710733) (lf 9298122878036193493036) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057627309) (lf 1130494775867523092) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671480971) (lf 711654507528044572) (lf 8781397866791225835556) (lf 10671480971)) (node (lf 12953460905) (lf 9371954881531346681884) (lf 12953460905) (lf 12953460905)) (node (lf 16577716439) (lf 1080969475765305396) (lf 16577716439) (lf 16577716439)) (node (lf 16443662517) (lf 91269867634726) (lf 16443662517) (lf 16443662517))) (node (node (lf 188437) (lf 783720904101576748) (lf 972885277557784644) (lf 188437)) (node (lf 1007679) (lf 9298059819944828796958) (lf 1007679) (lf 1007679)) (node (lf 1827031) (lf 1080981571198697536) (lf 1827031) (lf 1827031)) (node (lf 114852565098911132447113276) (lf 17180524571) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99517145063557) (lf 963875879145439267) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592305) (lf 1008916278968844360) (lf 4362592305) (lf 4362592305)) (node (lf 7986815079) (lf 972862740790706184) (lf 7986815079) (lf 7986815079)) (node (lf 3326223) (lf 7969876220142187741192) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 6125057699778824273932) (lf 1106053)) (node (lf 100617059377319) (lf 1008918473160097859) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369609413) (lf 6715398563727063498796) (lf 15369609413) (lf 15369609413)) (node (lf 197919140249672) (lf 1130494775330652172) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 11476770955) (lf 3309923) (lf 882786896194338836) (lf 11476770955)) (node (lf 61026184060971) (lf 1080959578549895196) (lf 61026184060971) (lf 61026184060971)) (node (lf 1958111) (lf 7896026214343152943150) (lf 1958111) (lf 1958111)) (node (lf 132507192058031) (lf 1130500273559961622) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3422740499) (lf 131951864864796) (lf 1153040262869221412) (lf 3422740499)) (node (lf 64324987412517) (lf 7527046288075924013086) (lf 64324987412517) (lf 64324987412517)) (node (lf 778333) (lf 9371954894725486215220) (lf 778333) (lf 778333)) (node (lf 16577880279) (lf 138000521101360) (lf 16577880279) (lf 16577880279))) (node (node (lf 10478164998020038606868) (lf 900815593925050414) (lf 140753863868496) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 864785697729937452) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 1135039060915486792) (lf 942181) (lf 942181)) (node (lf 9408965512754617893054) (lf 1130538761970434152) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483134469) (lf 3277107) (lf 1044912086343876620) (lf 2483134469)) (node (lf 97318121808009) (lf 138554572562556) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874309) (lf 9371756731943835041836) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 140754333827084) (lf 1925227) (lf 1925227))) (node (node (lf 112710479093899) (lf 3482023) (lf 9076536757075279380502) (lf 112710479093899)) (node (lf 131403384938639) (lf 8264961085922410414108) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 9298059828740921819182) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 140747554906134) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516339626117) (lf 918821190502998046) (lf 1044926379995037734) (lf 99516339626117)) (node (lf 7986405427) (lf 6715425577628246376478) (lf 7986405427) (lf 7986405427)) (node (lf 1728667) (lf 9371846809433940754486) (lf 1728667) (lf 1728667)) (node (lf 17249001717) (lf 138001863278660) (lf 17249001717) (lf 17249001717))) (node (node (lf 15100797085) (lf 1008905283517022260) (lf 15100797085) (lf 15100797085)) (node (lf 16980091061) (lf 1135002774884286510) (lf 16980091061) (lf 16980091061)) (node (lf 1990891) (lf 1135039061855010902) (lf 1990891) (lf 1990891)) (node (lf 17248952513) (lf 7969624018563054534664) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1105927) (lf 3293509) (lf 9076536752677232869390) (lf 1105927)) (node (lf 15772016811) (lf 1080950782456741916) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906181) (lf 7896107278036934131756) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429720636300764741676) (lf 1130533258372415502) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1215988393071165446) (lf 3391869) (lf 8781623039076013375510) (lf 1215988393071165446)) (node (lf 106114751783081) (lf 9371846795140289593372) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098999269451923604) (lf 7084369478396991160372) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880275) (lf 1130533259848810532) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145171) (lf 105564391891008) (lf 1044931877553176624) (lf 118209782145171)) (node (lf 1107986125593821334) (lf 9371765731446508404766) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353229) (lf 7527172407557188288576) (lf 16980353229) (lf 16980353229)) (node (lf 1024123) (lf 118757658394704) (lf 1024123) (lf 1024123))) (node (node (lf 1400995) (lf 1008906378532118582) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 131953610522678) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 698140414741495816) (lf 16443580645) (lf 16443580645)) (node (lf 3383707) (lf 8559964864919107715080) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3277145) (lf 8707836058382994440206) (lf 1237127)) (node (lf 130303739125901) (lf 6715389547731715719196) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 9371954890327439704108) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 85222083919892) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 7969786163542802956324) (lf 11745222791)) (node (lf 8855301943827497320616) (lf 774711505488019486) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9076798002144061571222) (lf 7896107282434980642868) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 1044926383417786406) (lf 16980549861) (lf 16980549861))) (node (node (lf 729111) (lf 900814494413422636) (lf 8707836088069808390212) (lf 729111)) (node (lf 1548467) (lf 1080976071358775326) (lf 1548467) (lf 1548467)) (node (lf 1826975) (lf 9298167925027583557696) (lf 1826975) (lf 1826975)) (node (lf 9445872513900345131196) (lf 1130531064315183192) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125906229502117) (lf 1008911876090257472) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559293) (lf 963882481718313036) (lf 17248559293) (lf 17248559293)) (node (lf 7986798631) (lf 1062934733338279944) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 1044909887320621064) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 7969732107153134878732) (lf 1204359)) (node (lf 127004935774343) (lf 1144026466477916236) (lf 127004935774343) (lf 127004935774343)) (node (lf 1761481) (lf 7895990184446622285868) (lf 1761481) (lf 1761481)) (node (lf 15638257865) (lf 1130511268005314572) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 3228009) (lf 8560262109091584475156) (lf 1155085)) (node (lf 25841409253391) (lf 7084360458003596869660) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395977) (lf 9371765740242601426990) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 137998776270870) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013723795) (lf 1144000075715338268) (lf 9076861023945032040484) (lf 12013723795)) (node (lf 64324987297813) (lf 9297933719155262193694) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 7379562420672666271798) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783927) (lf 1130531061630828592) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684861581) (lf 1135002774548742190) (lf 1153052360986968152) (lf 12684861581)) (node (lf 4094074925) (lf 1008900885806055468) (lf 4094074925) (lf 4094074925)) (node (lf 843843) (lf 1080981572004003916) (lf 843843) (lf 843843)) (node (lf 141304359002305) (lf 1130534364192292972) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 8707836057283482812428) (lf 4630814725)) (node (lf 792726454291169416) (lf 1144052854756982908) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729259970569) (lf 7896026213243641315372) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 747682759824424974) (lf 15906726091) (lf 15906726091))) (node (node (lf 11611119757) (lf 3277173) (lf 1153012774138593302) (lf 11611119757)) (node (lf 8781505959783715651726) (lf 7379562406379015110684) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14161584277) (lf 9298077843139431333934) (lf 14161584277) (lf 14161584277)) (node (lf 1153054011731837160) (lf 1130494776941264932) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 810733704834072708) (lf 1008893184392585246) (lf 8707836071577133973542) (lf 810733704834072708)) (node (lf 7986405399) (lf 7896017198347805163550) (lf 7986405399) (lf 7986405399)) (node (lf 6510321741) (lf 9298077847537477845046) (lf 6510321741) (lf 6510321741)) (node (lf 16577798361) (lf 1044942876092203076) (lf 16577798361) (lf 16577798361))) (node (node (lf 1581213) (lf 131953475477556) (lf 1581213) (lf 1581213)) (node (lf 9298023808193998979228) (lf 900818892795478068) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876069) (lf 1144046261780856928) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 5534689829625983565832) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3375437) (lf 792711605111881742) (lf 1543626759)) (node (lf 24741897609229) (lf 810740302372831260) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679563) (lf 9371846803936382615596) (lf 1679563) (lf 1679563)) (node (lf 139104127639757) (lf 1130538755930636302) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745222795) (lf 3539325) (lf 9076861016248450646038) (lf 11745222795)) (node (lf 132504104607919) (lf 9298077833243826683932) (lf 132504104607919) (lf 132504104607919)) (node (lf 12617996333166656897046) (lf 8264961099116549947444) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2007157) (lf 1130538757407031332) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145159) (lf 117659019796566) (lf 8560262124484747264048) (lf 118209782145159)) (node (lf 450613) (lf 8265006123018195828766) (lf 450613) (lf 450613)) (node (lf 8523620447) (lf 9298059838636526469184) (lf 8523620447) (lf 8523620447)) (node (lf 2056435) (lf 129752774836304) (lf 2056435) (lf 2056435))) (node (node (lf 55528894341157) (lf 1135007169977540662) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292335) (lf 918839888374759488) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 747682759421771784) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 7969732104954111623176) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188989884648439812) (lf 3490139) (lf 1153051256509267982) (lf 1188989884648439812)) (node (lf 103915460010125) (lf 7895981168451274506268) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 6715425586424339398702) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 1130531059751780372) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11879440525) (lf 819740898585133084) (lf 1153018272636338212) (lf 11879440525)) (node (lf 7717953587) (lf 864783498035593246) (lf 7717953587) (lf 7717953587)) (node (lf 5973401673) (lf 9371846808334429126708) (lf 5973401673) (lf 5973401673)) (node (lf 16443547829) (lf 1071947981182058534) (lf 16443547829) (lf 16443547829))) (node (node (lf 729097) (lf 1008900880973979692) (lf 9003074065242245660740) (lf 729097)) (node (lf 1564851) (lf 1080981568916996126) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600517712) (lf 9372081002112122585152) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089087) (lf 1130534362850115672) (lf 2089087) (lf 2089087))) (node (node (lf 8412490009117514285188) (lf 1135012667535679552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 614467) (lf 1144026466813460556) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 1098963530357309448) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 8781623031379431981064) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335443) (lf 3457325) (lf 792710505600253964) (lf 1335443)) (node (lf 8486322021408760414342) (lf 1135024764781297750) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430052487) (lf 9371729710346070769708) (lf 14430052487) (lf 14430052487)) (node (lf 132506789388457) (lf 1044920335097200652) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 42334217674757) (lf 3178861) (lf 9003074038853966594068) (lf 42334217674757)) (node (lf 91277957943850287122169894) (lf 8264952078723155656732) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 184724396580936) (lf 8265006131814288850990) (lf 184724396580936) (lf 184724396580936)) (node (lf 17114718383) (lf 1130531059885998102) (lf 17114718383) (lf 17114718383))) (node (node (lf 1946329107) (lf 810734797835231262) (lf 7969786164642314584102) (lf 1946329107)) (node (lf 846776247694688404) (lf 7084333437505344225310) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056413) (lf 1080969475899523126) (lf 2056413) (lf 2056413)) (node (lf 140204310421719) (lf 1098975076504469552) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10551960982613777399830) (lf 864790095440904244) (lf 1153052362329145452) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 810743601713020974) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 9298167931624653324364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358904033) (lf 1130538762238869612) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 6051207674188580175886) (lf 13221568645)) (node (lf 1044931881915957384) (lf 6420178592157042720796) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57730333745161) (lf 9371765739143089799212) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 882790748645785614) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093893) (lf 3228023) (lf 882787995705966614) (lf 112710479093893)) (node (lf 35737416622125) (lf 1080969474154692636) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443482309) (lf 9298122879135705120814) (lf 16443482309) (lf 16443482309)) (node (lf 1153054011731804336) (lf 1130511269615927332) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 3691241495) (lf 1134993975838007326) (lf 9076861025044543668262) (lf 3691241495)) (node (lf 100617327796375) (lf 9371756724247253647390) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241755165) (lf 9298122883533751631926) (lf 6241755165) (lf 6241755165)) (node (lf 17248887001) (lf 1071964473856475204) (lf 17248887001) (lf 17248887001))) (node (node (lf 123158188507292) (lf 1144013272338382900) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592287) (lf 131953476304948) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 129752774959212) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 8559955857719852957704) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3211601) (lf 7969876223440722624526) (lf 9597689991)) (node (lf 59926672416805) (lf 918826693429919772) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663115) (lf 9298077842039919706156) (lf 1663115) (lf 1663115)) (node (lf 132507057823949) (lf 1130485979774369812) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745353871) (lf 3506559) (lf 6494001601647080685604) (lf 11745353871)) (node (lf 132503030833321) (lf 9298122869240100470812) (lf 132503030833321) (lf 132503030833321)) (node (lf 16577667287) (lf 7379562419573154644020) (lf 16577667287) (lf 16577667287)) (node (lf 1675403390463279156) (lf 792724804284579878) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 963870385950048390) (lf 16107503779) (lf 9003074054247129382960) (lf 963870385950048390)) (node (lf 499739) (lf 7527172388865490616350) (lf 499739) (lf 499739)) (node (lf 8523603999) (lf 1080976073640476736) (lf 8523603999) (lf 8523603999)) (node (lf 68727329366077) (lf 134150821412944) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88255274414894044026257412) (lf 900825483422752832) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 1135012670488936512) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 882790748243132424) (lf 15369543845) (lf 15369543845)) (node (lf 3162383) (lf 7969741112153366380552) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13490004101) (lf 3408225) (lf 675621313334919188) (lf 13490004101)) (node (lf 8707709976289488486564) (lf 9371720694350722990108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 7896017207143898185774) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324271) (lf 1098963531162615828) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1155209) (lf 900805692213452828) (lf 1153029267752779812) (lf 1155209)) (node (lf 16308936883) (lf 1008898686111711262) (lf 16308936883) (lf 16308936883)) (node (lf 14564384969) (lf 9298077846437966217268) (lf 14564384969) (lf 14564384969)) (node (lf 16980549813) (lf 1107976778201088038) (lf 16980549813) (lf 16980549813))) (node (node (lf 253979) (lf 1135001672419401772) (lf 1062968266563715152) (lf 253979)) (node (lf 1466539) (lf 9298167906335885885470) (lf 1466539) (lf 1466539)) (node (lf 1585320401457315920) (lf 9298077857433082495048) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544365527102) (lf 1130538760896692312) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 30239724199943) (lf 963880277192015939) (lf 30239724199943) (lf 30239724199943)) (node (lf 11953832472922519257092) (lf 1144031964371599446) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2023655) (lf 140747891343368) (lf 2023655) (lf 2023655)) (node (lf 3490079) (lf 1153055654153191432) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p40692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1641069325a5760342991c22d21c6134c853805b02de440439b873d220e441497fc5ef25021b1438592ff10314c8601d84cca63f021401d8167210d134625e9104899b133428d84d0a63b021401d8175210d4c6e1d2827ca6330824161926da4da203a98bc3370e15164e2c9858b262b0ccc105530b808a4c2a983c4bb097a4c1c87c531388ae1252940c1c525014bc619a833325e2441a988c6310c9d4ad62fa844925694c3e2d68020a61b17340228445261711fc20a447d88fa11e429a52f98ace14d2425c8111196212c0b892f8a6130fd4201522d8be6112491653078b8e4412982c70d0b690d061a0834507154c0e0b89087034a4a6296dd2db22054c06222862ca5ff20ec462488b9196222c2cf421f839a087a97ec70b25f722c445dc8c911754b6e96d873f22114be69759086a5ef071402a92818bde4a02979c3f525e54bd62748534a5e700ac20152f189da429a977c7ef0ff549de93b884aa5db00ac96e52e389c24b8a975c4bb080643e2974c29104114b9e362870aa59f4b3c40c52e580de4b8a969c8cb25a54b8e0b590a6a5c316bc35052df8526082296ec3f50b8e100a96dc17722014b6625384eea5af1b2c2ed85b4a5ab179c36285bb0e16134c26a910100e2180c214842b08864b3422590f9112a3f541fa88cb00564b4e4258402a5a30cf495752cf9076227430352cd8856110c30585bd21f14b2e0d39298a59321ec3eb52c780c20212962c5ff06a30194214434f869e0ddc1a8526183864982957c1c5255d4b0e01e92c180ca021295fc0e102b94af60e28335041649bc30652bb90264ae646087e2a56f16ac95ac4e108514ace008800f02b14ac6007815aa55f17a402d820a8653079c09a832586520dbc19252ad82fe1d442ab83cd0efa46b40cf51e780e2479a955c56d0d221e1a8f8c3df23e14aa69548ce9073e3082954c395071e0e4461641618a3e14641ed878a82bb058400b815ca45f1c5c91752a78396010c0f9467b877e15649254677822204da2d1c67b0b4619da952c2672547234c40fc8af103d4a8612282a0a53f177c0fd529d896e14d2110c3d907ba088294dc3d706914a66088815aa52f16842d186a0a52b20ec44e52938bae475a0edc1c3005e098c0ed529182660c8a947c1cd251b1804110524987a24922945c8e110730dac4238838a51312a436a5287912a4a1646588b2a507073c1248020a5030cd41054785803216d2153c2a70f0a1a8293fc809116f22ac45b527d85f60e2a93dc1cd0bfa16d293cc8450fa1201603b880524ef232c3e95275912e209e4608826a4e71824938c20924df2114449486390f6218a936c8c910453a0612382b0919f0c4474046cf8b6a1d5c36785348f8b233c3e2887f0af51d861ca876088030fd4200526b8a4214cc2415269866a2f1a933c1c303b51d863a787608d9b1d5c366526587ea16f42178400a4c71f7440346cd8d9a14d2930c3110b7e00cc0ee525f8b7a10cc305525d8dfe1dc292dc57107c21e32925d24b0af549662a484070905495e3aa85690e521e2a92ac17f078a04fc0cf5221877a4882929c6fb24a31ba42da524f873e192c3b2524d8afa492e1f48883110a210a924c24705920ada923c7530a961bc43ba524587aa1e32921c4d924831f1c3fe47738a9e1dca91fc45d0eb215b434b878d06f218fa91ec7530ee21dcc36585d50b691eee16b86b88f7300343dd87b8a4771d54386878b0a461b5291cc57d0efe48de46c887c8fd7231c3f5523587be1e3a919c5e50c1948c62df81daa45f0f6c3c4522d89be10a2915c4b5097e14d2908c00700024842914c3030715489e2a48484a44b1be43a3522385f60d2a910c39507d1483e0c0920ea43f04440af478f8eaa1e3a90ec1cb0096008290dc5490a69229e46488a69ca3394c7288534a433203444a52178bbe012c20a521590f6213a406c8cb1009044e089838a8f871f0c4065213830e0252908c5bd0c164764201486f915621ba907c53506ea0662906c5452417115c24151f78036058a3fcd1f70ff1482633e82b68f9f1fe43e7920790fa15f2902c5d90ce9480e3aa82210bfa18043c752018c02087a8ffc1cd0441045e08b8158a3fb04440ac51fb848e0b1c15b51f981e20ada8fbc8db10f947d6098812b004147ce2a484c8a3e31d542b6869f0f1947be0e68603044147b642687dd91821f72451c8c1114547ae3a98772a3d3232c42551e78c06087a8f2c8a3118221328f1c7ef10fd2076468881c90d746cc43f4869910a21aa3e3c7c710d14786427887b1015477e1d291c8a3bb18ac22947898eaa1e228edc007000216f4200860b23b3212c465889499330f041e58c98a3af18d433951d5848e0aca8e9c7c911a9474604b86412391473e46c88cca39b0dfc15d51cb839e07441c551c9848e0a0a8e3c45b0a6947163a983b30cde1dd2444c74f1111470e41f87ef91a21fba8e0c1e1075609f28dfc11d0dae132a8dec2fb2377091c1d5838aa37305f42a0818ea36f46cc41f48898a821d8a422c8c9101d1f2e3e588448f6f1edc444859e9043236c41051b5894e132a8d9c8d1119d46c641e91af91b61fe28d6c8df0fff22143ff48d991b623628d5c097050546a61d5827e8feb236446d883c8f931f243fa51a782fa14ec1c9818e8b0305fc2ac83bf033d15fe2c0850f0afd469631f83850a69) (q (ReplayFast.packedGroup 6 0x1d923bfc7510efd211e219935c9003211c40047f7908e1fda418c885106120ee44288828f9b20ec3e647e790761f9a3ecc83b0fb1129643d84a488ab21ec22a47c190f61f023f2c87b0fc9216e457885a90a7231c429482f91a220ba416c8d1105921664688858906b236c41a405d91b601723dfc8ab0f7d21c645588c290c3230443047db91961f6a17cc8c905f11ed646487b48b3f22442cf4865911e167a42ac88d0b3d145e43c8516906f21d428b483590e2145a418c8770a2d20be4398516894b2194252445590aa11521b5c83706d520b641a836a85f320b417c47cd90620be23dfc82f05f101763e6805c801b1efc00647bd8f7a00323dac7b500191f063e0800ca08f01bc95b4221839a08827eac1cb253d3b0e3ab928883b717140ed4ec18eaa4aaa3b9c7530ee522663aa92448237061408d46d58eae1b52129c1cf04a51e1e3aa87868f171d543c5478d8eaa1e3210ec1cd043906660c0819883f7072c0fd41f9839607e20fac1cb03e907de0e581f68c7f1d6431f47718ea61dc23b7c7530edd1db63a9876c860f074418341f3839607ca0d4c18303511dd63a9877491130e84444484f80da480240cc56d2469203e2ff933a8fbf0f6c92b44c38eaa496a143c07123dd082e2a791c4832b0dfc1bc834a812b3f54143806104160254225910102ea421c08881cd007600840439103088e43e42de842b082e4c0c94c9107033606942f390470c16224c46487df019e440c7ea828704160254225910102ea421c03084172606441c2f3842b088e484487c40959faa0a1c30181cd00c23b04761842909c21394274910102ea421c01d8111004203e407f845f0a6a02540ca837f06e219dc261832089a31b1436f420ba2063f5440c844721f2112c880842b21c617a4143884f24be421c44981111192203c88185e9038a3f541438061082e13440ad820b034a01648234819a1c63f5414380612206181440c92c5220e4b9c880935326d2411c44c801120294b9e7ea828700c2440c302817526c5035606a802090330a1c276910709c2440427484d32206438c2f48fd500c21814978881900b2411c44c803f007643e484391058866213a44cc08501f608e240cd103113217a47608fd51d864b6c9408433103243e441d92e3118a4b9c8825369a20617a402c92cf25014d9e30392d58b1a1a0a853c6f10f6522667608fd522063b0c2dd85bd220a4b8c87c47e38bd20714969820a89a33f5422390f9089644042158417220617a41958fd5050e01840af8111109e421a143cfd52206429c3f1816702de421c880935b220e0cdc14392d509a10a1e7ea90a702de4404881935b220e179c9a988c311562264303428185020dc414353658a3a1252971c03f0bb6105425f84b5266943b634a86ba8fc7429c7ea90e3020a43b4971904722063f5402d85e9038a1f8a9b1d08726524d860828238a6bf0224068535d806a100a9adc44b09be4b129acc6350ce14c2e2eb930aa37b0f5c8de48b38d8a22cc4659357912a181a981c11126054d4e9a99102916722cc36f532790762062981c34702bd49c60e29233052649c2972c45709094b8e07c8fd4a4e707141499272909f00d4427925ea5b74a04969d26f0c1548060e6834724014a762b384ee832f065c06251098276033a7eacfd52206212c21b90f9087e440425d93271fa9100e1fa85bd0805212e425910102ee3f5244ec4c12539212e7ea92e31095213e44a83f50b7a4b4a425cfd51096013c0298051214e4c0c823484ba206212c88385e725ca213c30190e325022064884883b113a182c2dd873b2209213e037884b220e3f5421481710886421c87c802b109d212e96d90ed1faa212c02a805300a2438c853904705464a32425c5ff1faa440c0b8816b210e429c037933b0222110c0af90f906560d1c1fa85bd0056438c0e285e91096082a9aac1c504154c560e285e926294d4e2dd91050b7a12e487c528d80da07341a3928ca6a31634304534f832604da9a6c0e900414d2e2a18588a5b73f540bb92daa5bf071496f52dba2023f54971910125b63f540b58171214e421c03781112532057c1ec81a5208e01449a5850b08514d2e82382bd0bc617fc30185fb0696438c15c82fb05222e7c1ad9318a69317a497453478b7a4d162f28608a68718dc29a52dba2060af43028240a59b101c06247d790f61f5c03b484fa206179c22190f907ea10ac96d884f10f6226c96652958fb24a543045341a52a1f6291ac69f24694cfe40c859f1076224295ac06f25694cf62488534a67701bc2768428a67315242655337809210542609334a5ff015497f52398aae48e2450c8cb11414cd622b8534a66708b40425331807e0212997c8c90fbd22a646088a8a65b09842e1847126214cae93682c0a633071498c532980760212456c683103220ec4565015834a056a3f1c2910412204c46087e301a2022480a532782e2421a419c8db10660daa244c54909114c8e2158084a5cb429c0b58fd4a207440c03292e51fa94c7e31185b4a02b03fc80a531d82060a12974c1c525d14c1e2b185888fd320ec3f452eb8b9a18d43518674a5b74c1c9755103a5b63f54881844d26464c7c95a931d2201479e0e691e6a63f4c8c226931f214d4c8e2fa844d085208b411a90e321da4bc499184ed220e17bc0e280ff01f2405482380890522) (ReplayFast.packedGroup 6 0x4c62889c42b088e11348bc919b2226462a9c2c5cb24ce4784984537d8bee174c9b8c21f043a07e48de81f6a6df177c0fc533b86f20a0a965c5df03ed4aae13981f6a4e7159c989526f869e0ccc5e5511589264672889c5e901e6411481c50f1a2f241d487e90f0a22300dc98450fd8bd249ba878c10522c143ae30180e30439438633386baa14b0abc2fe91fea10b044406a9298a0930abc4685045a596413a802c3d9069940060cd81be81a74014069842b012a11342239049208a03fc8209000a00b401422680d2a0330f3c1f950138af620bc43f458d8b1a4e22807c2fb063d4016069844b2009401e1818ec2a00b034c2158095200a4df487093710c1d4016807936f23ce018c301821d07ae0a240698447020a0734215809500fe03fc8028ecb1d9243f48789019006211ac9c29111200e122c15486990d3e1a54909802106020e2c88a83ef0ed61ecc2b9920d093219c442f85b723d21002803d1130936217c42e91e9114e10042c6858b0d054016069842b012a401434a860f21d649ca802c09501a610ac807828900c6073499d860f112a47a480292ab2026413c0b79006a0274294809805726bd401604a860f112a47a48029084a71b093c2da533ba65e4cea9c5c5230a5612529c4c2950d054e1e2d48670a69315bc0d4508582ea421296dc63d21cb023c12950e1889611348855041a09e11ac881500fa01e410404a80d3085611342239049208a17a4938889523d2413c07f9000a0231be4263500f81a610ac04a9011089a111c87280ff21c24b6c807849b2692413a9c2c5c3011200c413091ed814a47b420050eb89ea2fea808c09501a6041402c842b0896113422380ff2022405c88590ef011217a4857501180b2404487585e9253e42bc4228089112649c480950eb8522016487e9019011211ac068932f10ba126a808d0f121d640442f490f1209e47a444a925ea707066c9c0c573037d4dfe2349264a6fb112c22390faa6f715249bcc45709014dde1ed838aa6eb1fbc8d3531580b64c52802c84720094dce41a87eca6e322548f4904f01fe405a802d04f20094dbe04180d2a6a3150c264526fa4de4a7a821d043253d4b160c99212a57b16f43f1525b8a92482a922c45724b1034e9b780d2a20304b408d50a98b76182a827c0312489413643088970c1d40fe1f9836f0691034e97f80d29197232c5b0813f1a4d232e0a181411685034e82680d3215240fc820904900b617a44658be502864d54821c8452675232e85480d32082413482481051196410a825d1d907f9232e81f80790bd2016c962925d209e412c9688293115e204c2c688caa1534134069806524ba10a42f19361215244048568be502822be2880cbe502862f1a856c56f21570f640d450a9a152428c8558059053a082440988451152224c9a88682a09b42b4826936f2081413606990ad207e025488092ff2092496c96285e90972413c826833d0b764b3c95750ada6de42b23dec7bd01a1495e01f924f8ba21052856c09501a6440403284290bc6497446392c5215a015c0828239010a00fc01c9257257a493c9b4c089215f0a4484350ada6d242a485190ab215e12e402c829d041a42b442285bb1126181a9b7c063119144068808094a64b4c9410252bb908a0812880d2bb007e01944639101010900d601a92dca6db0734010536b8b1610023ded2b90f794da6854842f21494d8e264935d8a56120a9a9c22900c6236a9a4c86110994aee03288c7257643ec217910aa677224c307c60f0b161832981c5d725c94bfe03288c6a5e315c40d452e788b6484a857c333066a42ba971c7c1102d480e235840081a7018446380d2a207213486fc8610935034e04a9203002200fc01c910325c6018421488c924ba178c0ad819b0ade041424a845701a64004822846b17c5034e86f8be301a64b6a971c06124b64af404484291192178c92b805902b6057c0cd832b020a033c92792b90522204c10652dba01e11ac87052cba3b249c2937d26f24e14af680c842f20254aee21c842d21f94ade93885bd006a43d644a90e3a3d24c2286fd04321be43d4808805921c54aae08892cb0042117c24a529f80b24d22944c5e9041149ce24f8863113549c62de8608a4bb17ec214525ba09210bc8225257a1ca10bc870524fa1e210bc87540d380b20a4410492bb01a549162359264a46b1d2c3658748a4630d6466b520380c2440c0425201805a11ac1ff51ef8b76183a8e2c5d70829469631187370e7a1b542da510787ae0d2a880c1052201440e0308105118e44064648238a1f3029c01050e381120a74843c0d12576082246dc2a511a317f410e48cb91521a0a464c6030851231e2fa84289187111c97148c18bd24af2457c5e924e522ae2dc8608912317a4938488f8bd24b6a227c44f266122360e69202910b1d648d2488380a24d2243dc33525fd21e602a92e88b27016c2c942a78d5a0a9a43bc1c3246121d63a7924e90e71d4c92e418f82fa063a0d0c17f03411d9e3a7876683bf070c0ef41d9838607620eec1c303b906460be8190831705f40c5418d82fa06321fec3f507f90ffe1fa83fe880b0fd420241a382fe068a0cfc17f033d06760bf819c841b07141064205838a0812104c1c50411081e0e282068ef71d443bd47818ea21e023bec7510ef91de63a887788ec71d3c3b147658e9e))) (q (ReplayFast.packedGroup 6 0x4940c7530186fe09fa97fc4a7098d4a261bc827ea347192c57451a187a20ada8cec7090ef90c3e187826890d321a446f519b8e061df28c5c27d049619c28bcc4c722ef01248e2513f82721c0c1a65117841e0ac2888c5cb1185435e2e9803d03ed429622692fea0eb174498050498b9e17448bb5039806e4ef48f092dc8b1b174499b41f38b1a124c0f94ffb8b160822129c2530715206e03490a48fb7045409b45c7805220149eb45938bd216fc30444dd80d241220f9c4dd279a07cc7fd907500a2206c8bc802b00ee1f4c3ed93b30312064c81c8089014611ac8c544dda79a07cc7fd907500a2206c8bc802b00ee1f4c8f493b309ba011c9e344dda79a07cc7fd907500a2206c8bc802b00ee1f4c8f493b309ba444488b9309063a171c8d044dda79a07cc7fd907500a2206c8bc802b00ee1f4442287d323d24ecc26e913f0cee435c2c9930890374eec9d9429b8b7e00a42f480510fa61f44406884510ee0774441928926aa0bcc1cb8297053620cc40d8266804f009c21a9308a327010c0fb50f1907a0fa27cfc31103b113760f98ffb1f3e445c01484dd233641d402891a30fa620349de91a102ee05c48789192a223172c8884f9f83e63fec26e919b1f3e3e74113919d274a011c9d853718bbe012c9b850a1808e177418e81f889bb13740f98ffb20ea014485093d322f142860f98ffb20ea014426e81f31ff6428403b92c9273542860f98ffb004e42849ddc4bb27754f5e2df88c2a7a700ac2de93a780ee438e87187d2a743209c16052958b7e4a52129c63d04a546769d090d6a09b00a403b4c4f8b7e179462788c28c1b009402880768b1b18349e990d7279a163481c919d209a466c2f281f31ff64e9c0278055227e462c822917927aa4eee9dd9192a7ab138422188c8a74f4f349d353d3a79a07cc7fd858d2072009402980770c1b4f348ce904d23361794964889b0c194f460128076a79f00942f29295a52a01da9e6d04d233613760f993cd1ff5136e26e84db0a691636826919b03e63fec2c693cd887a462a9e4c46308011636826919b0b1a445c2df919d0bca4f2494a93a6a79307cc7fd805101ea41d29d3d3a703e601dc7fd51618082064c33b8309271e4c222c6d3a703e63fec07a907500a201dc07a9075233a41348cd85e50fa24b249e488a7113645842c68608a79307cc7fd8051008641348cd919d0fa24b24422889b279244fc9e5c29d25111246246849111394e9e8c5904d233607cc7fd8029222e00ac8bc8027214213148d085bb233a1794304889710c2126c231921708864e9a9e4d19d209a466c2f28273044607dc2db860aa78f445c9e2c5cb26114f0e12e82c0a6fb089c9be533d891a4cf296fc5ed25bd4ef618993bca34707cc7fd8077231610c421d9179232612ec95a91a2a783118c9dfc5cb08014eae2f6802527554ef62e481dca09b41349ddc1f302ee3fea9dcc5cb240541368269192a76f116431f53b585f60d329d9d0a103e605c47fd53b182e242829d7c333178d4eb62f6805527570a749d4c07724f208221ffd1e907fd4e9e0bb9192a74b01b49be53a183e605ac7fd5369888a1052991c6030439468e86b81672141445602c9368918700bc12e926683e707cc8d1919a8b2b016c199935483e704148b08595227e07cc2f491150c0e224c422929f118641d402d849321ae46742708293040e0cac95f511583e616f42dd917909724682461c5e9253e082483a8293222916560f9844b03e6230c11291170b2a0c4c18891a121e312f48504595a346466c4618225222e07cc87891790b2a12ec850459583e6230c11291172346466c8789179097246842df92611012203445b88950c0e165436f48c39186018c99490a126460c5418891a1222e00f49cec5dd03f14c8e03191a32336021401f803d22f243c488b51a383e6413639f91a2918707cc82688c30e7a466a461c1f3209a12e48bc830921e2230c88b50f18b7a00dc0ee880d112a183c217918aa09b0c2403191a1209a445c19285c921e208b48cd918b264645e401b842f03ba486690c860ea64707cc25d8324a1e307cc2259328a09b07cc461c225007a018c225860323ce4b1c10e82fb07ae0d320f9cf9f1f3a230c88b803d00ca41349ce90f1227e479c0f98603043a46f40fb85dd0e8d07ce878913f020a45849ce919b2646413403288c3222e00f40f981f904aa168410e92758512444e16092750c1d43c69d08447273a466c991911321e14e8e28c84eea743019482688c3222e00f4042539f875647229ced04d00ca230c88b803d089a0212991d04d00ca230c88b803d264541364619117232608cc8cd904d0872462a826c10522c2230c88b82332336089489f860f1126211494f904ca733018c04253958df23b0a8f6c5d303ed413607c9074989f203444a8608918703e48c5810522c24e5486b907523da074c82680ff20720a0412e919301fe018401f810522c23e7c7ce8447010a13e427a8c4f09d2230c89f904323364e4c92b48c3845a230c3a3504d888e41349cc919aa09b464c21c904d093d4e6e44d860ea733495c9cbc54908ae03fc24252f9894e4be29cac16f23254e4e2a492e4a3db45e401b85cb232604148b080f901fe41d48c59039085a0974235808923d94e4601b85cb26120c449c7c8510f8607729c2c25d27094e2602c82910bd2) (q (ReplayFast.packedGroup 6 0xec264546381120292361c373070a0a0c9b686c328fe51f4a3a85330a4200fc2439463007e00ec735826128d63052a31c5210a6600fc243826128c530560c08a75007600f41b98381063e3052a3ac0231b8600fc01e803b1c2a517470494831c3e51d439e85210a5e1322a41c877101648549bf8e18a207440c200547fa8fe1b0aa40c1711ce551fe039947d8926041aa3dc1731e9d51d6290852f099d51b6200932da4ee01da361c38506f61b0c936c0e3056d3036606804b007e374a606cddf007a3af24b4c049114b05c473046c3a6da2294a2e932d28da1b0c6e9896924da3ad24b4c8a528da1b0c6e98373070a0a0ca2e8969181a0902a33c559286930360bb816b1d8a4ad47424969a8ea2e62361c5c50d8651b49b688a5265a18c4a2e81db100e228c327846f1bc61b0c9b688a5265a18c4a2e85c503b6201c451864f08de51ac9b68049110b05c473746c3a8da0dcc1c2828326da2294996945d0a4214a4299852f110a008c7048dc30b8a499c401884528ce1b0c706805525bd1b0e3188e090b8a008c933880d112a200c0e1801306e60e04a3d8e1f0bee47fc4b48e1507ea30343db86c30b6a173c30f8e2b06420c4c6154c0d8bd638b4916946092d338240e1801306e60e0402485d11c0a0c7c2da83110d8625a460687b70bd61a047168721185d51ee2f28609086e10fc70a8e1d00924f54a3cce0502ca381aa33c373070a0a0ca338b9928ea3832a36d36d114a4cb4a2e946d1c12171401f8631004651e4933546d8a4214cc9b6803f090e0dcc1c28283114a4cb4318945d28da17140ed9479900e228ca35864ea8db00fc75e946388e201f45c9532d9da2171471381db10164854996803f009237cca2dc1711cf94cb671380231e7e11c420248a5a6da0dcc1c282830a6606140c08521030e48740238487114a3cfc7138e7d08e2098453a8b9303ce30560928c24915b17dc10e48a58a4214cc0c38185243a121c9b6803d00460dcc1c282830c62518c4528dc3115a383410e85e30bee516c70f48a584c251b423885c3265a305462e88a50526485420094751bae10c47735475843a17dc35d546d84c2519c9918ee2a8cf0a4c5c45463808e00f40c38185243a008ca3194671bbe05c4735526d852617b402a82c124da0822a34c4df0699519e23885c3265a2294a32d2150809518e318803d1b8622b470682271c3e1794a2d48ad852617b402a88ad04114db6a39936ca68301dc9a09270a6db518c1b98385050606141bd818728ca51a4a33936d0565519ea2e8185030e517ca33946d1f2a0a4c9b68ef2a8db517ca368185030e11bc7ad829326da3b9aa33d45f030a061c713829326da3832a2ed46728ba388aa33c25d04c23b32728ce51052a0a4477b4e518a6614a4290852f1c6e0a4c728546586e60e1414185330a423c64a328e10a8c70dcc1c282830a661484a318f191c2251cca32c4851d72098ca36846f1e19518ea39837b06e60e14141946509260ac4a318185030e51d4a338020a8ef3b8c1488e3ea8eb38347018e090522097ca2f5467a8c609841b983850506518ca3289470b4e14cc290848528da519ca355473830a061ca375471a4f201daa37c1cb004151b60c2818712e60082a35d46b08de11a470a546b9c3211c4796546386e60e141419465030a061c71180210396169c766825d128e518ca338f3aa8d314cc2908484a8cf14cc2909467090a1052a33c447088a08eaa31c373070a0a0c0e58ecd1c460974299852107f6121ca318972a8cb06140c3936ca8c711ac7ab546182ee3872a2fc185030e259c010545d84be3822a2dc187030a487470a803d008e370c7028437256d51660a0819ca8af152c439c3af10e54dc6301807126e1515605081908cbf194c32f85b4a8a7175c2ea84c6a8131e8ca0454518ad61c740aa84eea89f1e8c1da8553285a47ac37186fca89b1d6431dc63b0a69512e0e781cd0561512629d939aa88f04d437c84cca88b05340a98020a887155c3a8817d0a7620baa20c31d285150fe12682b68dfb197432885b48dd71bac37e85b4a87b15542ab8d6aa877478c2be5439817e0662a1bc52b0a4a13baa1ac1a128671fe42bd542f85a650baa18c54d0f4a1bc4a16542f841e0ad2a16c3b50ee150ae2a99408a8470e4415f9422a85317740fd54278d3e0ad215cc7150ad21e2a15ac2b906f20ad2a12c0e30d2a0b6415b53c78f321c5476048758a6e4f1c43a5423848a099aa10c20f069d507e107941d832a0acaa0dc7f50ef95066257811aa82f0ea48f55415901e23241a55413879a157c3bf541188be484aa07c5d903ed4f6608e93d8a5c316ac9705209818e48220fac5d903e9503638b878aa81717742ec8774a8130ed48f554078a7a21d2a02c7990d2648baa01c69501c61252a00c7a510e54ffe22f80d924254ff610c929aa7f71f0443253f98cc219542da486987821df226cc86909b14fd605993f4a7ef091c16580e30d3e0f7c15b53f5815200829f9c2dd03c208da9f8c2fb06454fbe2928484a7db1c0c09c834ea7d746dc3b253e9899614ac24253e791b21dfa9f2c21901b60ac29f1c27d27c317640fc53df874215043208764a7bb078419053db884216d29ecc6d706454f4e0348020a79b19948f553c791aa20ec2bb53bb8cce02ec14152a3a54609929d9c3cd0efa4ec68d681a0a737) (ReplayFast.packedGroup 6 0x6140c381cb0042011c34186af110a10c47a446838856173431681e30cea18bc34154419dce10c477153859eb610c479f520183be17341c2818506e6061c31a86a30cea18b47d0c27d03c651ba782c0811ec617d40ef85cd0a660e141b98521070214bc78284831f4218d435186750ce209f40e585b50dc61b5439987709f4300940c281871f42072c0108047270a015403b87d30fa247a442292df1eb63cfc9008e7ca70b3e840c381850396008402391e19cca05940b98e89256a3baa7d0c0251f423b9c7718eb5208b44448f093b89f43009402a80770fa61f44406884525be3b448888f3e9e0b02047b181df070a06141b98187243a111413e947d1f4201547824fa1830e061490e8fa11e0b3ad412e8c530d5e3c127d0c02500ee1f444228187030a487496f8ed104ba08dc5c84f63858a020470f8deb1ea63bbc7b1947d1f113d8e02a8025030a061c14992df1026205c41392c9058201dc12e84311d92487479b4f5f82e239d2794c02527093a96012802b1c2938b693180a4989f0dcc2908f28940700a40128e088b8f011ca2042c5a8fa171c0c28187058a48744b4c969086e10f479649699bc610bc6ef42c58b8e02040c0818312d2370c6e98de304ba4f5c21c88071bce209c16283e5037e161c6ff4969830a061c21f8437087a3cb47a78e191eb6025412e93d7100e209c16082931dce07349ea80211d2a01240b28e6e908f39f40b28ea48b8f02047d088471c5a51f42998521030e06142e3921d09063e8462788470c0a25a45018f3308a611ac6be4a039f4252442e34969830e061490e8f4f1ec63cb22e3c0811f42211c4b4948f0b8d25a67d08c4f108e06140c38ec5012a51f476885e5208a3af42218a0312d20082627cfa10102211c71681850a4214bc0c38f5f0b8e3b140e5921d0042011c26445c78b8e313c0288f750926391a7afc081108e3e84716948f1ebe1f0ca49c16b1d093d7e0ef80811f42211c7168f5f292306140c381cb243a00840238f631cd652363e181651d2116be2d786789ec73d8c44a91e92922413c0b287c31d293d8e9a390411eb53d7ea478025030a061c31a86a50bf652343e992c923d2226c76d81cb0bb248742da8f49209e49c496e85e71ebe1b2c7b15491830a061c0e5921d0042011c737904f1cd55236012860d00ee014c3e1948ca91f171c627805100a61f0c752948d892638c2716ce1d291e38242df8029291a1f4c96491e9113652443048e150bca179c2218e271c5a137c92e54919c1200a42df9308a91b01dc029948ca91f06140c381cb0042011c7028165291b1f0c7034fa1a8fa37cc2f28fa11bbe370c8228de29f43370c04081df070a06141b98187243a09f46e9825d189e37cc31a8fa124331a946ff4fa18bae06140c3867518a625ec2048020908f02040c28187108e05dc6e18ddf243a374c90c93d69dab012433b4e2d9c5a3b542e38c4f00a23e842498e54908f02042de88470c1622548f481771b8600c49844847908e520e44a860e908f17a40c2818723d2203442381771b86375c6e59111039a374c02380208d8718d493d40818102520c3618f15010238441c28373291a52440e581cd04fa3ae476f8239005e16fc2f4948f12a2182c4a38895014247a420084471e1152463618f1501025234a488185030e0082a48c03f007a00ec7848eb9272239a2a47c18111d5523621c8f0c9e3f179c30540818d863c54a4680811e3e376c21e8f0c9e3f00fc784842f1e191f0e0c2818309c2056a040c6c31e2a5234a4880231c2214cc0c085211e3e00fc01e803b1e123ae47348f0d0906413c23588510f8607740928a5f01022b1278fc6c31e2a5234a4880231e2238446ed948f1e3e01daa48c5bd0b7e3c240258eb89e3f1f4c40691e900464c24784804b1e3e3ae2a47c185030601540298edf1d1a4f542708163068e3c247868f2308d6179c8ed548d9e221b0c78a8e11030a061c01081cb039a3ae476f802f0b7e17a4a46948f0c1222544068f1f83ba12ec25c8e69062e3c7aa47d30f08561404214548d9e1a3844784946b885e4112361c185030e51ac36180209e531cf479446c38d86077aa45c6f10ee11b0e0e68edf03963ae41b9838504fa16c42e6837b0a420e0436186730de23c7c3b8873306960c84791831329130cd44ce530f830a061c98754858b5219e2a41c1771bb551aea42946b1bb605dc788546ba90a520c290852f28d50ffe03b83ff0fa5520ea429482a90f004c2e683810a5e4db63518635234a18b2794c73f0ee1309619a8bb28d871abc79441dfa6da1b0c0ef8f092906012c0248e111e323ae41318e6906e60e1414185330a420e042428f0d08de12e478f8327062e3092a42c73f1e51520e0248e69007e52146ed41df8d86384478c936d03be098ca418eb8a90b05cc78841df8d864db40ef9483807a011c6ed947f82e239a20efc5210a660fec24386c31c223c6423885c326da008c1b983850506077c6ed8eb908e2170c0ed880b242a1004a32c4311e19077e75c818114ea008c01d8e69024a077ca2ed46510151b0e361936d28fe37bc01e8373070a0a0ca418f3b1c46517401d8e791eae1484299848708d63052a3fc6c326da520c79d80231c465214766804728fd5216888880b242a52149dc8f56a90b10c47ab5483807e01246f7947f82e239e2a3ac03f28d7)))) (q (q (ReplayFast.packedGroup 6 0x4cac96f48a78b9a00641c0852f0be24db23f2cddb010201c46eb806f1b86022402782911b9e0ccc99242c58b4e0082068c059215d020616280d1039a06140c38e950fca020406888a71c3a0b140e68e2703be18d4299852109060e141b9852f04fa2e24715803b1c0e19d42ea84ce8fcb0b1406881cd030a061c70c8081181a034416281cd1c4e229c2fe821d1c0a0e140c28373030e008401e827d182a410401e87e500fe2e4260ac42f0d2a1f945cc4c0d83be03442998521058a07347138483114e30340408e05070a06141b981871e6e11ac010803d007609f47648e7504ba3052702c0d1114e077c70e8e05181a387a702c0d11c3a0b140e68185030e3a540e68e271c2a10bc0c28187004200ec7028e0906e60e0418f831100fe2eda70ec2c51c3a0342453c2c501a2229c70ec1cd030a061c70cc07d004138369eb93a1100d229e068838506f6229a701c5e5256d2e2670c825d01291f967828e1481a33a941b983851d3a09f473782c50102077c1bd82b11c06034472887e512ce00bc12e8b8927ae201c40587dd242a383482794769c1b175c01f8e2b0106105423194631c4e25ec3528e58971339241488eee92cf3ad41488e348fcb18d41b985210b9a1a8c2f8904481a30204701837b070a0ac41b98e9d04fa077c29981810a5214845c485a70b5a16c44b388ef04ba026475a8e3500b2125406887e5102e43ac75a929f1d912e2673780811c060dec1c282b106e63a7413e82c503be14cc0c28521030e389c2418e0d004238745c4825d1d7a10bc7644b8980fa2e2270ec5330a523872713c185030e00fc0104e0d86f60e1415882c5030a061c70680209c3b4bac24a4e0d80fe01f45d24e03870a0dcc74e827d1cde0b1404081df0a6606142948521030e383470184951c3a008401f84831c2a3d2497590fd1c3d38760ef85290a660b14737837b070a0ac474e80811c1a380c14884950c6a389c1b9827d0a42169c4a4808324ba263c70e8e1f21d71a8c822c6730d421bc47b1c7910ee138760c0818308724e2470e83e509fa06fa7a4c5330a42120c70a92eb085e387a794c69505653c1612e8ebc9d3b0b140c281871d393a9607c82c49cdf0b140c281871cde3a760e58e95807a0082737cee71c320b14040838506e60dec13e809504ba03e41588e4305222e2403e945e9c5706140c389470041389e0ef8635058a14cc1c283730a421684987868d007e00f4241827d0ce9381e3528f68989f038c0834683846e18b21fdc5cd0c6a1a8c6278672858b0b1434183fb1bd6381c0c38185039a00840248e7502ca3a749ea81731ed9381e04082c507f637ac3418f37030e06140e680210046387c7a98e071d92011c7af4e07886241121fdc187030a1a0c0e6802103be0e141b983810a5e17341fd86350d4649ec606822704fa19d4339926b081223243878c138dc61b52606c5cd0c6a49ec35186030a6614841c0852f23ce41d438884830daa1b8c33848a7a64643ac15b43fb87f6229c606873f1406379c6f1842d1bbd30361fd88a71bfe3d242188f689407280c79984311e9d280e21a843b1e59229e4538683020e18ac87548a78a6614841fd848303be229c6e18de31bbe11ac4118d7c914f14a429984950d06229c11390ea914f020434188c907f60e141b9827d114e4ad4a308a031e5205dc7994a0382ee3b12453c5290a6612544538a0302d6381a501c25d2925229e063818306f60e0458680e3050e0d34394870318ae22962af93b287f7077c0c381850d06073401080810a660e141b9852907024874222804904fa12541fd88a7110a0c7c5018c0d04ba2292606c18114e6308c09281771ce5280e0b88e04910b180c44280e323fd229e04081df0d060dcc1c28187030a487413e83fb0a5214cc24a8187030a07340108049114e39bca3d92b502ca3a52453c187030a073401080490876038c1439481110b0dec1c0922d256a0d321fdc187030a07340108049243a0fec6e18c0d04ba372c1b98381063e0c4461588238d5e37fa341c081070a06141bd81871ec61a0c6e18dd7110a51f41598df3052617b4501921d1ba600bc12e82c1104a208c40688a725aa499a501cdd71bc6370c299837b0a420e042418ddf085a11ac6f3922d256a37ec1a98dcf067a3232442d47d0d06375c6e18f6301020e140c2837306f6061c1598df30526221490e844504fa374c12e8c12910b378c6e185330a42120c6ef846b174e329c3148cb4908f05cc775468381023d8c2fa81df0b9a14cc1c283730a421a0c7068055108e22142418ea51c2a01dc3e987d123d2211496f8e270c6a1a8c33a867104fa072c96e85b50dc638aa442c8470d06383402a8081030a061c90e947d1406389c03b927925bd211e3418e191ec610c421d8e151c3a12ec95a94788d073d8c2fa8f050d06211c773843b1dd612ec95a8e6502ca3a22423cf0508563d8c2fa868328fa10a44428f5b08763dd425d92b5108d221602a8373070a061c0c2921d04fa0094040818106f6060c33e82930bda4b7c159881110262034413888508764c6416083e504ba06fc27e8ec4910b061c0c2921d0302025412e81d914d6517c09280491cdd1a0e215808103be14cc290848324024e14a20805505264b7c4088813101a209c34188850862444404a4885a7863af2341c05525be204c45485ed0526) (q (ReplayFast.packedGroup 6 0x521a013c00f0102000406685330a5217d442380270892521c2c9402780aa17d40218041008a008c00780cd1406100c0138e6100ee20143e987d104aa47a442293bf25be118c9758e7c804f011450180550086008c06680770fa61f448f4884525be1e0c01384011d8a3dd4231880504aa4baa3c1c043019a162c2e582091da20a24060c0130b9a0dcc29086350d4616d435087830ce203043394847819a0004423884b10f314bc290800f0102214602280410991212e2fa800f0a6614a42249487110a1252423c001001e020402091e08b2703d424a44039cd605cca468f32800301cc0668def000210ac9858969000237bc066842b26163cdc2188f52800300044238eef00aa37bc78a84031e6e00ac0668181030e212c007806b0b26392403b8ec90fa61f4413d91e9108a0314974846326d5212e0008def030a061c4258ec90396010c010484b9bde211c0008eef1e2a01542018f37005601dc3e991e92789211e0008def1ca201047af459388063cdc2e5802b0302061c03b88050fa609548f493c90189100e0668181030e011423f80c504aa09ec76484031ca23bba201c02900aa01dc3e987d1101a211493392df0b163e2443c84931c9100066f78073019a06040c380010806008c01580291cf2212a201c0011bde100c2c988831ca2011479645939bde100c2c98e51008a010402188468b2700044288185030e164c90e80951eb63c3477385bf0f852146027807100d63c344288ee691073b9c02a8f0d09262146721947111051f0e02a88ae8b2701cc7ad85e51dce015470444038b7a000487185bd21ea01dc2018493268e3d6a201c0511c8500066f780010b26011402080430f86100c24988470b7a43d49a3945a908f3af473585bf1e7e17943048895101a4982201c0450086010406684031d7a39ac71f85bf00a201dc3e992c9101a226c0ee8609062e179c2f28f431e8a211c79f44038806060c42891e90fb2225403b927100a2014c2f38e311caa0d1c95948478c6a1b2c2ea927a8f8737bc2c98041001e000470c807700aa014c7328e890f86211a70ccdef0b26010c022801300024b2444d8e351c32015470f4e19a592226c3e991e9019a3b8c70c86350bf64b749388efb0bce175477f86cb0b6938d675e8eb50b7a21de2f486088b2700046f780cd030a061c728887708c611fc2c98e5900ee1f4c3e891e9108a3a749328ebd1dc6072c441802100d638d272cc185030e013c02a802103963ad22c9cdef000221dc7288e6f019a11fc23187d3259247a444d92650b263b8a43bce51000237bc0c08187018a095472c887710164b24737c07700aa014407a8e369cb303340c38181018a09ec12a8e511d723ad402a85e9171201dc76887d12592211444d888324e23a82000cdef00e603340c081870002008c01580291cea394472c847f018a095413d8eb5171239bc8218ea1892638d272cce591d79212e062827b10953a76231847f1e1a49947844e758302061c73a4e9584aa031273cc47f1e5939be0c081871e7e39bc7684e358302061c71f8e6f1c6939d6011802b00523c2475c8e6f88fe09ec0624e59847e1aaa3c1ce4d0f0648f2726c52906f60e0429786d50ed21e2a3c1c6350f061a943504e238bda4b7c104829d1c7538667778ef7268e3b8a6f7c073010201ac08346ab80861aaa6dfc5330a521252085c04b0215303639483528d57176413d81f6858b03cc07d8080853706140c382c482f703fc040410b84ea503a051c0a30fba1f52066cf570216033407f8e22821703347118e19008a042c7268c0d1d9a36fc0bd8def005201447288ef30d5601dc3e987d1053620344228f85277a4a047cc87311f3939460c28187039a01c40104e2b8082031270ccc0d1d9a3cec2e580370a4214cc240810b1c9a03347118e191bde10c402893a69c330e141b98181030e00e4080827f018920162e58037100a499a606c0cd1c4606140c381cb008600840378065181a37ba355cdef086210ec7288f3b1ee23a8425d81651cf1077e02194728217033407a8e22819b042c6f780cd1c9a025c0ef80671819077e07e81de8217033472680971c31033604b80cd1bde019408281de819b025c066810b00e20202085c0c70a6614a424a80cd004a025c08586ab044608ac3068ecd1f0a1f4c8f4880d27724ef49308f3b1f32131473c46ab91b601b460640cd9de601440448097028a3e54085860d24f20332085c5330a421214215843d086210ec7c28f3b1ee217449b4800f0a024972066c08900a23bcc0a28f951c563a840e280250a66148404b848506f60e0430687d30fa247a440680cd05223c642fd833326aa4abc2cb8f850f721aac0858e7906923964766823120ea2f242358f3a9cb314cc2908097090a4ee49de8f3b209201249b44e2b9de600940288e510c1a1f4c3e891e91cb221149aa832b1c5539662c585e90bde3e147ce880f088a480c79d4e51887a10ec7c292b51ee138ae0c2818300de05620a2c29d0bda421a066c1c5265e21141048205019a165c0a287b49c3f10f42f492949c3b157c0d04e1980be03ec0ef4e15808e51ca704c96926823cb2703cf0d1eb64b7c7734e058a820e843b24dc380e24c8a60ac43d0b7e4f3a420c81f108130360b58ea09047375c6ed838506f637cc15982931046324a3f2c0810fca03746e34b898526) (ReplayFast.packedGroup 6 0xb949dd4ee787564f72019c0331f3d3b8e03390149dbf01549e54ed1805e4ee2766c05925d112961fc84a485f3072417c47cd83921f323dfc1c90f7d11561fb84549d930e747374e438abe390a71bc3c71c6d3b162b193129d7b158c6ef48a7875e229a428c3a110a1212e2b6884a9d7315149724ea58aa65022750c5f520e93a7621a92ec9d2b018494c4e1f8ade387a299c5d90a653a4602592ca9d1b154ca164e7d8466435a228c45124ad232603888c89cf3012c7ea4e75879a46bc46c855f1c86067c381813909dd39be29f94549cd7485c985827c9cd31aac2ec81f91cb304c40cc4e5585f64a42724c55f119a235c8d788d90f960684a0982952441390e1e6877c9c7f0e842a087ef2366063c9ec88889c77083c94d4e378ab646720c5c481091214ac04b84cf023a062a71ac7110e36197a718c56507b61e2a711c55f235e23640cf83370ef9387e1ee80f1035138662ab857a9c2304cc704c6f90995381e9818482811b0bf40464e0384261a3c8ea47d385ca189c3e94dfb827e16026fbc5550a7615ea6f9c6930f32130a6f7c1552159377e2a285889bb7490c0cf4dd791b21dfc3bd8515067220ca6e9c4950a3a16226e3c55d0282067a6dfc57b140748dc3be496987ae445a4b3c57107c21e2a453c6f30edd221634884c2811b0acc15b808d27a5220e1d59301064121e61d581e126024f72428c5410321212e34d87130f0d211e0c887f711ae1d92411c4fd0b11205e34b85b48f9f1f3c0d0480587be1a4c3c447e58e264c123ebc3e10ae2130c3c5868b26091f4e05b83b103c24704120837f00f201f418f812925051a0e1f092f08a67010c13d81fa88ef11dc23d85348a5f1754361440380c608b422743ffa14a159c226925707f7152425393348413152422b92f88183018490f4027a5a60822011c3330fc500060668533070a0614294837b030e000401183fb0fca376c6f384031b8e378c297930d1bbe10b43418dd705620a440608027131e0ffc010402788061a0c29780cd030a061c060802703961f4a013c00107f614bc06684030d06376c6e38dd70522030420d837b070a0ac411b80268fa7106c01040c18a6614a406084948d07008c43c8e508a5f008c00083fb1bce378c6f584391bb6100c6e387e5019a06040c3852f1ca2375c14890fd253e377c409847f104e031412a82c08a5f1f94290852f10a1100e00083fb0d050b1602f82c48047008c1fdc06502f50c5e05d8670804700041fd842b0886377c2248deb080639443f280411b96008c7018df2804700043f283fb0806394405a818500e207349fa80cd0856110c6ef84491bd616f401180411b96010c6e983171bee175431a92190ce9100e2218ddf089237ac2de8ddb0856375c2f490fd24e2371c4498845092601ac6eb85e90856376c0c281831be622bc149805b040e105c6e7832b02c50fee00087e5019a0dec1c084031bd64ad46e787d31ba6211c13d8dd707f60d2419988228fa700043f280f5000203342018deb1bb61f9429985291b8e1f4c1fd84948fa74ad46e78057019a4c2c6ef80370b96095405992671ca2200c6eb884525d24b7c2f78df31bf6229c916440380021f94066930b12d200043f280cd0fa637ac07a85330a521f5c20184948faf371c6ed8533070a0614294837b030e39446eb82b10522263c01088a709291f4e00080cd0fca4c2c6ef8ddb0fa639446eb80f521fa371a3e9c5bd001e1f4c44a93470c1237cc2f3925d09be37ea3e9d1e90b7a008c9844317a5ba0c5c9c7468381ea1f92027c0ff046d009e0c2818712920082000c0270002033429983850a520dec728804f010201ac15883ff902e1252027c0f5009e10ac066930b004e394400085f5070a14a41bd82b11b7e18d435188170d42280c39f922d0f15013e6f780f5004e3944027805500a238da027c37b004e39441c282b10fae061c0c2804f0042072c6f78001019a4c3442586a307fe38fc77182911106263a1ffc1cb0002033498680271ca21f5c01580770fa61f448f4884507fe1a0c23193bf0802259c7fd4683804e394400080cd03960dec1c282b10bea1f5c2e680730302061c06282550d0620144b388838c5625221ffc181030e3ad444288831009013e6f78001019a4c340138e510fae0e140c0837b030e013c037806b0562205c425827b018a118c703802b07fd381e0b58e90902f00642fa85cd0c6a1a8c35088170b69212e704884b1e5a381c01594709c1306040c38ed11e7e00a4402807704aa1f4c06291e92781212e0c08187109609540628463110a4b7c86f8812910b3ad47718029265a4efa425cb891d6a20147714847844e1aaa40bc52906f60e04297870d0f161ce436a47d78fae205c788843b1e19205e3eb842b108e01ac71d80271ca23b7c02a8001019a229c78e8e23053a204c95c881726be384240bd30d28ca3c223ebc84700d638ec0138e511dbe015400080cd10963c4422488a71e3a4eac7118e11102e39d43eb484b908e01bc4424847804e394400080cd030a061c04080211cea4c347849465108e3c44425888582da3a32441c4631d29212e78481cb1d72172c040939122c239a2423cedf06f60e0491692b508923c8c1a98e8d067a271a060c5f5001e02041c2837b0182124c1584027801e0204020802728fd1e0e07a80808b27038c15844038be2))) (q (ReplayFast.packedGroup 6 0x530c3bf55078ab61dfa34cc6990d3a16d2a56c4a709fe152420384c684872364a568751078a05fc8d788d91c3a53f4063883304860adaa82c15102960082a81c06d0561540615a943f04320082a7fc549299d53f61e3855f1c860cec0cf50498eae4122a7dc04100860c92a7cc2b7056217f410f4f63875e1bcc7b154f789da1a0aa7ac6f30f223a32a79c4a7099e132c27f930aa9e312bc29a47f58fea53be1c883e8a9db1bfc91c54eb8396074419053db892a11749ed542d87b250b2a74c6f92471464ea739193063d44fe2af83cd235e236489f540d87b65032a73c31f0bba0c8aa72c3d90695538e22e8494a9c301bc0af54bb88ae125434394ba9f2b0bec7ca4f45826648e419282ff1e89537e3ff836aa9bb0c842ec919ca7234e443a154db8472090403191fea9b3153c3318774a9af237c3ff8dc6a9ab1d4c10452f18796208497854d3812e190491354d18c824e4a9fdc3c107d1080610081ff27f5533e28091b4a99b15ac0d454cb8e2e0d32a64c6250e9547b631391eca36f46dc1f4542385f6508aa63c6f70dce3ccaa62c56f2625530e3e488dea9830f543d083f2a97f189c36054998fee5262a5ec3c907962e02a5bc3d5296d52ee24a868d0b6a197c2ed8480a97314b428f84c8a96f1e8496a4ddb8aba376aa5ac247058e09faa59c15102964a0a451c8a3112d51c61d581ed28e152c63cb9456a95f157c1e682fb06965274996c70302724cb2a56c67d282552ae1d091b8a9531b5c19054a78c221d22a52c4ad0e1e1b9c8f054a3a7f2528687e85b4a93f1a7c15d51ad879a157c8d69412a61f0e84987549d85f60d2286bc3a121ad51fe04b947ea93746bc9f7484787421504423549991ae1d9aa4bc8cd11b238daa4ac0d52691524e37c8320a92318542da548f8fde2142a46c60100d20872a43c56d1096205c3c641478aba0f3471b81472359520618c838aa8ff1f24428547d8efa38fc46e412f875607b4097831ea8f705ac7fc547985f651de38b834aa8e71ce411e53c5a78a01840af5471807209f2a37c7030f015196a09946191be1ffc9f7545f83de220aa2dc063043d4a3e120823900c64a3aa2cc71712cd51561668247277551061ee91ba9e33198478c53bb87ba4eeaa16c71d284705541a652af8756078417d92aea00b1534802540f8d2203b2a04c56707b61ca49e053ef8abe49529f4c53d08de1d929eec501094e38429ecc55125c94f561f0879925a94eae17d9303237a1d5c9d553d387ae091c1d581e1041e09fc8ea86a30471435e8dc8889023a435a9e7c54927d14f2e2a491b4a7930d645e6527fa4fe1b7a446c57107c222329e2c2fd02220c7a9e1c3950ec54f06348878ea77f1bcc3d18e8ca7771a548fc53b98e06390a9d9c6650f46229a9a6c67d26994eae17d91bd07ae1d647a453a78ace23229d2c6f906494e8637c8322a73717e439653918e0619f43c0538f87563cfc18f41618f221c5c0b08770a71b1bdc0f48324a713199c14047d789861a143eb5385a8460e4440e932aa45b1094010488d911a48b480a536d8ed20c9296ac69125a94dae2b69312a6d3198c3b9534d818e4c4a9a0c62b0e9502361bb837f01194cb672191ada35a067a89fce43227e067a992c56f0d2a4c9235cc6270d714cae41f83e8a64b03c4989531983a243d2904d41324123872987d1b30fde15044288765012e19049cf530d8a324fba427c69f109d4c163ac824b07154c0e1d581ef0dee0c82980c67d018e49ca978cdd7053d4bb633e86baa5d71c5c90a50df8186437a974c6e706454b760f786f706494b562b6878c81db1e6491740d581da03528d8d1b1033d4b4e31382df03c208e2965c5410ec94af6077934ca56f061417e91baa56b15041d0818f23a62222957c133063d4aae14286b304f94a5671f87faa3cb01b410e464fa3ca193a094c129025e0082948c3db05f618943cc9117245e1c5c875868524f60d2a93cd1c307d141062a49040a4af101c2445243864a3a442665239875a4a4291bc3ab06fe0c6413e488da51a22340348682a45b206c446806d0351487e04b8850a4331be477352158ada1e2a901c37f06e20e14856520186fe0dc419051fb9a7605045a451e185fe1b528cec3210646011c0fb516192ea16d2512ca250b69445e17f86e72475444629e854115a5213e1ef9015048e03c470f91fb109e0aea87ec45d0c7d43d617e8020a1d71bdc3a150e38a92101c7bacf75098d437e2a88198a1af1b5c1934ffb8e4e3fea857c549090142b68e5938d0715421e02191eca0eb18943cc86bea0930bfc1c5504588161c042f050438036057a820c407090140562b883e10f1d401609981989ff71c842da4fd58952131a7cfc79923e13e7638b88189f33030c9c94f9587b20e2a7c4c04325553e160a3855d033d3dd629584809ee307a41204f5f85be21e27adc24723513d5e74881f7007a114a72ac3ad1ca93d262da8f3b04360d2a7a2c1e90b693d0e17d8ee69e7f0dfc1424f3b8e221c6c2da4f338d0e1a342da4f2d85f64012791c1e104813c762b384949e330eac16681ef048e09fa344c6890d1e16d278ac751247139a62a68e68828b01640a24f0d8bd222aa784c22727493c1621992bc9cab1be472a4e118a9a3842703c4571c0d380e1668e029dff17944554efb8b763c7a77bc55d28b13bce1cc939a9ddf) (q (ReplayFast.packedGroup 6 0x501c59553fb872a4feab1bc5d90cf158d6438870aac67184430d87390d5e46740e8837f294158c6a038a90a063097c12e9030ac5f05ac862562d8b9e174c190562b83ce01241925629878246dab13c3cf07a20a1a6dfc5571b7e15ec1e583c710fe325471f8a82971b2e345ce8b95028e2bbab12c5571b7d16be2d285aeac470eb498c83230642072c0945621879257f2b0fc1cb039a08f2af6c19110a20e74af656038396580ab0ed2170649586e20a80130b6958667c289e8abd72c2c7648a44a20302d401042fd85fa4402a42c5390a76299a289d5eb15de2bdc2898af0a8671684a42419d8ab250cc0ce5617877e0fa218ed2170639585629c853b0a6e2b5a18ec4c9063a131ab09c12d004158462e884c6ac1f0eac1914e6f98622a9c690839f1cdd5836a038d68ac17057408d560981c206fab03c5b52c0b007c0ac5603839a08dab00c7ef1d9157aeaf58af694fb0e4c1c8839514f91fe63fc819eabff0e4c53355fd8ab250cc0cf53778eaa0bec9bb55fb80ce01a4a4e55f987220e544be4875892e21d2afbc539278557d629c85371ac143d68e590f5071557ce41d857cabe315642be5139852a0a4489c515b853a456a7ccc6671f3146de1ca91b7278557be8a68fe30862451aaf6c4f918a943be27c8caea043408413190ee8a270ef41c8824529de144c92545158792519a289c83d0a26145441955eb95e20afc57754358ab20efca1a508b9fc605c484550b9a1723f8c0b2908aa0870054821520991b246bc12382cb07ae4822aa0c6e52a8157a622b80bb244d55f676491c329dd48fe2a5957c8ee7212c2b687730cae48faaf3c3c1077e2e023b9c7732b0e0db43c555e38792371a953c3a907e507d674881f5254e1222ac6d58d180156ce2a592530ee11a7610d869d05695636af191f105ce06c40db958d1a15569631195b2ab1b2b8c5be8cc306ae0f24ac68d42a5970e843f791b310a24b2c04b95a4ab1b1f7c80c8da90752371c977958cabc7578c68583571a85578e1739019079e0dbc1d483a70362578aaf2c20f0b25473e8e78764abc736dc5718b7d1a16563489f87ecabc30bccada55df8816131aa91c215047d47eea9191faa3af17348eb55dd841e06544b455db8bb207ea129c01b0602094aaecc1d1003e00640ad8352abaf19ac377876eabab0c4487b50df8762437a72cc54d076202f472c55d380da045aae8c3b32915542e1e3950aab9f15ac96c555987ae5562ae6c71d02b556561d483cf2b29572e1d4948aab930a7489155c78ace39d2ae2c1810411570e1808e3aab83055470f55bf8bda17bc3bd533f838a4cfc10355bd872a1d92adcc70f2b7156ee387871927f156e638c865e8d9f17fc36755b7878a0f346a355b5848a0e5c41655b38b421764a6d55b1841219d2ad7c45d0ce956b61da948aa65b0f5c10783cd0abe38ec996834aab23475c31a9590ab571c742808744ab530ecc1c554918c3e5242ad3c5d90ce1568e1ed856d2b461a5c3c7558f8e2a563aad2c6410501568e2b685b51ff61a6c3c746d387aa1e741f943078da612bc183555785920f441d29556a6cb14649b255a1858e083c1eb91d4896312c436a559f87ba03c4a25559da35e2364904558d873256346da559b8cfa1de2a85c55b2a15566633b84eeab2f1bc41055571a372222408e9570aa9f1c0caa755698396073411c548b8a96522a1b4c36905e255a2acac7a707e5564e3d783f2ab231684350558f8a024b62ac6c1252371562e1dd83c11a8d56268d788d91c3a504c063928aab0f1f94928c54f24a150a611c9429047d56162ae8daca51719f415d425984b24a2a928c6690dde1db23b9c54f0ee61dc432b866924a1560e2fa85b4ab03153c33192e4aaff0dbc1a6557d8de21db2abdc793110955e6311823eaaef1e44a2c55758c5608faa0ec3d7041e0b3caba87ff11be390ca0987030cfa5072abac2cf079a157c70e819f018e04e4ab7d56f12d155ce3ce878aaae31b5ca6752eb87b64baaab7c37f1c7548561ed87170f3a4852ab6c695285d55ae3cc9458a9a3025ca685429807a50a2ab4c34b03fa0a7aab3c79d23e1559636b8742a7770dc49dd556384320ac2ab0c33f0561557e2e981f8aabb0c0caadc6e51d8555668d788d9227e0dfc9045557848e474446e87fb241155562e784ccaaa747cc2959258aaa30544a0a554f8dae1d12aa6c40f0bc1552e2a08ef2a3a30e842a087ef23664742904c3cd24113e161e28f84a3a321448e88764aa931fbc0c7536f80964dbaaa3c2d707a20fcaaa2c2991065550e46a87c91de5550637a85b4a93315041d0949910a154fe141827f00864e72a9ec55f033d1b860218041063d1b76370858f0db909961c88264aa7723644345539875e53743ba55378646011c190553583261aac1925533a9ba1dbaa98c55f079a067aa97c3af0dfe152c3ba4e1d879a3872a96c549090e14ac267552b807e12229e4d3c917b554a634a9312854b0a94917552788ae1a7c24a5525849a02bc973551f81e2547aa91c143027e2dd2a90c67d018e0ad2a8fc695056954768f382b4aa3713fc25391f3880e47caa8cc5d50ce550461269410aa2f073c0e682b2a7fb08649fe80670569540695e9500aa2b0eb480295138266464a9d8d413079a157c9d85511863e539c0fb550f8bb219caa86c2130569542e3848780aa13) (ReplayFast.packedGroup 6 0x4f4a724c3932c91375e1d995d697b314e48884ba387325122258c0e928210c1618284b0971b0e14000864106e60a0a40dc3c71bad1bae09c926e80cf019c84245138bca4d9a18ec61923490c66037941484df0f1c644401d803a109400e93b3003a0b9413786a91e460eac352963b0d0e1a3434a867d0f3215cc3d7831d012e02ecb0a8b8d2cae531c08e8883037e07bc13583190306108c2da87571d8641247ca87030772106c28986eb174606343f688d90ef6206a5d1c4f514c1144e2898c0b14d22ffcb3b887f1bed2e3600e82e50f5e15cc18e826f0d4a0b941d5963b27ea04b4b2b481b86b22f4a137c01d04de109605b900484df00742b982e50f5e0c7413780f52cc909be00e857305ca1ebc18e80a901660eac35d86410caa198413d826f000215cc18e80f52ce6109437c9658863b582408340a78b9e517a00ec31d0d4a54bc18e86ad0d52007411f80a71036395407085730f5e06fa053c31d0d521ab400e8f712c3e041c05383ad0326531c79982ff064521d61de8e48814f0c7434a86ad020e0074354824103ce3dc411f961f0d4a15cc05381bf2caa142cb2745138aae44e42bd83c1079621fc651948f1509029e34a92db07460fb47289668803b0c742498513063a1ab40839695003a0eb4053951308364c6200ec31d0ae61e643d786ad020e5a5434a92db012e144c35486a50cfa06fc0c1856f091652148ad8875227213c42298e91259a0074a639659064a41141ba889c90eb0f041e58ba28a271ebc2b9969d0f321ebc18e86ad0d1a1a5435481072d2a370c43a83ad0356029c05c95132c960bc417d82ff263201bc2118bd9171a1cb491284f121fa59d42894875863a1ab434a848b091e041c04b85730f321ebc35281bf290a060c43a915b23720ddc1b6837d2326227485751b98cfa1a348dc86a92692203c91251b989e236fc89c83b92691456e5f08b9d18162ec45348851057e470c91051398aae59742bd4dbf89c259ba43ac31d0d5a1aa434a87990f5e041cb4a80970cfa5a1c062925d003a37bca6385012ce21d1c9a4870306ee0db41dc96591d2221d46df88dd0ef613e45f64dbfa90a1fbc8d995ed14ce297ca038a5490eb521443a8dbf17da2e745d882bf2bdd411600e8187209241147994bd997b22f845e2814715ed1bae5ea84f317b10c7637582d905d61ad435982ed057a1e6407e81032a5e401418e50fdad0213c439a857b069e21f444391af11b21f2c87e8bd729de2e3287ed68d24aa43f4af18d1a9cdf488c407949c863b15cc9b292e5037e0c742859365271615bc24a845f0836114c70886f9081a584c2654e1191d625544a3894f2c8e258a5ebc3c1077a0eec64b431d8ae606fc2b784951b864e2c9b286f906392e3e27c8d5690eb2f845ef8b8f17aa2f5c2ab8874863b587408e812d1c221d1c18e96609c23585427885012aa253849a4837706da0ee47088a7d2496155c2aa8bfe9c235854a1e857b10fa21fc46c87ef2d2246e47378e371ad11bae3d785731c221baca978553075e1da4a75913901ba036407a8129033144e61d7876929d61abc9c58107032659b419185ff05fe1bf287ed255191259ec64746eb837e15bc0708107092a5a6422e801329f61bac3b485f50d7538463d785731c2241640df90718172401282cc56f01c24c4a708c5730f5e4164a9a907103565a6c9c58e10a0e306fc2b780e1092a041c22e96992c6619e282cc6bb0c4e186c39c8611294246741d681bf0ade038498990fc9fcf3f9c2178ff2a0a7447c82990710526416288fd13922b6447ab4fc39f0ec554d62b995350f5e5a76070969b81ea40140df55358e7e041c2b986bb0f5e1ceca7d96992a6a029c11f80712c455a660df856f2626125422f80c4ad2f0e740c856958026531ca7d54c3a986469aa84d50903215a4e1b6834cad2346cc71f8ab92d1f501c53851b9958635dcb2491b89cdf39bc68c5649873a5922b46cb552d172d0471b8b5cad1348845964425a1ea41242128784ad0f005400780c4ac671bdca7d50fd8d761ce4399861b0c224e2c083963323c253ec1b880c521fa00742da56859d9230c2b3ac2bf2ce95a0e29d853714bd5a062ab85590aaa2deab3fc4b9064559f68e99406acf70efc6e3567980da4a62b3bc7ef10a2025c1d5828306fe38fa8d5ce3f10a20dfc8d5567597522ec40a38ba0accb0eac357938b2c7617d430d87330e725992b39c5270a621252b2bc3ab2c76531cb2b5671901e531c3a3566f80de10a2b36c3ad0d66197432887692a6a53ac8f0823f2cd7180c2da54a183a25282b19c6270e661ce48f09632acd3412479956679e3a10a2a50c37f05fe5282b2bc3ab2c76220c19181ef2cad178637b85e0accb4784a5145e183de1782a51c5b50496528aaa8c2fb07b25544a4e561d8a561474b0e84ceacc714ac28e84caacc359644079348acbf0ebc3ba55f3abe6237a501ca030af9593e35d90ed298e1a1c93d964f050d59769f3887cacb7155c434565986ee0db4190565785fe3ccab2ac2871bde2322b29c55707824932b1dc1cb2c7559462a98774ac9f1c443a3564d87823c52b25c5390a6e2fd2b24c3a11895591e1e0957ca00b0eb480242fd89560bf29cac2ff2729591621b91669f2b060c7ca56439c7e21fab20c5570af958fe1c98190ac7b3fb48628165212558ee0e7827eac73))))) (q (q (q (ReplayFast.packedGroup 6 0x17a406041ff8466089411788491c7a21143ab875503fe209c94f93550656394c790c5ff1d1f13b43964e539092211494080f91cad209e112860f112a47a41be8383104e0d2c06085fb0a62149c747849481830e0c1be8225104e0d2c3ac87570a3e14b40e5921b0b6a3b942ee8efd006a399c06084e1098d209e3ac85310712149c28f81cb0bfe1b3c90d85d90bba3b947748ef523de3bf20ffc1ff0106203a161c0f91c7107fe07c8e530466089411788491c7a183c44b882703fe0d6416141ff83fe48ca729c38306fa08941a58233045e212471e88450eb20e1c3ab81cb1e420ac48c79233253e0a4c72985fb243616d472085d923b6393c2348e44a4671d643ab81cb1c720a5477c85fb243616d477285d923b63bd42348ee8a31f020c6454f2187060df4112834b242208cc3ac875703961d1c2ee85b51d1f108495f4e3d908a0df41c18ee10bd24c547478f2106963c9419a928100b238f48c7921189c24afa8c7c03d24223c2c2ef8447092610549128d2b21c207ea790c60f112a47a43ac85310712149c28f81cb0bfe1b3c90d85d90bba3c2c7878f1b23de3c82424c22f0466224c424860f1e2d212644988490c1e463a90dc7590eae072c2ef85b4a3df17041fec46907f9463e1198225045e1d6429883890a4e147c29681cb2276463c7c786cf26b6465e2ee84c6a31f08cc112822f22763ce41fa8ef10eb21d5c1be838303961c0c2f78335069645742da85b70bb217747c38f8d006a1b1473b918f1f16465c8ccc2910926392a8cbcef1066a17bc0328207102a21c438584d324ba03042258e9f02de3dba8c7c2930c624cfa8aecef1066a0e1c1be85fb05663e2c1498c8b083a112c6478f6f09aa05d474f80c11ced44ee7788759070e14c43ab83890a4e0df428f83830396177c22386cf0b6a3e3c1a585fb066a0acc7c58293191544ae3ac8757039644ac2da85e30bf649c49198f40a25717642ee910f0bd247bc77e510f915642a47cd509d80b20a44013501784be405a839c5db23691aa63d795468be317c4354862c9fff15249ae84ce804f17a40134fa986fe55827c0c3bf0ab2493276dc3af0a8e5002737c3d52ae51b4622b921a89cf018499442358856203c39987370e624274273823529ae461a11ac42b28be08cc11a822d101e1b4473791732332443c8ae90d1006e0ccc02d93bd1006211496f8205232e0a4424990729cdf10b4a2e46d1a25610b489d44e7a13a10ac39b873329d6139c7d4913b045a3fe4407816b0da1139ea75909d0e621cdc3998e6f09ce3ffc7b48f811db610ec1198dfe9fff1ccc39b94eb0856203c36883ff28f61ccc39b94eb1f5310ac407816f0da139be8cc918f1f5210ec1ff8ffe89cf1ccc39b94eb0856203c36884e706e60ffc0b7947a8da343248688eb108760ffc7e944e78e6617cc3988f7508564274a7581fd03a6504427383332641139eb1583252cb20c847378415096e0e0436885490b6a116429a84e7290e1cb2990c31303a610ac40794eb213a189c7ba87370e661c0caf990a5046e4c8420a948b08ae3af466c96131f8a22741c0837b0691584e15e856f2c2634446828b3b0a720b7417384f3255219ec67356138ada343cac68d0d1a06465467255f386264274313871d19b150460e9880f03a200640098429082a1c7410483731f523ac41908313282153ae2158f750e6217cc39b873306ea1d5c3ac8f831f563dac2da843b03960734a758e011dba3c1c852880f06261c74759941186662672990c0491f894276399873728224c84024803f1f8b42747fc81751f8942760bb817121394c86a0887310e6e1ccc990945fa8be3fac7fc842d1fe1517ea2f843b086a45aaa2fd1730862461aa08c7330e6e57cc215941128be3fe2a08c42b2be605dc3999410ac1302e424455f388564b02af7c94d129e0d544a555ed84e63a42ac3c0470999535e0b790c8a8bb05bc861541b879a535c7215417a4f2469aa0ad4150e3a1c5c6c454159a4e1c5469751958782156ca0d93fa9eeb188c30d862117d21ccc39b87310c3617443118f75232a45cc5ee941517f61c741ac8bcea82b13cca0b8c00a32b188c2e8861b0e621cdcaf687330e6e1cc42e9861b0b9a188c7ba923f282a561c5ee85b706b22f3c17d930317324654325945cabdb505c27c8c00ab0f186c3119587177d575e3f794aaab97155caf98868ab0f188c30d8f752aa30d6c5ee553586da0dbc40788c9069150563119414a9f714ac28e84c6a98f148c2c454a1874659641f94a038aae280aa24c549098d0876031821ca82305bc4078fd29eeb1ccc39b87310c42174c30d85cd0ba2188ca0894490a923dd2a47c52b215d52160818488a8bf05ac40790d0a8bb443c8cc803728ba4ef2a24c1bd17d2300427c8bf3232a443c8cc864b06262e645df82e11105505e27b8543098e129c5fd54118c461cc42e687332822505630d8c06a8230ea43b753d3827e0f14afe51b58a8613f48da5343a8a619c43ac9342a5df52ac977819ea76f3bcc9778dc6811b0bfc34c808ca6cf1e9ca0b52db8de6597a966c6632371259e3c8923f12ce195cac347738f221dca937c3a90f564da28e1c7a72b9546e63d1923ea34b195c9db51938cd21bec3ba515b8732063a888c0691159068e1e681a2a1fb0f2cb12508582064012822c4cf0996110c9854f71859a) (q (ReplayFast.packedGroup 6 0x162c424c5df1d39162e2c584ed07fa3a8c2ec8f3d1092443a751c02303963a763ac87572cd5162e01182270eb21d5c0e58f870c063a72276c3fd0046089c3ac87570396178c90d858b09da3a747c344ed8046089c1fe85e32436072c2c584ed0eb21d5c2f38e7b1d3b17642da4e7b83e63e6c307889523d23a740b58f731e423a8a2c5c58b09db3ce42f38f4702d63a4c2768e7a8b17162c870c02b08d2440a1fec023044e03043ac8757039637b4301921b0b6a37842db85d91be2183c44a91e907fa3792790c4e31cf53c0625d967e9cf71d5c3aa8601068e1cb2424c89523d22122722cde5087237a22e3cf0f253e4b7c7ae84931c89100690d85fb1f16095402a8b891e2d008e060837d0706008c2008e7b1b9208fc7788f0106963c842e385310a3e09d413990e1090a485a870c4431d4d3c867808f8f066a14c428f8f390b8e0b7c13a82731f0e121c71084711a69171e74b81110b8e1d1c27094e09e0305dc7b787351f253a9e0bb8f6e9d2f05c473b4dc98396372273dc4010182072c6f68dc98ba61f8e3ac87572b05100601180c10c0a08fc20087e31bb2378473d80591b9217a40608de5018251ac07b8dc49cf703042f487570eaa39ec449884525024d546fe832b1e4139ee2de85e90c0d1f8e2008023039639ec77280550fc62304413c43d1e5d1f8e3ab87551e8e209c27685ff101e16dc396842b06561f8a73dc437109237368f49482909316f421b92f2904f1d6429883890a4e147c3678f468c1705dc7bd4401a436178c2ef80c10c0a08fc3ac85310712149c1be851f0eaa0e0c0e584011bb2071436785fb069637f46fa8335109237a473d8dcd0c16352c4e98df10b7218c4413889511161c142108d3c9b9b030416f85c702ea373273dc6050e8d21260608375070612ec6e684b91bf20c8c18a8e7905be3362200c8490182181411f85df0eb214c41c485270a3e072c36784011c7a0bac3054e3d9dea07cc7b98055087e2302200c375070612ec25c83231cf209d420048498182181411f85df00961d64298838906ea149c28f87530eaa0e0c0e586410d9e212425d8443082a12e41918e7905be0b6c1398eb911531ecc3a14849a436149c2ef81cb0a3e1d6429883890d9e16e42f188490a2605dc776484982ee3dfa289d2cf25ed10060b88e7a846311c420040238a2608c401188491ca6144c0118849115238f430748a99126211497b88a89d1f3be43568f069c7b10f4719c16b1d2d37460b58ea28c171d643a9860a909308c40608ded1bb2374496888451126205443883350bd20304303858f0b7a16ec3858de11bf2135425c8de88c1709d4a8744df885e3792011c51304620e0c1be834901821d5c3aa80231bda37646e88dfd0bd24c542ff884524361cb44498de109be497c6f440239152008c2ff8848804701543ac87570eaa072c90d85b50b6e17747198e5300461cb426f860a8047008c756460b8bd20154011860b1d263aa474d8e3d1129394e0b58e9e9c7b47a474e4e338eae1d547198f8f1e721cb421a84df1edd38ce3ab8755087e10dc7a38f351177137c39648a982d63a2a424c16b1d59209e2dc86068a27030411f86190396030411f85d30eb21d5c2da41ff8e123c041998eac818303040ff851326b617fc90d85ec8a27144c060842b0a4e14b4032882709de497407c9672904f144c0ff80c1045e0894032803d070e14c41c1852d039603fc07c92130042042408d84bb104e3d1c7728f0b1c2e39042f39114904f0fd42178e971dd2386c722805b262a0714018808925c5204e04481448a270304215822506fa0e0c030880f0696144c270921124ba59ca289c0c103fe144c2f6c5ed1e6a10bc7a845ed886610e47974513844a0304215880f03fe08bc90d85e30bf617b47768f131efe3ddc19a8293040e204c42288a91126144a2f6c22f044a486c2fd80c1085600f42ef8415101e07fc1198439070e0df4159838306963d947878ee91eba0cd41498c9321c248940fd42c38e6a3daa102c5bb1ec107fe11782331e2e0894778820503fe03e47788e9f06660e0c1be8349070e0ac4b3987590eae147c0e585fb243616d47aa8f390bb24de47c384691919081611982251de2081440992b9058603e4725805901fe4d7c71042c3845e08cc78b82251de207fe14981fe840b08cc1128ef1018210ac4078f8f066a17bc1178f171d9a081c725829309263e2a060c22f044a08cc1be8383109221140608ef11e2e0b0c74f820526b6112c7c7834b22ba36fa102c0c10466212442282251de208bc78b82c31d3e1d5c3aa85ed1c960a4402c8ecd040a4a042f1832b1d1e3e3a2f6c233044a08bc0608f17227621244228ef10eb214c41c485270a3e072c2498f8b0bda0a4c1038595066a1b3c7c745958a3e14b48cb42c380b60ccc96f820503ff46647c540c1909221141178225046638f4307889523d203040ff85e9253e165471982c31d5a1d6429883890a4e147c0e585ff0d9e486c2ec85dd1d263a8c75491ef1d2d0b0e19a82070526124c75341ff81820894745838306fa0d24119822f109238f445d8387104e17fc2fd8f0105663be419b81ff0896322c14a82c2904f394c03287590eae072c2da85dd1dfa209c78083370d8a1c2c26984d50852112c7764e538bce3c04413d35b03ff05bc77640c18c1e22548f481ff0bc6) (ReplayFast.packedGroup 6 0x22cc33e8e9d1e160acc08d8ee481cf37240808481040a1d5c0e5802b03e23e1c2ec88b3116a2e4c9fc8e9d1e2e178c2fd8ef11f160a4c07341f1820200ac0398dc9006a07c422982050b7a49948f4889503e64d1422541f38b7a08140f988771de907ce080820503963a742ee8f9b1df607cc7908dd083e31204102802317c504066e48035004604040f881f71be23784355844b1b8a1794a3541f783ee162a225c03500461d643ab81cb0d5617642da85e30bf651ac71442c38eb21d5c0e58f3d1e821764151c5fb0b6907de032803d004607da0f8c101006a12040118759070e1d5c1be81cb1f0e3ce435585d91166388474e85b51e2e11ac77885fb1f160acc08dc293174d040608081f100ca00f4011811b1e8207dc0e587570eb217ec2ca85b484e70a8cb39411b806a11a4320848100461d643ab851f0a5a072c082811b0bf616d42ee84c700ca147c296844b04634ca426741f7889602120f8c1010c8200d42408205004637b46fa8de10b7211a44138ded0bd2179c6ec8dfd00e2236c5f18bf31092114a080c035040a04046f68de103e237740fb8dc5209e2134430849a83ef19f407b967283e300d40808de108d219f4320848100460af408dc6bb17e5040601a867d0c82120410280230202046c15e86bb03e211a45f941f1857a16e433e838706fa07c407982b71c82370c84e8ee483e30af4320838706ea0a0c70b846f04c2317208dc0350cfa1204102811b0b4217740f881f700ca14c421480fb1e3907de08d85dd0896171a0f8c67d0c82147c2968f0b0d7611a46be844b098d046e080803d006a19f43208481040a008c3ac8757039616d40fb811b04e63c2c35d8469083235f208dc03d004607dc12a85b9006a081408d8e1708de3bfc4519310823700f401181f704aa17942dc8035040a11a498888a1112a22aa080c03d006a18c4320820500463ce42e1846903e23c5c08081f71f1209543278e208203190401a8f3908d207c478b8065007a008c1c383830a5a072c2ee85c70896046c010810127fd07c633e8481040a147c29682bd0d7635f42259197040a12046be82bd0cfa008c1be81cb1d3a3d5c77891d5052632d2013c055004d039e02a93a8806b08140118759070e14c43ab83890a4e0df428f87530eaa072c2408f2f1b923d5445d80351eb2176433888b327f23a743678f0f0bc617ec77482b31eca3d74149934717622e94449841d108a2ea43848206806b22ec12a8f2f1b923d542de83f5040a008c3ac85310712149c28f81cb0c82254c7b080351eba18c42f28eff112a224c45091e90c9a08c470d82730d7625743db86c50db23d945df81ef0d9d00d645d81cb0eae1d642fd85b503e207bc6e48f5512a6095479785bd040a008c3078895112647a41188e1b04e63c3c01a85e91dd249d46e140359ec23cbc8f480351ce2147c29680e70586131a073cf551ec23cbc2de83f50ea63d9436280e723ce3ba40e2888f066a1edc8ed864317a1039e1be838306960d3403880e692a737247aa8f2f040a008c3ac85310eae0e24293851f039617748508e9d0d9e16d473885e31eca3ba42de837d07060d2c19a8513178e44146f2844b1ea122ee7978dc91eaa16f424082050046072c4a98e1b17263d6411891e9112a22ec7b085dd1d3a3c3477448bb9e5e16f423883f50dae2e8445d85c697431d4c5fa4b938eb21d4cb1b49539b923d54011804303ee17747b086ab1eb23cbc2de83f5090208143a985c71176142c5f548bb9ed622ec39a8f6491773bec36285e7112622ec5c989450c861eda45dc6450c96254c3db464f8c9e08c245ac7590ea6569a24dc46f093522ce3ac87530bb209d433c48498e6a1b02118c0310461209e82588aa8c130fc43d9458b8b16171e296851f098d162e01190a12971120601185310a3e120c355848089db0e0c9d040a5814a485a102c42b040a0ff4276411ba58e4ca408d43fd80464b0a102c3fd1b9210ac1028f39242e0294200cdc90396177c74e8ef10046100474840a5804614c428f810b2bda1212004c6df116222d43db87dd00120292102c3fd085610f421f820500460dd41c181cb1e5e177c9b7921b1d3a17ec774858b1e023dda2c5d21b0bc6181c02a921708c6008c7488255112a224c45088452622008c7ac810b0b8d08161fe8f2f00464dbc37c820489db0ff46e480231bda37849b784ed0b761be46fc44ed83960ff46f085df0a4e147c3ac853107121b3c6fe8dc91bda379490d85e300464dbc18484391bd212e44598df883d737d46ec838706fa0acc0f58ddc87fb0ff421784370856008c9618de4841b0714362833d0b3e4c9c10643fd8046372426f8ded08564b0a0f5c293174103063ab87550bfe22ea029d1e728d22322011c0c10046089c0298603243607ac1fe8ded09bf10c47aa43fd886e137a0f5cde1104e3ce2029c1cb00463a740f481eb0bba01c42c584ed00a60ff41138e331eaa3d840738e710c1e476401a458b89da014c79744ed8046072c42440538396008c02985dd1d39014e1fe8023044e072c276858b0c063a7490d85b703d607a473680530c1222548f48ea302d63a4a029cf391d3e00ac234805328d939b603880e71cda218c44d88ab1d2d39b624d846902e239b2073c51f0a5a044401084c7070e14c427092990cee039c9624ea380564dfa2c5c0230396))) (q (ReplayFast.packedGroup 6 0x40401183750a3e0e0c296873d0642163c994844f099d163e39b8fad0eb20e0c296822d063a522478344d582024d6c7c981011f5a1d0c2f384d5097a3a0a26ac0231dba16fc930880d26ad04067c181011e0e135440a858f039a1bac74e481582023c1c26a823502023c1c26a8f830b1f3e4c21c8f6a89ab3e0c26a81cd1d3a16dc407858f0dd7173c3a2458f9f5a008c76e81051e563e4c78f8895101a4f5c71744d582de3aca080c10502023acc02d833306fa0e0c0fe83490eb21d5c26a85ff0b1e08d47ba89c70b69163e0fe8f8300461d647c982390e963c144a692d71e99135675981fd1f06008c293852d1f5a13bc26a88c704721baa080c1051e5604044088815101a21c44078fad0bde0cd43a480231dba231c269870b0b1e230c717c0ff1c5d04064078fad0bde04047668fa50926396a88ac37d07061c0c1a59268a21f129c27e84c68dc30f5c12382fb237a4adc0c38b8d0dc20084afd9562a20b0dfc1b8831e9c1b097470651038be63dd431651018156440287cc0b121f143862ec86c2a153077c040509d80224ac2238d09d08e240b4234902688e311bc2389166a13b45fc81b846b22dd420608e91a6a0b70af4aac504f8f461d0a825c2471eed3e8e17d913e9be30f042ab85391be13e6e9ba887e9f2f037c1ee8f8b848e0b2c15b4f7787ba47e27abd4350cf60a5489c4f478aca1e1a7a0c3cf27693cf682d95c922c53c3e1e882c923a93c3605b827c9e17189c35f48998f2e2262780c3cd1b8d3bfe29c969e9df71ebc31287489df3038c15a4ef58c4a1afa772c7af0d793b7e131825d22a11f163e287649d4b008c04a825f1e1d38ce1c38e329d471cdc3604e97876a3a3e3d1948a9d0305f41b54e7b87464062738c25f203539be1e38f1490ef21dc5d14e6d818e4ec2727d1cf28251e0e07e87829c8302ec9064e3da38606fa719c02304fd38a61e69138831b047404b818c9c3750ec7644e17873a09840c84e0f8a9e19ca6fac171210137c61ca924a9bcb0e8c1f94de18a760e4c7c04ddd87ca06fa6e8c4f5028257f24a9c3df12a537361f082b89b930dc4a604dc5a3c62e8a5f1c3db0e2e55fc80c4bb187924eda5d3c6651d492e863318ea497270ecc332876e97130ecc9e6495d85f622aa4a9c693056d236e08283f29183154405c819891770ed40cc48b5874622ce37c93f0915f0e8c9f848ab8de60ebc19148a385f60f6ca6548a1a2d611c4819489b85f6224e1e7834891231894360488f83c20c9243bd1e30afd21361e5913890930f04b12482787b651e23e1c1390b0107e611981f88db30b248ef46cf87a23a02354c5610b11193e07c90648c9b097481b45e5a4fe4ef22f1c5690a6917761d194c08b8715b473745bd85ba21e22dcc0ff204d081610294aa8b2b59f47644389a3660e24702458b838e0724416449b859a4e7a240c3a30d51112e17d8e3e88030b740f0828087fb1b5c95a43898c8259da161c1752955081e1d087ef23664fa44284205a3a638120fbc6d7023a4ad20f9c755041107c632081eb812e211a0edc10501fe046e816809504ba4532085c6350c720ada080c3350526081a07bc1712131039e12e802f08de076c931946280cf09845c44035a3d650ac2a381be804f012c0118e5126e1008e0118027088e0ff2011c0272436177c01187590a620e24293837d0a3e0e0c0e5803500ce3a7436785fb1bb203061a58dfd066a07aa033c0272436180c03340a5831206fa033c035004e100401a80272436008c74882550bbe012c10287590a620e24293851f03961b3c2fd80a51dc23be488982951c7205ac0b881771d16399c77684e100cd029602a88c11e4a2e247d14035806a009c2ef80230eb214c41c485270a3e072c052810b1be2372474e86cf088638f47c340358c82009c90d80350182106405240c1804e486c6e485fb0d7500d6013921b083208140118be8804f072c0138e9d0b6e039c6e48101006a081406090e11e7103060738101006a08140608dcd1d4503060138603020205ac0bb8e931e6a142c6df402781ce37240808035040a009c06085b901ee3c2c772909d00aa390445784931e8103de01a80e7040a04046e480c11d4647a444a912a804f039c6e48101006a081401380c19e723bc401585c308d20154a36402781ce040401a820500461d643aa85b902363b942f480551e1a009c4498289108a4d54060846f1c2e3e2407b85a11c823b7c7a086a10d5a3d32060c32b1b9204040398481040a008c3aa8be317ee114c0608f470e1214145f7411b840a040407380351d4647a444a8f0d08d212040118bf324e2179474740e79b92040410287590eae072c08d8f3d1f0e00ac0738f970bf616d42ee8f9b03e23bd42f4805500ee4b2444d90a883e3046c0e587570eb2039c7cb85fb0b6a17747cd81011e7a00ac6e48f87040a008c26e8e4f00a201dc964889b1df639ea073c11b00460e1c1be867d01ce3bd46e1926d0236039c77a80231b8619f413940e7823600d40738f3d08d638946e48f870b7a0404015820500aa4eb44578e4f01ee3c6a08dc0e71b92040401a8481040a008c3ab81cb0d56176445988b517264fe474e85fb023611ac7108e291c26383c2de87c28237072c2ec8e9d090222cc6e48101040a3ce41618f0b1dca015444840e78902008c1c3837d0396039c79e82c30bb2) (q (ReplayFast.packedGroup 6 0x2322015c02b03fe073474e85db005218143a3802b03fe073474e85db00460e0c1ba83210bae2324018821f0a4e1d4c3aa852d101e07745db8cf519ee1c741438e1f296a2ccc6118e75119a501c2078cec83bb203c0e68e9d0bb607740b783131d51077601184d080a704449a740318052008c7638dbd0056087c0ff81cd0c0a0dd43a687530eaa0e0c74e88c90bae176c7b983211ef6014c67b8bb719ea1d7c3a3871d0e06203c1438cd11d36387ca5a83c7065a2ccc61182591c8500ae10f81ff039a00a40158f351d3a520c0118ec7006e16fc8f4880d03ba014c2ea8f7326fe3d42015c21f03fe00a411480231d7e073474e860f112a47a4115802b0062375407f8e0a8457008c75f85b7261108a6014821f03fe073430282290c0608ac3a3880f02de3aa2115c7592a8108a636b90390e8e203c0b78e92843f00a42f68101005207fc10f86d700460e0c1ba8321039a18141be87530eaa08ac76380531d3a175c7b9844f04523c4c201825f185a30bc61587470eba564c3d68703184230a41f39624845710e410f86d700460e0c1ba8321039a181474e88c90bae13242278229086e02547ae822b08061d1c615871d0d2a0a1a264c439089e19f40e68e9d0bae087c36b802307060dd419086050452100c21b80950d7608ac615421f843e10e40e68e9d1ec2176c2f6421f9ef617b40e685db1d3907fe01481ff089e00a4302802303fe08f41ba8383043e0c845db84c90626137c6ea44c98c1637e210fc0290c0a008c0ff823d02020df41c1872f06962f1c26487af043d13260148605004607fc11e8be8843f0d645ea41ff805204140ff803f0046181411c92c083ff04040148105043e008c30282390b8e1cbc2f6875517da0df41c18349178e149c29684ef03fe2f9210fc0230c0a08e428f852d09ce087c26444d182de3a1a115c05308721342029c3131ef500a602981050051076619b8e8a80673444615864b19f900a6014810100a61ad401183750a3e0e0c29681d91baa1cfc01991030e720c846fc8313045617dcb08862c845737f41be83830e6e3762019c22b00661ce46fc40339bb2008c6ea87590eae0dd41be83830dae0c4c19080330e6637f2019c703066a0d2c4ce803283b300a4080873f0052014c08085f50e72076411587590eae1ccc3118785118e134c0bb8f7b1efe21ec77644df82ee3b1a0ecc6b51d421ce439f85c680a700a408080530e7e0762268c3131ec108c6b01949083b3040439c851f0a5a58443ab875904621ccc0ec837d07061f8c0e685ad069618b43d795ee8463580c01941d980460dd41c181098e720c82073c02301ce3b4c18a8e6281cf0c4c4674061804608c475d8e1304c63c6a029c02902021d643ab851f0a5a014c39f8061039a17dc11685b509ce174426440618202014c1be838300c21ccc1a5406180c21d643ab80e70212021430c86230366581a084c1b32565039e3ac87570ea61d54073801325661f8c30d81b10f65039e03080850c32189c31187b30b6a06c4b02405382021cfc08087330a4e14b427790a48067186498f40298202008c1ba83830052137c02982390b1e039c18f80ff1cee008c7658f17070e14c41ba85270a3e1d4c3aa852d1c4209f4907825d006630b46178a6d101205d40b38541116e3dbc74f85871e4230a47c785570af621fc8d988890b921342073c58f09be008c029823900c655a478b803b00463b2c0e183870a6203e407f8e4b242638847aa80e701120084017825d1f0e042408881d91d3e200c40380570fba1ed4a3183f508c645dc79c458f89be008c02982392ad23b2c78b83131f1a03e407f8e4b1c423d540738e9d0baa3e1a029c4df00463b2c029858f176e0c4473b803b2581163e02984df00460dd41c18321063e00ec04280630dd5014e26f80231d9601942c7805306224ca473b458f80ca008c1ba838326520c7a029c4df0b1e3ce4029873d26b61cbc2e3473d9de20df41c18f8f0e6f0d2c612405386fa0e0c4648f55085a3dbc270805289bf008c7658375070637b4120873706423e341898bb709be163e78b80231d96100c5c5825f04ba163a39bc023048237b47aa88150e6e3bc439e91151f1d1cde29885271b86500c5f446eb9de244543978f8e8053008c76581051bda00a43758ef100aa1cdc39e8f8f2502204440693bd1f1a3d5440ac43b08623dbc25c8f3889bf137c79c473d901e394a39bc1050dd63bc4011823d06fa0e0c88a8f8f101e3a7c1a493ae8dd737b47298ded1192138475342739da249dc9e8422984524d4c139458f9c424c2c7c344d580aa4132227ce45087a10fc7a8427384e6370a21bcea51eb108c6011843704623b3a21bc25f04ba3892201c023070e0dd413e930b1c650c76352959084630984705421f807e4b1a080c1011c02087c4078230843f135410f8fad0e863e4c0118edd02023804783823d25ee44544088437101a3d3493084c51d05087e0808e01043e05dc7c1421f843e1cdc7d6421f889e100c0118edd020238040148759070614b439e8fab277a200c42292f71e0e07342fb831d043d113e22784d58c060404700816b02ee3acc6df8f82889f0df41c1834b101e0d22201c06f02023804118c16b1d650406032837d0a3e0e0c296810109aa163c22787370e7a0d2c201822d0461163e0118edd06261cf47d5444f89aa) (ReplayFast.packedGroup 6 0xa4c3c043339cce0ccc72f433186ae18fc36183310dc20cd419985ad0b660d640ba899f07a61bac8e585010eaa1cb475646e1839a073c0e8835706b2059c4cf8e8b07a60e2a198c1670d8618fc0e681cf03a2072c1988e8b21460e2c18883b9124223cc0ba90b50a121b8429d89ae86630d5c19886c30c7e2484479835902ea267c8e189b90a821b84375c1cf03a23a6c1c583ed21a11b862808509135637444d7463f839a004c00c801f0306060436181370c7e056437086eb124204fc7448e5d066a05c40ba8eab1b9e4d6c74c46eb803e00640c1863f02b207340e586eb06223a141998eb48dd739941998e5c8dc3007c00c81830c7e056400981810d8604dc1bd81cb11ea26740928e611cba0d6c189816f02d6270c73f8e731b961cec46d463f86f6060c0e68019003e074431f46c383a2072ca4946b583021d4c1da91ca8c7f0d24311d5cd069514761eb82ba87071c4c38686fd2371077e32881df0f1a146429291eb06e218fa0efc36d06f247ac28e863e82171c9428f40e9841e488a034c185030e00843c1944a80830f441d18247008201a41c08b8d063e188c0ef408d856e1b0c158406980d201041e883a307e60234074827b26d903a6a97808d80d20f441c191bb0746472c12380e9235207bc021808c81d301a405d804100d209ec19285d501d20f4433880f5021503a603483d1048e0e8c824838323963c6434480f5249101a61c191bd07a246ec12383a3238209f40f68069263203a4a7c40698746091c13e83d107064e7c2ec904923961a6492480691e1d0106123838307460f440209237171a0e2a311c06b00e20ac2020c3d1048e01048d483a307060784b1d86e101ea479c1584041848e0f4402080f5056217341c18641000246f48f380ff1e4501061e883830c8200048dd83a323960104046438387460e0c01194928c1f08e44a3460b844a516a304c3bd057e55f2111c24f234902c60588223200a3362111c1b706b6347a058c0b1036e347c0d58b4b0372350c05b80b9187634d41c88537044619ea058c0b10372350c29b80b91a6902c615e81b91a8606ac5a58559036e347c1df80b718760afc6498bcf016202e469a8dd11a7a18242be8497082e34aa304c1b71a3e064c4e8887f2366501c1ad8d4919b24e3404688aa8c0b192c2db45ed89ea15ea1bec37d0f1512be257814d09dd179e00d80172c45176e392871f0b69171e27a8df68b7f53dc40c45b7872a4fac1f445ab876a154c09894388b531c5437184d10a3d163e12382b12392438413e45798fde46ccab84527823a575a273c4cb1daa131a111c4f106b6088c5e78cd91a96139c3cd8d4309ea13e469e8d2b0e2a18ac91244e789e21be43a293410e2a139a111c35b19b22f3c27882230df21d143a59341046a34aa111c35b19b22f3c0ba84f1044635243d286f31a86155c27a84f91a7a34ac9ee862b15621d1c8d387032a761fb2111c3c10eee05d40b783e50eb61ecc1118ab129561fb48d781b32a7a2d2a111c77707ca1d6c3d984f1035e2d2c11185271a7914c68d785808a4f4f741ad8cd88a3f15a43c345138a8e4c1a273cd2b09ee34f2111cd4b0f62066c269815d0282347cb3d87fb0ffe1fbc8d988df0f4a390c6a4870306b633649128bcf0c5634ac27b90c51a3e0e540dc8ab110a2088c9f48d3489bf1fbc8d994ab237e1d8a268c69b102d09ce218827284db09b413c838a866f0cdc1999120899342ec19a90b281470224051860c889f1bfca79952e886f0ebc3799532880716a417d85ab0b423d221f3c3251d2254b21bec5f923d618d491e432d8e2e38c2151c63505450966a4591b906de0db491d87890d161bf2115c7ad1e15087e2af821e84531fb4466822390a2381404b86411d71087e1e691af11b238743bf80c70cfa3b120ffc5590ff215e20fcc56d08ba1a5c24a41dd85b20ad20ecc03f00ca111c21482090829040611193708183179c2dd860680bf00f40fc4031866a0762015c0231dae0c4c7d34029805600a439a81008053077402f8029006203f40ff80f90bd2008c24980c1087a02547b285bf0a250306011860504720e0c1be80c083ff3ba421e80f91bb107760148031005618140808023070e0df41c187350e760d2c0ee82390562087c114802307060dd419081ff17660d6c5e24229870e0df4158802307060dd419084f10ea61d5475b8ee11dfa38e41898587176a2f045e18b9f177a0f0414a85392271087e1c3837d0562008c302823907060dd4190834b0f5e2f3c10f8eb71dfa0c4c5df421f80460e0c1ba832103ff008c19a8f251dae3e9c72b831305222e7a0eec5310a4e1d4c3aa81dd0d5a125202fc03100521814011805f26c208f202fc02b020207fc3aa803117da1d4c5f5802b09e20df41c185390aae15ec43e88d900be1c0c1a58bc71c6e14045f2405f8eaa00c45f68557005613c43a98beb0a7215ec43e88d900be0e1c1be90fd0ef24a2c5d2405f805200c401584f10c0a040401187530eaa017c11e8beb17da087c15e822917ce37c41f88bd4845300ac2c38100843f1d5401480310c0a008c02f823d17da1d4c5f5802b09e204041c3837501ea09f45c88061073e190407d81ff8b0e2f9a07dc5390aae1f1202fc029006200ac302810100460dd41c1805f01f608e4994831f176e1cec07341dd8b0e1822018c02b0a02)))) (q (q (ReplayFast.packedGroup 6 0x1514284875c91c70ff40e781cb120214f40d988e511c6245448d88ef10ea501cade88ed0c820b948d4491b839a0d6447a83d7295d238e0e6882711b70d6447a48cf87561b0a461c35b11e51e7e3cf8dde91770af408488ea912b1cfcab448938e7255a243dc1cd03a20f6c1a548238ab24952199c1830665205e70e9521282520560708dee90230f640e681d102aa3032406c5611045201e29c857a8edf04748da4725853a0a5488e46e1894e140494e46db8aae1dfa311cba311dd183e4808ba31349132629c91b6866f00a410443338eaa0f848e541c187be07340e78f2882f7154c45d4109ac0655a401581cd039e072c313817b0e661ce408480310f8a03e419982b0821355a4313802b021227441ac89f0821355a40bd87330c4e18ac39c960302121f7400c80ff010200a401585b10b4e07340e881cb06961cd41b6965907b60ff43d981bf0aa656c43ba4109839a0d3c08489d082f755a43139603005607340e781cb01f205ec0e08031056225a4199d65904bd0706ab486270c5605ec01585b10b4e07340e881c10ce619d42a7877110e60db412f834b0e3a54d20e0d5692c06070428090a484bf0ccc12f41c1aad2580c313862b02f603fc0158745038208d44b741c1aad2580c0e0939308a107063a295690c56189c0e881cb09120cdc40688a70e4a1dbc74681c1037e50b4a9a4337a2be43cc8a5915122b210b481c41c18dc20ccc0e0425f933a07061ad89c282f71be401589b506b627c2018c99512f60afc4f8402b806200ac1b686c282130cdc26440318062251c018802b07aa258c018802b07a225240bd803100560f4c48c8109129505ee018802b079e2532018c02b079e00c438989d0806307040bd803100560f441dc8713132a0ff40bf897b136a0bcc1cd874f0b6216b42d385b3048a20e446b8eff1449042601583b90211070601583cf07a60704490417b80560f4c0bd892107a60f3c0e0c357124905ee0bd802b07aa26fc1e7835713b105ee015817b07a2097a0bdc17b0ea205fc01583cf077207048e1897d2bc226e20e0d1c313a905ee2af802b0772073446e87fb0342031c1dc877f07da18fa018c02b07a20f3c1ea83d30772470c018897d146e26e449e89d50212265a018c17b00560f441e783d507721d3c018817f0ab207044df898313b226641cd824505e620b43fd9254838300ac1e881c104bf261c1e783d106ae26220e0c17b00621564307853900560f3c1e983b90382006400f825f0efa504c36285eb0cfa19fc31186db02b2201c47188551ba258d2403c1cd100e448c19e90bc900f0734149813f216d18fe33e8f3d052a0a4c82a46238062183c0bd853900560f3c4ce89b51dea268427c93d284bf00c40bd802b079e237c3ff825f27de267212fc8dd0fde00ac1e79461036e2e8c47a40318c1e05ec29c874f00560f441e783d507a60ee40e681cb123624844a08925123a0e7c2ab82f3048a24e431188cd0eca1904018877f11ba56d476c825f1e4d188e46c88330efe3c9c1498f028c1f0fb4015417b87fa00ac1e883cf07aa0f4c1dc8975145624d44e68991135e0426179817f0ea256d43fd93ee80c3526c3f640538a0e4c1a018c67d0d7900ae084817b06ea0fcc3d7802b2ad2257a015c5b10b4e1d4c3398029039a004c0e887390e6618ac1a5894700c2252c4a680e70056014c018410982f60dd40e881cb0c1e04241f9460faad205ec1ba875303a2072c4b081b706420c7c0fb88ea8a4320344bd417b839e07440bd83a907161484000864126cd05ee311817b12f6183c3138625100d183e0e681cb0c1d05ee311863f02f52036517864b1421201e0098019010905ee0e7801903a205ec1c5463f87de188c40380ff039618fc73890230c7f072c131826121ed188e31f96030c4518fe1f981cf03a20fbc31f838a900f00048e58623074e0e8c1c69569100e1b5c31389b5121a55a43138a2f0a82550c3b348098a82550c7024807aad2201c2d885a70c4e19cc4da8013003e072c09b8125213e0c4c84448078c4e2432311c961074e23ac2a083a3129606c40de891912b23bcc2ac87ed235e4954311894c8ff30f4c1d491ca8fbb073400c801f03a2056ca72815e8f8b07340e891068eef25eca038a108ebb158c3ae4623839a006400f81d1079e188c3bb478787760ef44c447818c8216da3bbc1cd03a2224a3afc0290da11d763d685888e6b07340e883d902aa1c741a946eb8c561d1a1fec3fd037206cc0de8735003e00643758125124214243ae815b135605040ba90d08e6b0ff40de81b90f5a1bac09289b487fb06e40de83fd0dd723cc1ad88f887fb06e40de81b3003e004c09b873507fa0d6c4fa89290a8252ac2a187ed235e1bac3cd92b513f21b5c1e694cf276e27a2375c5090eba1bac4f4832d1b8e0f344fc475d8a861aa23a6c5650e7b150c39bc5090b110ff639a899f124226e42a194ab0fda46bcb3d89ab07fa533a39ac5090e4b50c439245138f4a144a392c01f002604dc3d285470de2531c265471f8f4a3af2389c6272ad11baeb0c89c28dc3267419883a906650fae37894ce866b15a4ac74331803e1b0c00c833102b206c4199c35706b2267a198c01f00261b0c09b863f039a073c0e8833106660e2c1dc835706b2267c1e883d307aa261c49089bf027e157c9f7907b0ffe0cd41f588df20fa) (q (ReplayFast.packedGroup 6 0x22624c3c0231e11260e011937c84bf0b9412f428587660a1243dc71710f520362a1880c92fb150c02941df8f26077a4bac6a323ad0fae2a583ea895f15ac25745e78022179a4a0c3cf244524e62a1910e9253153c8c941a38abe068a3ebc3790fad24560588ab0865b1e6c196405f8ba6017a1b4c3a12ae108060e28200831715240c5436386c60da2480c75125e1094e0c2825291eb0eb4a8948f3aa2e5402472c56727b5233e1de938490371d4440d48c39e66528a44cc2d12bc920662d6922c814f173405347f585d2564a3ebc38724051f163cc87d68d9f0c2c36783b5259a0d6c5df813311811e5e1048187030a108c8808021082249aa398c5690bb61e2a367c30b259a14ec53246c387520f541be462386061b521bec79706fa2262293c7532b8913ae2b3952889c71e44a4543fb8f264da21f6c8190d3e088c7fd433787aa1e7415c4331882e0cda185c5392c9614ec53380b9036e40145ef835b17810b160e695d885170ecc48a425f81764e22079c8c30b6216b40e681cf03a2072c15e80f304be0e94b1d827d0c820004185828b0cca0c4435083cf07da0b1407a8317857a18fc83c829122850b161d282bd039e072c4c4892106610a2e1d282bd039e072c13e80b7058a0a2a185c1cf03a21d541ea838a858b0e94361428b85160af41d282c5062d0a2e15e81cf03960e9413e80972c76190442388f307360c5c05d89010a7a1d9446691af074a1ebc1fe90190362242447a882311c9097e46181cf03960af412f963b23520ecc1d883fb057a072c14080972c760ec447c83b313ea21443fb88d7039e46a405d89f111121b5c1fe89ed11f216c42d685a7039a004c00f85b30396253c29386270a0204dc11d84cd0106586a12fc0f31186073c0e582bd04be0a2c1b6827d061603fcb01895e86170af40e781cb04fa025c3208665039e072c15e89211176211c162428b857a190400081cf03a20c44145830a86231d4cad4430b857a072c0e78921062e0eac1ad8348851719040e781cb057a199449088bb00620a2c4cb8991108e381404b88d504fa1f241d5862306910a2e33282bd0396073c490828b058b1c4c4b0428b877a199445d839302fa19040e681cb0e9e381446688d50f921fd4a55834906160c44419828b051e43a435290e684bf1904461825f012e0b144fa8847016e23e2162c66513e1097e32088c3039e072c15e827d07660ec41d589f511f220244cf40f381e6230c0e681cf03960af412f83a512721b3a12fc1cb039e2484acf88f912520b1412f89f4858b20440df425f839a072c96588dd0ff6205c4fc81c113e103ce46182bd127a072c0e789212b3e0f940e680130032007c0e895692c06020c01488cf04be04dc4b487c5253603cc162873102b6138c26684a7050213ac23b8450927b0d6c467894a927303d413e492187623c32461c8c3128d0ace0e681cf05660ac433e8e6c9237387414a9412862f16c42d381cf039609f418b963a805f00bc716926691db0e441c988ec922b1994b1d4285839e072c14249118726505a482c3c1077a2662471c4b30a69204676d83fc8a3b07340e7851c8ff3060c3a987f8850b19bc14247c385ba257a39ac3930a7e063a1a4c349133d183e2aa83a10a720fa4a0b91b72496493441f811d0dae13c427987ef236613344a88851080e4fa44aa452783964b2c43f852703121d6c3fa83fa8a4f171c4f445198a7237421fdc35b06910dd63f7887f0b8d0d2601888bb039a07444d789b906ea0d2443e887f235e23643f791b3234e57dc08e86d70a3226ac2aa967b12420f641fd9477137d0fee0e681d110d21c0c1a5434986ea149c1a486d7256a0fecafb45278026007c09b434986ea14ec1c983490a4e06421a4c3750692149e3f691af0a32171c4d545198e6a129c28094cf0e3a248428c87c309dd0d261ba8393234e0fec1a48e0487f723348d785c713561cd449081670b010d2629d85c7135655c439a854912420d24307437587ca097a1a4c46f2be100c61a484fd069222ec1fe86c306e60dd41d5803112fa20442b085272afa0fec5094527857a04244b0403191760ff436183ab06da0c241a481cb00620ae448289830a4e0af408488e2920b22ec1a483fd0d860db41d5891100630f941fe87ad0f3600c448249118b2a0ff42b081cb0572244429382bd0212377c4aa49119bbe2442408c3bf07820eec49e8a37102227523b7c6d70edd244650b8595130524160e58527146523f615e83e891c7252c4a387f5875623f21a4c74d06911f763cd856526951d363cd874c86930ff436183ab0692238c50f897d0ab60d644b089d50fba1c0c1e081090efa0af43fa48e386920ff436183ab1176072c29382bd021206cc1ac891911c62532018c1cd039e0af42c980308a4f1504b1493fb0dae20fc293832486930ff4361836d039a006400f81d106b20d244ec48fd83a2072c477c32103ee0c7a471c55f078215041c981cd03a252bc471836d0e0651f2471c1cd03a2072c1a7834b02720db40cf831f0ff60474aa443498692236e0d9815a84af05f441e883f10661fbc12b96968fbb07343ee834e91870af4084479f8aca1e7a45dc911121a238c48488db122a22ec27c84f511fa105c48248bb872a073c0e58df101f60af445d86412352230a46dc79911de2394a2c88da91df0f9480048e391c6) (ReplayFast.packedGroup 6 0xe441f494570cfa009441e883f1342208440e82a1053e099421480a304ae37041044235854e0b4407e8105050a0a742d885ad0b4e00642d9842b00520cccb0d84572cce1a842b6842904120dec7b48dff0f1610f411a8f9086670a9c16e80fd02060414142829d0b62169c199948507bf383c90543338b62169c0e58675061a0ccc8bd906321fe40ac2e2826308de00be044802e8667072c2188fd91f6224c42358972861b40cc04a906b22d6463404485cb04c6228401742ef8a9e115c2b188e31d790a9e14e895e850b0fc4081828484af0fa426a87d510c21264a0b853b061a095a142c3330d5a153c22b829d25ca0a144a782d105de0a144a786ad0666153c905810501fa16b42d882a708ae006428e428586661ab42a7920b08ae04142d885ad00320a141ef82a701fa1476b3384452c3d0f7e14282d10d5a0ccc2a792e508ae0a74177c0fd0ea61dac8e5852903061ad42d885ad092a1a843ca81be850b1ab4199854f25ca1dac1428753053a0af42d685a7039a073c2d981d105de251c07183df0722258c1e083e9107a147485695890306246228ec0e307be258c1e083330d5a0a144a38391057a0fa441e88d90b6216b415383dd07ae1474939894d028e255a142c0bb05091ab614e87c30d591ac62a085b68d5b0ccc2d385b1053a19cc0819392876f02e49ec433387e20a743e1829d11da0ccc3568901076e27c2356c1b90f650ede47695f9053a0ccc0d582bd11f20fa441f91b30eee28ba199c8ed020a0a7415e81cb110a2424358803114fa22ec3d9890106660bbc1db887b120a1ab43c38325023a505a484c2dd127a253a442c29d0f8623b414e89090d6200c43d989010d591ac615e894f110a0b44358490991da0a7415e85730f66240450889f111f22434abe897a91db1e44476490181c60f7a476c29d1212240408288ed138e1ad4482894f05de25461eb891d86b22532482c1cd039651ca476c29d1212247415e895113e223b448283e892a325ec508883f0fde3b24486491d857a0b4470849099202073c0e583b3263924062d885a70f8619d247ec1cd177123e61de83bf123922164b688f90142278a358c98b12da27d44f18245073e192c95294068d5b16c42d685a70b6627b48b08a0d13221824484429d85da0b9417582d9057a25244a3894f077a0e4487886ad053a0bac176894f05ca251c16c8949035623ac08186092b022552356c29d05d60bb44a782d912920ef407e82bd12c21ab44a681ab1bde00c445d89570c1e2562356c2eb12c20a7446c86ad110a258c2b782d912920b944a3824505da253c1c880fd057a16c42d389011c6e19f44ab9313082e255433c81b312a2192c4ac849723191ab614e856f05d60bb44a782d912920ef4172894701fa0af4356931312aa1e8c4b0864b0a7a16da14ec2eb05ca251c07e829d11fa20f441f86b12366258c3c98bb312c2501c4aa48fd85d60bb44a782e5128e0e4416c8949077a23f2358c2eb05b225241728947048a0bb44a783bd0ea20e4448c817f106623648d781cd29fa28cc4a6429d85d62464176894f05b225241de82e5128e03f415e81cd0396041408194ef107a46bc46c8bc517aa258c70e80cb053a3f848749133203a098c60a91410d6244f25eac91925aa0f6c4a68f85278e255a5e2cbc5128e16c42d381cb223640f4a09826312c6467c96a8bb306da522c33c4bc58cfa1a44a09896297734504899901d04c611bc4b94935873e501c32592a292633ec41318ffc924b025480d846f2231147622b8ec50a3a3c7449a892512621c24b2d43df839a073c1ef949e976f19f49f34bb5835e00c25d9c69126d528ce46c91af0abe28cc0cf4ba587564dda5c8c5390b6d2ac68d788d92a6228ce9f68e429457129c27e84ee870f550451b438585b20e1214dc89d08260a6a1c2ca330d2a10842b38ab101c60ad48f385010e3a0f5c96c82b713120dc41c28387049e556c856954114552e362a1875c95631a540e68ef881df084407782b494670b4c31390ed0c4e0b4c51985010d2a1c3cab480e3094e4d94a2988e4946f15348fa94ce9467159c519845d280528ce15d85670a024b642118a3305a61a5400f801311e60562519c5010842189caa0874685771a5428083dd1c3e03c420b94550576189c16981092a3e0adc109824f2a82203c3a342bb9c3e105cae080f107ba1a548f382bb06fe073c127880f094e140421095410daa16d4515c61b0e8d1aa635f86350d8103ae3d686a881cb03ac07280212a0a570a512c62705a6287e11f803d0471285e1a1833f07151ef602b80890f791136180941880bf017c73e85d3039642942fa844d0c5a5294461498380e2260a509c5a1082927e610488c893d31be43a249d98a961bc43d191b90cba19443b8874106de184476185b493ab12a436849d1894e51424e6c2cd2391271e1da9650868309dc135834093870044007815e937f00f49cc49b9830a4fd45c649b589ea44e24d7cbc314d230145ff837586ea2e8a4d5c35b15e526960b3818e933f4dbc2444383aa0a387a12cc79107061bc412c46cf86161b3cb4183b5248e1b3c29b830b2d062fcc332835b06b22ee4a8a82fb179126761ad8bb893333b7c80f48f387ae23ca467c2bf119d09b6011826c889f152c2274101804604024cbc183288126563ce8be293130ddc7d4489987ae))) (q (ReplayFast.packedGroup 6 0xd6c7218763004a1102467c895120d230e0d98895127522ee2af88349143288c7b189ac912b15743e892412cf5224e1ac88f68a1b0d6c4e0405380a606cc49d850d1719221617d942c8e63101c39886d721c653ec32081eb24b1219e3b5886709ad220e42d847490f706cc49547f98dae1d9432090e2836b06d40dd88e680a71fe43d287f90a8e014a40ec17f07f20fdc28b8801033d1fe64be87f90f5a28c23fcc79b0ff2157c2ae841714451fe63cd87f903721eb448747f98e9e05fc1fc83f70a820e8441a882f0fda23343fd94ab1de61d8c92a86d70ff2059c408d531033e0efc4fd47f9823a059ca9889c1115e276a3f2c3bf0b36165c46e87fb1c864c5c0cf47e38aca1e6c2c447d58376241a3e8c3f90282135a3e2c3a324f91f0e2b693c08f2f153406084ce81d7140c07546b9a35e236448d422388ae0ed449485ab0302152c3a9853513aa0f7c11184ab00560acca928818859b091c16681d10d7254fa3c3c2df03c24a3a3bbc3a50fe91dcea5286f9046a3d7a009c4210a9a060420b842300524be422e845f00251dae1fb83f9105d1cc62a492b51112047446a947f26c51c4e32b802a8dfb189422946c3876202dc4e646b580d6231a30cd03113310b1e1638968849718640f091a9014e220c12586ad8dce00aa167c3d7059e507a1d4d27903210df61ea83a90a9e0df234cc2fb2c1d1a260ba8fb88ceb0ddc8e6467383662da232fc79b1e8d089611289be870f16ec36f401380260e1a307c013146d039600980e48c1b004c4ec4259802609622edc01313710df6009837c8b8b004c36145b580261cc21f6c01307d90e0e00983828b67004c3cb42a380260a8a268c01309a116c600985da8b53004c2d444038026100a2d6c01321f1169e00991008a53004c4b3452180261f8a28ec0131185135600995b28253004c094449980261dca23dc0132a8111b6009950488d3004cadc4437802656ea1fec0132b450f7e00986988693004ca5d433d80263d12199c01311c90c360098f3285df004ca4342c580265252159c0132579035600980d4854f004c3e2429d80264eaa145c0131ff50a16009923c84e7004c3f24257802638d211ac01327f107460098688839f004c79d41cd8026389a0e5c01328890706009944e8213004c37e40f38026197a060c01323e9028e00993f4809f004c929402b802616d2010c013004100962dd86df250e030200fc64125d900660b481731f8d004e12b81c10146009401581090b62169c0e68013039e006400f81d10396013c0df80f323820a0413e813706da0ecc1a48239046e1c4c07c867104e6224c39987b3046a0d2c341847b299e057a139c0250396575484642358056073c012810901e6470412b8013003e04dc44a8893099903ce01280f30055013e0158025039a072c027823484af00940158109039e072c49041c187fa00ac0e7802502124704079c1cd0396013a051c0250056042412a80f280631c5480a402b806200ac4b193d512bd00ae05180310056253c5da8959061625841e0855704e6095c14e81ab11d5028e015894f0062073c3a9835b12960ebc7ca891c8057072c012802b074a073c13f864100621fe44b08235012e211c0d688ea8063009401880a3129e00ac145895e814700c448c802503a20f940518963038203cc15f82551292257c15983d72bde1e8c21b41c19232028c4b1855f00620a141df8025039a0fa441e91af11b2387440b877f018e252431f87a312bd028e018828512320efc01281cd03820fa441e91af10221e440518959224625342c0833d1f0a459438a89568383009407982bf129207044af4285804a073c0e583910726251c49088ea81470f6c0514031806206e44b08919050a253c1df802512b20c2c139894712be0a9c15f89490382258c4a882b2854f24644b08285129e00c44ac83bf061609cc4a382a70c9625543208559072a0fa441e91af0342031c0128013003202e4083925701090a9e1df8273128e257c01281cd2b7a16dc46682bf235e23644a488170382258a018c285129e00c40df429d8a8209cc4a3859512aa0e548db860f282e492c36b8957023a13c49e5428592c200940e781cb005608d41d2809704fe19040db884711d509ce1ca80250396095407985b707d2190441f963b25960ec44754257928e253c01282bf2b3e252211ac025039e072c98d802a81471f7c38b94590589015674681be80a30dec294878c804b16c42d3829d050a041408180fd054e0b74012805107be19d2028c1cb09120c3450884890396249447e805108de11a48154051a0ee3ff481d917b00b209ca012c235054e0b7417380fd02060414142829d057a16c42d381cb004a19d402a892511fa028c290918d1ffa40ec4f8846d145e41dc028860d0b6e1f441dd83bd2575028e2d38025050a0a7415382dd0b6219d4082854b0eda131425c8fc480ab009414e8a10804b040c9c9829d01fa0a9c22b8463046a0b741738103020a0a1415e85b10b4e07340e586730ea6095c89990331ed202548358ff109aa015401282ef0112028c3e8932f019e49644ee8de11401095e15382dd0b4e16c414e86730ea6040c08282850b5a00649228257085237fc1044257854e0b742d385b1053a19cc3a9864108ae118c11a82d105ce03f414282bd0b5a00644c7896f13ba599c12288cf077a) (q (ReplayFast.packedGroup 6 0x256a239c0070a821d3c0be802507f20fdc19b8a1b036224dc2ae882f0ff6009419b8a1b0f3a4bac23944d5836224da239cf85139d01de0bf83f907ee1d4445d4007804a001c4858795000e009448580770fa10fb61d880b7033101de003802500ee28a40bf890b07da11cc80282c4897b4bac4e743ed804a15742af83ed143511ce04b874f004a001c48583f507f20fdc05c80b7141e1f54294444f8ad6072c0d443ed944e4f1c51642c586b626c203bc025000e242c74b8a26800f01dc00384f5120e13e420b88fe817f50dc78e40af815e02fc010407780ee001c16284f509f213c41da92470de2470c2a683ed089e4c2c97f89fe889f3a5c20b8a1c87db15340c0817b200a04c41f68417135a0d6c4f543ed93fe129c19884c728a610521b2c40706bf53ec24142c5802613d451041b587c20b1203bc00700ee13e427a81ab125a105c49940778a721d3c0bf85590ed61fec03b814982de160203bc1b709f213d4005c9df082e27aa003c1b507da13544498007036e1d4429c88110e3e14e41fc83f70ea2155c809835f0af621fc8d9876306ca58942cd85970b220d6c1ac92fd0dbd001e26a889307da06d40038a21076a201c499800b141606dc46089eb02660d6c4d6400b8ea214dc4084007800e06dc1f6400789aa224c2ab875107da001c4fb800b142a14dc368835b127e26ec1ac888513ad002e0c08330800f135444983ed036a0fac44a85270aae1d441fa83f907ee001c00585370aee21f443f883510b211cc32089c7098a12f47984007823a001c005c44f06b6269a003c537092e155c3a886d10b36002c00380050b2e15ec424888106b21fac38588c50fb21fa403b814902f1225626a88930ea20fb4473889513c9239e3a995c507d9225629b88110e3d224e1f681b5004a004c50d485793624ecc4bb4529906a25dc42b85288413082422b87570052410420e80f2889f04cc227817a900f06ac1f647c787c21ca4a1144d587da06d426a87c7100d21ee510833713ed1f1e3e3801314411f1e01287c710a7214c50d486d82720cd23e3c7c7002606ac4994853a78e289a403c025145a0fb426a8a390f8e201a408c3f907ee05fc2ac9012900f06ac4a147fd8f4e1e444fd44d59d2e56b43c88a3487db009448583ed0a72244c3a98537120606d42d9890687db009448584d50aae1d441fc83f70ffa0fb40d888fa8ffb009448584d50aae1ff440388e687db0fb447344d5804a242c48b881111ce06d4483890f0f8e244c3c992d50d220db40ef810b09a91f1e2ac87c6902306c447d8807836a241c0708def11251ff63a886d08fab009429c853d141d1f1e0bf83f707f21d3c29c882f10fe201a368c3f907ee0fb60bf9012836b0fb40a086d1028604e40da46d183561f1a06ac0d50da11f1e1f681b702860504495892706b6395449145298c9611d206ac4ab01a9135e1da84e287db1f542aa83f909ae1f1c440857b0a7214a41f687fd035624fa3fec7d50a520fb474b81ab127514a61f683f90aaa135c3e38881100e244c29489171c3214dc48192cd121d14a62aa83f909ae1f1c44088071226239c2bd85370a52240a2e2c54b0b890fb61fc855509ae21b4400817f112a067c7c2953106ce214c29b853907da245c47d890312260df62b6837c87db067c1e483ed036e20421f6c1b713ee27144c689e5076a24a41f647d5804a242c0128795004a22543e8c1b713dd1e560d589368e6f019492e471f835624aa0dac8e711ee15bc07090aa835f04e4abf405387f20fdc3a8855b1069009601281bd00a606e447d4053804a06f443d8901004a06f44f5855d02fa06bc4fd805313be13dc0a087d110da20046e383670792214c4c6854113ee1e548f841af8e3e2404012805307f206d44ef89eb11f6156c0d7892b079a050427b88e51b8d06d638f81b5079a1f5438f87371202014c0a0819f0ffa1f1c3e881bb11d51f5638f89010fa91cde480855b0abe241c0d689328e3f06f4012887b02fa240401289eb0ab60fdc1fc87510e3e279429f882f0ff63c0238fc0250a121cdc38f89f68e6f240401289eb0ab605f43a883f907ee1cda480c1bd004a27cc47ec54301d523e622c802a918752ac2a0937290cf05a4a55485387f2219a3b7d1b30fde52ac3b78888888315845154229843e08a2012c025088214242a187e31432151422081b300a6282446184f710a5230e4a1889510a7288c0758a34888306e401281b310a6230c4978903112a11045058a15119f1e9440648c39186214c0dc805311da142444a88cf08821c7c51048c38a8a214c0d9850911f224cc3ae88c291f3014c476485383660094029854310a624bc49684f7126623b601485b290a706e4429802500a600a447684410b66240a476c4f10372214c2b085890f4a03ac518485389e20094029885311d6110438f8a2109ee281a475c90709ee23fa220c55f0a821102472d24109ad238e35e86e303a1214e4fe84f714151cde114854110690096012879b0a8600942b287368fcb105449c4025804a1e943f28025106f150c28487a9260d1f96012945706b626da220c39507ee0fe43a8817f106223543b183c1105e1fec2cd85911b8e0d6c3f292fb0dbd00960d985430a12014c3ae859b07ea0fe41fb8a05146a24ec5188751078205fc2af853d072a2074418883711be2354429816f02d6) (ReplayFast.packedGroup 6 0x140d894b7127500260d88942800b001c029853b0ab201440858005102215ec3a7836710fa21fcafe91af0fde04e41fa89f702823bcc92a8a211376275c3948f40800b00143a7800900a22884194810a801313d40294005821601440298559000e14ec0be83f907ee145c418880111aa002400286d711120b147c289d70e2e1bd437283fc858b001c0be83f707f2014c29d85591062235400480050dae222428b88010216014451082c510da1602162c051000e05f41fb83f900a614ec2ac883111aa002400286d7111221ec0854009800e05f402985590a761dac43f83f707f2145c3fb810b00a2047425e91a70b8e21ea002c00700a614ec2ac83f707f205f428b880100a200141c98399074227dc4dd88af24aa275a002c4f1099a001c0be83f707f2014c29d85591062235402880050c8238140048a15080e4ce450384a709e62882004c00702fa0fdc1fc80530a76156441888d50c8238143b5887f0afa145c3fb810b00a23b2424b897f140e28c4172869120e9001600380530a7615641fb83f902fa145c3fb8191012e13c426696630ed621fc2be883111aa042c0289227000a381450a8ec9092e25fc5038a3105ca1a4422286ba800b001c029853b0ab20fdc1fc817d0a2e1fdc0c8876b10fe15f4028846f142a00144f28009078a272c4578ba3134d002600380530a7615641fb83f902fa145c3fb818f02d22072002c00702fa0fdc1fc80530a76156441888d511121dac43f857d0a2e1fdc0c8846f031e1f2c2ce859b000a165c2c885990012585a085c05100a6156400580070a7605f41fc83f714721d3c1d084bd0a2e20c43b58811023a1fdc46a887f09e2064444487650afa025c9f486d70c824f3c50c405180a61564003853b00a220442bd836706c221fcafe87ef1349014617784a70a9613c438c82c50ad218eca2983730ee21ba4151851f021601421b9c56906da0dcc3c6944d0b6918ee2b484a70a961d4c3b691eb0df60db41b985b50c761e32162c71900160b14177471987ea1c62012c189004a06fa38cc00b0ff90fd60cd8007031200946ee42ef8e3213c402985590016001c29d817d07f20fdc8e182ef0a2e20043fb83f513f659ec51143f58de2152c00380530a761e44271923f06da0e340c7811d099a132c2eb85230f161e3431a827285df001c029853b06ce3744378800b07ea288c3c884e3247e3d2c1b7836d0bae48ec177471980a6156400580070a7615ec43f87ef0a961c645d188a08e33001c029853b10220d9c6e8431589e202fa005c053000e14ec1fc83f70ea205f42ab901309f21c643fb8ef3288621fc2e384f1062a0f341e3800b0fd1201e38e8f408017001c029853b0e321fdc1ae8191012e063c08e800b0aae0fe41fb944310fe15f43a8817d202613c441888d52386554c40388b513764fa44d34807800e014c29d87190fee0d740c883c70aae0fe41fb944310fe15f40be8751106223544eb93e913951fa64ff892d13a227223ecc6f929590c561fc83f700a6001ca2188dd0aae1df4381853b0ea205f480984f9001620c446a87d9062a1b5c44487e92386281a3f4c00b0f5e0fe41fb8053000e510c46e85570efe19f431282ed0d7d1f660298557000e14ec1fc83f7288621fc3a8817d202613e42e38a1d082e281218ac053000e14ec1fc83f70ea205f42ab9013001613c43d787448017014c2ab80070a760fe41fb944310fe1d440be9013062a171c27c800a862b014c2ab80070a760fe41fb875102fa404c38c87f70fa1002618a8e1700111f563d187450e921af4371861102111f460ba91a68f2b014c2aa85571445187630e86c0809f152c027876c8e33001c029853b02fa0fe41fb87510aae145a368c47b0e86186caae802a88eb0c0c6094473800e014c29d83f507ee28e451a854b2372515c9668b890c82270450c89851746028444187f286534f1c51842c5946a48fc28080a58c1a197432880778e321c3c0154053804a01dc4f78473145a1b4451480070a820b145078549072605f4052883d107e014c2bc8a1a814b00942398a2d00ee27bc3688a2906b626c437c80a527f60d6423a82bd139e25dc17d895b057e0ca44c98e3b01ca25a438fc24d08d91b4601282c5141e01dc4f7835b136254bc3318a26858b00941628a2689ab04741f542c5800e00941628a290b2a25dc23ac02500ee27bc1ad89b106b2273c17d921912b50b16003853f004a0fd41fb86d10fe6216c16289770142135423a42c5804a01dc4f793b305891b46003853f004a3bcc7648856814b009403b80a5000d15de25395c689ab19048dc4077804a11cc5168751000e06c449b855f079a01dc50d8141103a15048e18a2880ef001c01280770a8214fc5148a0f0ea616ca03bc007004a06c449b8473145a0f342af875102fa0fe41fb8077106220743f688df027204fc77989cf13624ee47a044bd800e05f41fc83f7118501de0128473145a01dc26a4473804a11cc51491c313de1e442a58f6313620d5425e4529a00e1342142d53708d901463aa878d00a20db414285350c6e47aa0efc68503bd149e070868281ab103c20884d101aa4c4a239c473004a4f545134473804a24dc239855d10a511ce003802508e627bc2a083f707f21d3c0be88350fda52ac1df88cd107a0e849e1876507d21b5c18a8641057a385c4d8897710f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x253e1c9853b01c237bc481820b112513563f784d492075934b298293052a0a1c8284397920e0e5c64d8ca50a6e155c2be887f0fde25cc64d8537194a155c2be887f0fde06ac5428ef3041631e21cbc903120e03840d58def129e25dc55c8aa7158629c454b853707861d442ab8245072e0bcc55f857d0f4621f47b3883292ef02944bb494f81c206ac4bd894f157d25ee0708903120e25dc4a7c7a3129d25de29d8c491abe3b243f78d7510fe5902481c1ab0416240c4bb8abe92071e8c4814977835615cc673887709e219624b9cc111d9225be0d58a8492db3b247798c2092cf5a145534965835658524b1c2bf0c962e424b0c3591229257e1d583bd072649341ac82bd10a635224adc3591505255e1de895692b30e4415f965292af0afca7744d589aa469a4aad68f158125461f080b3015203d422740a58a0202948dc494f914e5294439865d061a4d9237bc70309e21832023d659294a1bdc015404383f6011c021817a85474a5c151494d852644ca429d1b310a50fe617183f88e470e9417d87c5260a4a0c0ab87232769252e01e803b220a51c2429d3df10a5252690b8e6b04fd251e88f9064862f0c5c79e4943a4aa34ba49fc7530a964be22f1c7550bc518869a4814d089e117c310493d96e64f4c69c493b981638fc5344775a38a13143ba444d829e11323a0c6bf0bf61b04354843708f61d0249bc5d512611b661cd8aa085930b2412383a527c61b62344d08b02ee1a22499c5a1270d174e2e9862c822706140894931a3160a02497c6371e3924b60f09201238124ae31f8f14924b513435045cf8e8a1d242e78924924f04e440349258e92105c210862c92470a0c2ec827c923b105c014491b8a7214dc65b4307860e13bc2118116923310fc2198fe483ff13e40ff49178d7e1af4489c61104691c0637b861b0e950b7e16f94be8cd71c04335490f80de4b62486c1ef0a39082ea52952f04161074432490b87820eec5a748e78ad21e44a064659920e0ecc25389052916239c32c420b8a02129c2a583b30de20fac923820b22f1242629c853b1581241e3c88dcc8c3f0b7c30f86ba920b19948dc49039bae2e4c37189018842147247fc577240d23ee6ac8ceb158613e443b48f7a35e2364477ce1d269a504a475c03f2389239e3d990a70a96139a26dc48b09b523160c294f091870a0c140804725051f3e2ac87ce9183055c0a7802089bb078416f91a886a713741a948bb8782388c43e47858a364e8a1a9c2fb06a519b6336865b00551c8e39587230f0922de22d80c09143008ca40426f87820f2c13748958f664414955462182a6072c94192128c2f185c310802a91270d641ad8cdc8cb3573c32c92468cd7103ca2446598cd6196403b40bd895a1b52056c0ad0179178611a851d0c361782445cb8316063dc4595488596b22e9c5ad48838e06566c15a488183c247041408769240121ee34686be90db074435e46cd86b20d6c66a42cd8f460ecc3328b931bae1b8c166434988ae1b341a443a987260ea2435c2150a390e3e09f8d30817b02f401041d787260e3c54e41d583aa075c42b436789560d9a432c66b0cb200aa42dc6f31e8521661cc819081ab1d542b889d501a9115622a87b890af1e2c3dc48558a7215f4435940690a71fbc8d548318c4e1d0a40ec359186d20462e088018dbe1ff645b87948ff31d5c91447e98eae27523e0c3c1077e2dea3dec6c50e1621c43ca4005800a1ef2106c005041908060028200801b001400647b5800a1ed23dcc00510c91ede002888a8b3f00142cf4795800a21523c6c0050f6d1e2e00287c08ed700143dc472986b234f2286c6c10c82095c2864053874a014a38cc02926791bf637386f706191bee203850b0df918ee1ad8bba8b6b0d64647415fa56e46f40af459d8c4e4892020c2c90081166e3d782e31bc9166629d8ade8b2f1fe43b144878f32121a2c7d1c904fa163c181826c8b2318946bc451f9e8259e44a045178c4e1e1c3a4450daaca1d9a27fc3ab03c20bec477401f8a7203ec00f913889e70becb2144c98c4a231a243cec10d221c3442582350a3a186c35b40c38aa619bc10584570186437c262848689870f343a8817f235e2364a7e8832897b2144239d4d11c0911161d182fb1c7e0aea1fcc7af1df6189436092350d7e17e411a43f785f64cb21fac6632a5d0dce2a087ed119a385c7024367825647ca1b0c37120310ca63818f4085df0db489f42bb8ff62374721953102ab1c0c09c8f4080a70b8c028c7af2031002e1e78fa2801314245c640078a92169c2089362800b0144005800514461e5451a800700a614ec0be83f907ee13d4809874f14721e8c23940058016014451a8007000a27ec1c9800900a60aec280899b077a0bbca0b811d07d6055451c42ef800a002c02889fb146a002415d899b08420afc4c289650ee614320aac4a7000e001400589fb0726014c1f484c9107e1b5c2669339143216544c282e52596105c90b405180124f540048051066a055400289f306b2274a028c05300a2155450e4051800e0bbc028874f00a614ec0be83f907ee404c27a8a1c85df00242b8875503061e442a595770986373424584930a6a1a0c162c4ab29c10146004800513ee0d644eb94590f3228c2012c7ed10fa233442893e90af900260038025000b001400580510011042e27f873080a3) (q (ReplayFast.packedGroup 6 0x16a448380548b1b14ec1c98f5682930d6c54d40318062125c4b784170b1a26444cc898f13261dcc5908caf0026052454347739326108429b849713420c5400987ef134a0d6c0ba91a714e62a643b98a5c9343108424b8b670fce2c341ad8b330ee62be24c9c5010a6e125c70c887d10fe004c2bb8b67040e291a4c7d3c7131e14dc24b856709a62da46c98359282a140400992d9159e04e44c9499992de16340188417014a264629b8497131a2d944c88d8f1332364418a820700262b2a4ccc4970a6e0cd400981391596264e0a495fc932326446c883150fde0fac009811d234e2b2a4c8c8e71321163620b803112de264c9ea80a513320f049ea89990a6e125c0708def0b1a26840d589a5195e165454349a58c121f9c56649a1892e0d64619458d81c237bc2ab81830052159c17281ab0b1a19f489c877f11ba0d640ba87ef234e2aa24cdc35b06b233424ccc49701c237bc1ac8d2e9327105c018849712de03846f7899186b234aa4c7c3bd07820efc596498d877a0efc5944149840e1fec0a4498b872a0e4c56b4985877a0f0465c497f872a37c415e801e92df25bcafa841712fe261464d8b531a9e0f2427c8d5f278e358c05fd0fd2272519cafe87030cfa031c09c80be930b25fc018841712de57d424b8d571aaa2d449e38d59062a081c0098ab6862b156446e87fb10fe390ca0995311c3a15ec381867d0272031c18a497f882e25bc4bf8c9b1a9e038427c8def1abe346419c83c31ac657d46b080e10aae15ec89c887f0cfa1fbc8d9936506d206ac55c497f8062105c4b784971aaa0ce46ac8c99092e355c4bf81ab156d25fe24b8d5506723564014855701c215ac0c18595040e310446e82e50efe19f42c6497b96b64f4c6904973824a4bba4b7c0a50062357c42bc497082e3552377cec9189916a637785a88f7b190c32387bc813b222436288511c0a027404d86430c8e215a4b1c3ab0fde469c1ac811d10a622cc5a6495f95da29a453f8ab5154a4f0c0f082fb075652a24acc167234d25465348a7f10b62ad205fc501017d00c60188573129f004c0df492b884a06fa226c44d0b59247600996148c43031c3104903872a21fc8d995bd0ec60d6c1ac86410dae2cbc7af8af48fcf0ef44b146dd89f21a5e20b8b648c431f9c14387248c1f3484a038c3089ab041c05b81be872f29147798b30852f1404143914d20ca0a44896420b8dae183a018c297041603846f783970d2e240c01884d50b2a06ac4ad4031852e03846f783970416246c018862105ca15ac0c18359192e593433e891d082e1632310c359192500c60708def03560ce436e8031151e1884481c359191918862ca84d586b2303a018c0e106720f844a8862100620d6c26a8c828dbb37bc34bc35919290e5e14b83970d2e1b740d580e11bde0e5429c89031256251e1ac8ab4925724ac4ab8609108620ec20b857f09f23602495c359187d1b7634b8397052e03846f7820b0356585453e890318ea369c3048aec8d2f0e5c0708def052e082c0d583390d2e1b74421883b0afe13e420b8acb18a616546be46dd92ae25da34bc1ab01c237bc34b895706b230f234bc83f10861fbc41d857f09f2105c5668d7f1d92315219cc3e101c20ce21cbc29701c237bc105856b0306259436e892b072a1a5c17289030842140414385cf082e00a42c686870d4a11ec059839711251a5e4b280e11bde251c2ab857d10fe25844af8696928f0d646a5492b8dba082c4b2829701c237bc2b5818312560b942108501050e173c20b80290b1a19f434386a52c9a11ec059835b072e3452495c20b052e03846f788b986b235221cbc4210ee64b0400e40b381660e5c140458d8a0210842538f1d26ca117423d84c72cc616348bb86ba8fcf41a48a98291050e44c236ec29701c237bc1f089510c424f1c01884d50d2f0d6c1ac8cd88cb30d6c6884327864e190479f44d58a025294a23841309a10e5e90b9586852f082cafa8297194603846f78c89072e32942ab8e6f0afa19f443f87ef236625bc9b28368872f03841f08ca1067353dc3e142978416038414b8339035657d426a85e10aae0f2c78a857d0cfa21fc9b287ef23660da41cb45e1989a2b0c2ca8d6289ab57d46b08d771582312c2ab8e1a872f29c442a8ab8867306ac19c82e5052e03846f7820b2bea140414383970b9e105c26a855707963c542be867d10fe4d944a387ef236613e41b48ab68b9f41ac899829122a91356210841711f6529400e85e125a6019499843978a0237bc6908d7707863c5433e8417171e251a19cc29701c237bc10595f51a3e0f0c2b987b30a020a1c6ba8a0312561c0c16e85ce852f03846f7820b035622349e38297067235cc55f859518910ce607080311bde22340d5819b12a20ce214bc7151572358468c817d07421d3c1e18501082e0a5c6a743398d361a5c38a93c70a0211ec20b83970e9e2afc68f8d5502fa0e841e1829789f215fc8c29065225a221c14b833910710e5e5608d5709f241948969183205a21dc04480590dba033c3f388b884170e5c483820b01c206ac6f7865912b6155c29d857d09aa21fa32cc0e11bde0d6464b420b920e0e5c0d5894f0416029457586590a6e2b5232cc95914f5082e0d585730416140432c494f81c237bc4a780a5072614ec4b99653057e25de1ac8c3a92e70d6461f86091a71) (ReplayFast.packedGroup 6 0x364c2ac8595280e2b3c46688d5074e46bc41d8051053215ea34bc031060e027424b894d0a6e06c434b841716ce1d04b0083148e8306dc56646978a6e1654a0391b3062a105c0098a46860f027424b8697060e105c65643078d2e027424b8031060e52dc20b8cb0860f00c434b809d092e25340d88741060e105c6574741882e2c82183c03103620f341834697813a125c0188741066e1a5c3e7c4171b211a5e3a0809d092e25340188697082e363a34bc1b1092e1a5c24b8537062a081c0db8785882e2b2a3a0c09d092e2534018833703621d043c284171b251e160db8337092e1e1420b8c568f0b0cdc24b853700a6105c5678d2f16d2081c9e987fb05311d06018894d013a125c0d882ed0a6e1d043e781b70f091f3e20b8c548f0b1ebc02984171a5a2b345b3813f062a46b43f7867d1746245ca528cf48e830f2c0188307836e00c4176809d092e1c8c3c28307082e2c32183c4f10ace1ebc02987410c362404a52870f0dca0c1c05e4785892e14dc18a82070f0a105c539478589e2159c3d78053082e2aa409f91ad255a19f438192d9121e245c08b955a8e47155c3d782ed092e14dc2bd913910fa21fc33e91af040e3bd45398a4700a64fbc554461589f2364a2e7cb87280e2c622bfc557170915de5c1940716290cee6669407183d0a5e6418ba3151d055629b80a4813b105c0aa8031129a027414b81b116510556018809d066e055419d84f919610cee27885370ab223fa0aac031129a027414b8337199600c44a6809d052e06dc29b819b02a90a5e14b833b10fe15dc2bf433b852e0cec2bbc1b109df13e4590433b85da06dc0d887ef147e2cac76489a1160a0e8c4294297866e14dc2ac857d10fa21fc8d791b3052e3334a039255183e014c64b42978a6e15642be887f10fa46bc17687af079a280ca9887030272043c19d84f10f0a43bc209829686771ebc2809186852f06dc9f78a82821f0f3c80c836f227d027601883370a6e027408782970362264a14bc4f10a6e15641e4857d10fa46bc0cf8139052e159c96c871d0533156427c8942852f15642be857710f9043e19b87af05da043c14b81b109f22da214bc7af05da0f2c78a814f8cfa455435f8293052a189c450410f89e215641e4857d0f9e21f406391af033e04e425385670846108427785cf0e3a47fa04ec031052e0274087833703622e12087c031021e027414b857f066e25340db887f0fde053c17081b11375053e1d181b11706242c4298a4e821f027414b8031036221da04ec297029e00c419b894d013a06dc1d1857f10fe1fbc29b810f13823b244e389c505c231ca087c3a30336043c1708998821f066c2bf887f0a6e4f4c4cc8d4910a6245204ec1b70a6e02744e093d31305027629b83c90f9e588402b817f0afe21fc8d987ef21fa44e414c868103920cec0878d49013a245214bc14f0afe21fc0188337129a14dc3d782ed052e1c8c1d18de503620ddc1dc81b70c2a2e1c456ce3f14a5185629b86148e4706dc19b87230362263a391c2ed0f5e22b214bc53707921f3c063803105da0a5c0a7c57f10fe1fbc0188337129a0f3c38e81b1135a053c4e788771bca0b840db89ba829f00c44a6871d036226b42bf887f0fde00a44e7887707e21c741e793b5029e055c17d83a303620cdc0db89bb2606176c051893103da1c8a43bcb3b10ee004c52749cf8e3a14dcb1081390dc11b666e1807101464ffc7d042998afe21f43a89139053220cc36c8d1110ee2ba236cc3a10db126b61e7857f10fe46cc29b87af05da014c73d81b707e60dbc1a681392c4226c4a0389ac939b0bb41d294c0939744e407d867d0c821af22bbc4f10aed27269e98c94938f4f4c6a649c58a6e27043f7885327a626124e0d3d3156926de1d089b6937f21dc64249bb921624fa3b9c0ff27fd1c963b9872520ae0a4c82845fd8bfa47924dccb8b280e2f024dbc39b148124de0f080a3080224dc49649b1967a21dc52849ad960e21dc51e49a7ac722c124d2ca831d92303a4a6d1c3006122b61e58615a27218548aa8423052647fc89946158cfa1afc21191550c2a22b44a649a1947e21dc58d49998afe21fc3f7853712164f4c4c8499389f22d924c8c9151d9230ea4c7ca5310ee2cfa4c2cab51d9230fa4c1c87719b925be09a802086cb125c6c841558afe21f446c91af151e2ca41b288772a62390c0aa8c828c27184c35f493f96323b24529490b8a6e155c2be887f0fde241e58a8ec9149d2286899911120d51f168c0914d052a41923bacc9727a62cb23b9d15322620a448344365965202969e98c928063004c2b98031037d01560b38f9a806325bc0188365130a029402a8815082e0d6469c8d371a4a2f2427c862712fd0d960528573067206fa052d381006225bc0708def0b5101560528054868315241b2420d80460d0202dc05b041900c6231803085474b84151461f8cc2187a18dc31b114103560c180d48b1b0f3c3e2433f867e574a2bcc3bf12150b369d982cc88eb1c4423a42c7848e0b1a201ce51130503a61eb80e884670f5c201405f8466017a209c3a10af108362f7820c80d30dec03443eb8ac6374a02ac03112de015420b80131b4a32d44c283eb1afa13e45b7858d15a90fae3a9856703060384253850107d61bc42a5893f098e117c99b8413089e0db43ba45a986b234d202ac5730f22))) (q (ReplayFast.packedGroup 6 0x2d8401283c3176e3bd21fcc7af05da219c3f7820707f23b24633486791ba1feca0992550cfa3bd469343f9840e0fe46c3472390fe1fbc7798ec90e4621fc3f7887d235e4954a9888671a7d188617685370af621fc3f78ef31d921884391c7231621188629b857b10fa46bc92a8621191d1c8e1d28b7910a62cda310c537079644e433e857b10fa46bc17692550a2a34fc391862093b714dc2b989db0afa15ec27881bf079e0bb43d7805100a637941b789df11ba278c3818e430efa0f2c59249e38e920d341a586270c2247924efc7ef040e1e124edc87d10fe1fbc7798ec913b635a46228ce313bb0b941c449db85da1ebc029810f16211eae1e782ed0f564a9a4e0c9c114a527660d88d6a93af49548d7802493ab36cc2ca8c6893a706c462249d183622b0a4cdcca3071231e2448ca930b52294a3dcc85310fd16a61e48dd086e720f41b994ee8063004c018453186b622421c2c24d06e215340cc88ff01b603021b2c3bb077e2d12161d5f527a63462018c2c3133600c406f8def070a0d942d444a58f721294a2140558a7615641df85310af60154afe42c385860d941c28d5e939f3bcc67049c7878221fc44387ef0f96469c1f4835902ea34dc61a8e1701f522461ac8cd28c7f18fc44849bb8c4a48924cdc2c3270123ee3d38872858706c41c2836505860cdc6d242c3836e0d941c28b6f017e155c01882d5070a0d9456a88fb0fda21f42bd91c30586368a47dc3d1235e567492a837f227e34d242bc7af05ae0f441b0d42506c2263a36eccd317462aaa2dfca491de62cd2078c0f10db90cbe197882c86cb215c1b2803101be16fa45cc4a11069079e0f3824090af0d9401883dd01be37bca6681ab070a215c47d899b12ee25842ca88b893371d4c2b58183094e14042a586f10a6a139c26392db0bae56ba47dc3dd01be53340a9814d1bde14dc12382cb1f16028ca7c867d2382266c06f8def048e0b2c1ee94cd029a054c05194f92382224a42bc38506ca06c442b8365070a06c46ba803106ca0e1447d81ab036214dc2ab857d10fe1fbc4dd8ec9157d26ee0d88c4891f70f7406f94cd02a605340d581b11bde091c1658f8b014653e433e91c111f6125c08380831aa923ee6f785371376271447d498f85b2263a4cdd64d092e041c041899a938b020c08349bb8aae39bc2be8aa71b8a333a4d6c35914dd2686169868f2a19266658a864b1705264e1eb927c931f1a5478589428c271a3c309498386b22d3a4acc2471241253674b8b5a92870b64071951c927b2bbc074893c83830b640e087a30d1e184435f491b85b20f5c0c0891a927b0d6c583491d9d2e0b641eb818116b6501c585891b8762091c361829d12421fe411a8e031cd104c6098812b0565163e1eb81810762091c05b82cb0b1e3e2a1b2c01306c9242e168820f010655d2481c923011923fe1eb82d903ba50fc10c80c0889b0f5c2a691af11b2567440b8371049a0864060844d03310d961b29380914329bca038ab28a631f443f6816f0a612246166887f11220d644818b4c91231fbc5ad8a45261e0e5a31fc559048e21f443f91af0fde46cc92a88910b020d6c4ac8a950c7e2acc1bb83950ec61b5c7738a589123091c6918d21154e56741b691d090ef1fbc5618d771de647441d58cea8ddf1bbc56147cf81c655b21b2c1b706c91e167798ec918590d961b28031070a0b543c291c317051e1619b8785238636ea3c2c78523862ba23c2d1c30ab20f443a091af2b3a49541bf913f1a911d0629b87ed1de63b24688804118e11b7634a951c8aff3bcc7648b0686cb0e1401882d506ca293c19b85590afe1b748d79255122a556457546dd919a501c53d457f866e0f441238aeb0ab214dcace887d0af613e43c2436585aa16541b28b1505aa0d9419b857f074a0b548e8887f06ca14dc36e857a86cb0e842ca833707a215641b28c73004a5674121837f227e30ea012c3a10a6e00921b2c559066e14dc1d291d12aae21fc2be841706c91c067798ec9185d1a5e09f83c512e50e161c280308c7f46bcace92551569141618686bc861f0e7c325874f1d9202843f687f3293220cc40f830e813b141404e4299824a04e497741af879e1c740d741ff892e07fa0d7d57f00a102fe8e19614813b1c7477d4031813a00c40d78cb4806300c419b80bf035e02746d240bf817e06bc04e80310a760a6205fc031036206bc04e80bf16dd0a660db8ad4817f06bc04e80bf09f2105c6be40bf879602fa0d7c09d006252dc0d881af19722c8c14c91c3123506be01881b1296e0bb404e863f16e60f243d78697035e14e48e18da68d2f13e420b8d80835f2dcc49e95fd079e406438e81ae8c7f00c431f91c3123918fe01881b1013a1a5c01887af0c7e0bb404e830709f2470c20b8d7e8c7f00c404e8539036218fc34bc69709f2105c5af46978f5e0f2c0d882ed227219f435f862715f518fe3d7853905da0c543f791b3060e13c427c863f036e1a5a31fc7af05da381431f8641294a1af4380830c8d2f105c562463f9c0a2e8c320889119d90c1e1e585570a2a44e42bd80c710fa18fc087828685331ebc176830705323232183c7af05da043c73d81b70fda31f47798a8885334f4c09f84f9235a329c33e8ef4813b0a6404e80310d2e125c19b87ce853300c41768307013a125c4a685370d2e52dc0d8841716d2) (q (ReplayFast.packedGroup 6 0x501c632409f801a027c0af8d74831b0784496818d064906a63a983ab03060f6417d8f95260a092437993032a6e073c23693b482bf00c457581b10a6e5a046d884f50af621fc3f78ef31d92057c689804118e5057e29b8db1170a16a4665409f801a14dc01885730aae027c0df8d6709ea15ec43e88d91c6e347c55f85370aae13d42bd887f0fde3bcc29b85570af621fc3f78ec907b2060c6738c4907560bec07093490296054471f8d7306221bcca9b9282813f155c29b81b1013e13d4183857b10fa236471b8b4b0a6e0c1c52785370aae13d42bd887f0fde0c1c77987ef120e2cec1d282e110a656545c1409f95ba06c42ab809f16ee470c097409f8362057c16a81b10aae2ddc8e1809e82bf0f3c0be85570ea22ddc65e83cd238636bc01283a1235e236489f8e1d027b504c17895448277540c0af412f9a7a49548d78daf004a2b72084cdaf15ba1654632409faab200943a0400d8a6e00c4084800d036e50f404f84f50af621f443f88d9236606ac0db8537025e04ec6269407038235da09dc1b70a6e0c1c71b891d168104be27a81b712360b34361897b0c821d941ae8dd12d15027e0db943d1ad6027c0d58b54813f06dc04f8c45025e346c92a87fb1d2e46ccb06412f836e0b641eb81c11ad2501c42a88cd092e56746a8824f0c4a038c34a869d0a9a23fc876938b070a11ec822409f85b214dc48d8d1b06764f4a006c109006206dc0d5943d0a6e1c8c00684f5060e15ec58f887f079643f48d991390e061c2433e8b41013e2c2ca03894c813f2c7c1e582e5076202dc04f87d305f604bc09d80dd01b203e4b11801d0dce245a09dd365020e370c0cc8e95069d027e4428b310736396407d801f0c82189caaf8280801b1d4429b8b55193a279c0bf83cd035231141228e971ad2501c325839f119a234c2618833235e236435c881f2a6238743be877f04ce04ec09e80c90bd61b2404f870b10e200320d4c2e506764f4c0d48d1a867702dc1d884f91aa21534137ce59033204ac13780c125064ffa137c0dd046701ec08341a9974e35a405b82e5079a32742bd851510fa031c0838065214a007c1cd8ce314661f4c991414fa80e2c22084c5370062053c16c810910ae50f45618abb0bc213d406f857b10fa21fc46c91b31c6e2a9ca2a8a71280e2b043d186951c3e1a7477a966e821314dc42b943d0352037c137833b0b8e21f443f88d90fde25b43778e3712ce0bec119838d0f4621cc453851b08ea04221c6c7ef1d920b6462593bb1c7d0cee29b8c451d9216543f78d6910fe1e8c2bd84f10d2a387c9b2938b0de2515c273426fa8aa06a60d4826f0b8e21f443f91af0fde57ac78086ee84df50f429b8d6b16aa311476485950fda1fbc6b488d910fe390c37b857a83530b6429b82cd0352171c43e887f0c7e15fc9048876835350f46b58b551ad200948d7920927de346a0a7c5370062053c13781b1287a2b0c55d8a8509ea0f2c87e857b22721c2443f867d154e46cc1ec856f01c212540d4845f0296054423684c906761e8c35f82eb14b50cee5618537227219f42b98ac1280e29c417280a3003e1afc083838d073600ec01e8895152d09be29b96810bc209bc19d84f50f5615ec43e88d913820c1c71b8a428bc32b0c55d830714890ceeb40853704de13d42bd887d10fe23648d988910a6e38dc1838a511486501c0298a3c860f0f346e8426f8f5e0bb429b8a4b15c22a2c18384f109f22b1c3128ef50d521a3423d874a829f00c419d814f036209bc6b585c710fe1fbc48286ee84df0cec0d887a30a6e09bc2e3887f0fde2414a2b896c84df0cec0d8943d0a6e32741e58905188a1784764857b0fda13c446c919b0c19053e018833b0a6e053c4ec85c710fe1fbc77981b11aee1bbc4ee8cea829f00c419d814f0a6e09bc2e3887d10fe23643f791b31c6e3bcc0d8860f1a422774667426f8aae00c419d814f036209bc6b48c9d0b2a009462288d905ca1df43bf856f01c21c0c33e849526ca4e2c22e82870e4a125c6a886250832142c35d823508f653ec265830523c2103409b45e190fe1fbc76489d2829f14dc0d8814f1ad635dc2e383a10bc221fc3f791b31de652ac3b18ceb023a1b5c34c414f836214dc3ba85c709ea21f443f88d90fde46cc7798ec9029e312c724896b182203ec3b190fd0c86191c3e2c7050db31c1c400414f83620b944cd82e50aae06c41ec8537079643f43bf8703029e0eac17d8f2d2446052c0a880e101461b6418c810700fe52ca0a7c67d079633a41d0820701c2053c3e2873f003d1dd62ab81b107b235a464e83a10b2a00941e58c4511b21dfc172867d0ade03849b2938b092a06a422f814b02a211b405184c9020e007c27894748677173c19d472396ba32942d48d6a8b9f15cc71e43f9a372183432e8651039d0ceeb40853707f20cec43385c709ea21fc3ba87ef236616a47798b870b9e2d743918b3e90cf5a046a08db313ae2dea19dc53710ce171c43f87ef236615fc7798dd10b520ee46528c870b360cea433cd6b00a627521fcc53707f2171c43e887f235e23643f78f011c6e3bcc764857f169a2cbc5848b410e470eac2cd862186ee38fa2bfc7ef1d9215fc5ad8b0b13ba0e5a2bfc2ed0f5e014c73d857e87f3276c1fc8b551ad2346ca4d802487f314dc17687af0c4213c427c87230afa0fe45bc8b47164a) (ReplayFast.packedGroup 6 0x7760ee8515107e1fbc2f0cadd1d92319228ac57f0a2a32f42f087d115b917863f688d92cb61c0c0748bfa8aff255c63245158a6e212470c870310fe1fbc04f80e914c23b245ca41dd83c60772103d1a7023a25720f1c7a328ad077600f81e303ba13e40ba82070e06596c46e87ef0e6a1a54071942f14c1081e074851483c7305c65f85951515077629b88491c321c0c43f87ef2366027c0748bfd280e2e5200fc5570a6e007c41f88430fde20ec2be80251d92081c633402594ee1f9c56f401f94fa0f042ab83e912ae0af453b8c67172a009431388d9003e596c27887030b39075e0e0800d0062075c0ee81e30a6e13d442487091c3221fc9d987ef179e245416e86f30319078e9d9872883bb075c0e0800d0a6e00c40ee83072766078c0d5885b1601078e0ee853709ea386443f87ef10b625748408a6483bb4ecc42d8bfa83af0704006803103ba075c29b872909ea212470c8709110e1f2c0f180b10afd078e15e82dd27f62f420ebc1c10ae600341f281dd0f6600c40eb842503c507c6a598f2c83c714dc27a8e19110e1f2c1e081f103c60af416e95ff07d1078e29b84f51c3221fc3f788490e060c1c17d83ab15d22e0c60383930322060c1ec9303012e4c1433881e283e314dc27a8e19110e1f2c43f91b3072a4fec07d95f7057a190436b967710f229920ebc1f1084a075a0f8c537107a210c46c883b0bc1075e29b81f103ae237443f85e1acb6386438184f113d107c615e82dd27f62ff20eec1c1001a00c40ee81f10a6e13d44248709060e0b942bf85371c3221fc8d985e10fa62f422f0c0b705ca57dc36b892d03562bd22bfc53709ea386443f87ef10921c2426e8ab30afe2f4226ed1b3072a57dc3b286d70c8221e4b3b8a5883e314dc0ee84f51c3221fc8d988490e0e1c14381830705ca07c405b891b0bc21f4c26e45e187560e54afb87650dae19049f885e70506230c1bc819500da4ed20f8c2e505f614dc70c88870f9621fc1e091390cfa212438183ab03e21784445818307b2412c9819223260a2ebc10a86ad1dcd17868d983ab04aa14dc1ca93fb2bee1d9442982c10dae190c32388251dce23a43db41f185f614dc4248703051207c498184dd25a6178477344dd96060f646e1922283e30b9417d8e1910fe46cc424870307560f041ca95f70eca1b5c3208ee72a6e0c84b3b8a3b03060f64796897f130e488a0eec1dd0c3e0b9421283591a7e323c5e58aad048e13740f891c08c3f0a2417283c106b234fc5e581e10c4e4a3c4bf84f10b3907760ee82e50a6e1a640eb887f1c3213e430f469992361f4c5d441dd8a6e0b940ee84f90c3e10940eb461f85f60eac1e0855711ba596c3bf87030cfa14540f0861f06424b4c2f0c6e710d5145627889bb17c9077670c887f05ca075c3e983c117fa0e540d58f5715f9075e8d987ef05f60eac0eb81e106420c7c36b811d2bee469c56f41d787562ff44298a608383003401881d706b6070429b84f5060e077428a8b3b035614dc70c887f0fde30ac7648aa08a2b14dc183851503562cea28ac51507262a8228acaa10aae14dc27a83c124960af442491390cfa3864443887f060e2cec5df904b02fa1c24381851518ee1fbc33e95a1052d14561d992470ea20a3c66c883907b20bc41a5955b042a21920eec9051d2e14dc27a8e19110e1f2c43f87ef10fa236442487090e060c1c2ab81dd12ae3b2454a8a811482295c06f851483bb1e8c5c586270de21d0a0e0c35b1a0a1e8c0e084f109f233bc31286f10e95070629b8e1910fe221c3f787cb03ba2e9c6138957038231fa0eeca9d1d92241461341d7801a14dc01881d709ea2124382870706b6178468885371c320d6c43f91b3072a03ec3b189b303b9178600685370062075c27a8e19110e1f2c1ad887f2366212438483070bc226e434c8c2d167a336c4ab80e519091a66313863f878225fa2f0c00d0a6e00c40eb84f506b621243838705060e178431f81ab167918fe29b8e1910fe46cc1ca80fb0ec6190c32386df11621e340d5891e8bc30b9429b84f51c320d6c43f87ef078244e433e88490e120c1c01885e11546336c1c98191012e2f04ad0863f167a038424b8107010633d231fc35b15462f041c983c12272155c4d883d9249a26fc14a829301c241448329349042a142cb3745e18a6e13d470c835b10fe46cc1e0883b10921c1c3828751072a03ec3b186430c8e20040e381c91d0223c20eec6430c8e20020ebc4a50bc2125c0eb835b1a0e33bc1378c270fce31fc071869503ba18ec10786cc84df153405b83b105ca09ba2f0c5570a6e572c2be964d0bd621fc8d9835b1352341c1ca83590eca1ef43b141d783ae12961ad8d0483af12941ad81d7092e155c54e8d0719de009446c965b0e0618ec0ba92b50dae0d72252c3c10c760d6c313897f1a0d075e0eb85570a6e572c2be964d10fe17ac3f791b306b62a744d48d070e6a06447028889023e119c32186470d8a1292072c2d3041e289407289690e3e55ba2bfc6f90319136638484d886bb142c37541e385060a041bf824903c611b41a6409f982e3b24545400d801a027c1ae838d836e35d21aec35d013e003401881ab0a6e0e3228ac2d1041e220caee447585a2086403c8236871b2d641838d6686bb06dc04f433ba38632fa188d407197d0b363b587e084cf323c92a8b2482bf)))) (q (q (ReplayFast.packedGroup 6 0x7fa137c00d27aa4e020ffd3c5046d075e170800d07aa0eac1f9879d00190636a5b800c825f04bc5bb401d80ba0034018818d003a075c0d593f70a6e0a141ab8c890b522d020ebc01d1a3606ac5aa83c51a3614dc5aa813f03fe35441378d66803b14dc00e828d0aaa13d4165857b10fe1fbc18f93d3072e412c34981d6851b14dc00e855509ea15ec43f87ef051a075a1a9c7912ba10a3629b93d505190c7e6678ba3154d007629b8d1b003a1fb48d7882316aa07769ea8d66831b07740db805d006200340c694b702aa06c4101428b9a222e8c57442038a6e13d42aa857b10fe1fbc0e041558a6e13d42d48154831b06dc0c681b58ada17120c6d4b7025e06c45bb412f8ab204ba02ec00d0eaa15cc0c682fb00ba01048de8997030206fa02ec05d031a00340188203001a503c1d58755044e3e540f6824905f606d418f41efa3661fbc86b41ed83c207b20dac135025a11b40da41ed8eaa0eac7ca824907b60bec0c1930503de07b4145846d202a0d4c341435d994616a45ad418d831a07769fb800c831b0034018818d036e06ac0ee8717044e03b43cc828f8d161a1436841dd836e080a0c6c00d0a6e06342aa84f50af621fc3f7805d051a0774a2c428d8aaa13d42bd887f0fde0e5c14285a917462a1202ec05d00190636006803103190a1659885a918f1089e29b8b590b523282101c71707b61f0c6b341dd8f32075e6738ba3157d07065278ef31675063602e84871acd01761d282e10f3a406200ecabb1de6338a006c05d003a003429b8031031a07742aa84f50af621f48d7967b0356260a0c6c05d1caa00c4006801d00ba14dc0e0855509ea15ec43e91af2cf60d6c0d58b3e80bb00740068031031a01744a381dd0b8e21fc3f7835913090176018800d003a063429b81d70aaa13d42bd887d10fe221c8d787ef23661f2cb3d893f00ba29fca03895715da2a4c3a9820305f60ebc7ca824d14d21bcc1428e3a84070d6c552405d803a0034018818d03ae14dc2aa84f50af621fc3f78701234e04744ae800d072614dc2aa84f50af621fc3f781910136469c091811f003a3b244c08ef302fa21f48d7967b127e46cc1958c750e9e1d9463986430c8e119c80984a300ba307c0728b9c80bb155427a857b10fe46ccafb874f110e1f2c41d887d077a48840b8816700b9075e57089d50382078c6d8418d8a6e075c44981dd0aaa13d44a3857b10fe1fbc1d583930322025c101818d07722f5c2bc824701be0b2c0c1952f2092240a0c6c3930af621fc3f7924b06b20af4379818d17a5080e1c9857b10fe0eac10183bb17ae3534103c2cb23a1080e2bd887f24960d6415e84dd1a9907761ac8d4083af075c0ee85370aaa13d417d832b04aa080c4a8857b10fe1fbc10342038af621fc8d9830904aa257c2bd887f0fde0eac8d3811d063e078449d41dd85f61be47738bfe83af0cac0eb85370382155427a857b10fe1fbc0ee82cb10fa46bcb3d82270406412a113ca531de62cfa101c6951a262e8c57541dd990e2e8c54941d78a6e0ef40e0855509ea15ec43e887f110e20ec3f791b30f960d6c55289bd02fa0e4c8d3819107d2047c091817102ce026c68989051a2a1d3cafb87650c86191c23390130946017636f88b10f1a0be43da836b04060a3402e41c186b6342200ec00d0a6e007427a8e1910fe46cc4248709060e075c0e0803103ba089c147940701624efc0d58b4c851f14dc27a88490e120c1c0d58b08844f0704018800d03ae007472a81dd8a6e13d470c887f23661fbc42487090e0e1c143818307044e077476494071322296455986270de6413a0eec5371c32221c3e5887f0fde0f0489c867d14de2c2437c8393234e0fa408e82bd03ba26947bb837f06e20c8a0eec5371c3221fc3f78a6f234e047444387cb07820e4c1f4817d10fa44e41848751051e264441982f103ba22ac61e42278a6e13d470c88870f9621fc3f788490e060d7411389571d922a3c0748a64844f0bec29b84f51c3221fc3f788490e060c1c1f28573173229ec48391a707b204741a586f912ba0c9411388a886bb14dc27a8e19110e1f2c43f91b30fde2124381835d12ae3b24a0381e3152203a4533435d86ba078c17d853709ea386444387cb078244e433e887f10921c0c183830914fa0fa415e82c1104a4a1428a80e9127a29545cd8f7706e238fa28aca7d0a6e13d470c887f236621243828c1d2bee1d9432386de86bb078c1e0853709ea44e433f88490e0e1c141838a7d06b907761e08537227219fc0ee435d8a6e0bec424870306121be40ee8b1717360f64796835d0631077629b8e1910fe46cc1e095f70eca25fc32386270dbe25143fe401f8f7e1e5200ec1d70382003401881dd0e52007c1e085570a6e007441e883f108646bc46c91b31076596c3bf8e190e0619f427893bf013e1674188409f813e1f9c1ac8d3e813f30dc92a81ab162100762ab881d12ae0d645e593bf191e34fc42a84971a4e020c00e898e803f145441f87ef0bc214dc28a88431076386427883c10aae20f446c877f0cfa596c381883f0fde007c04f859d8b3a250a00fc5370a2a210c41d8e1909e220f446c965b0e06183400f45158782155c29b881d29de0af41ac8aad1d9216543f687ef1a7e236443f965b0efe3864381867d09e21f5469e41dd8382003401881dd1caa0702188c311182d) (q (ReplayFast.packedGroup 6 0x112c01283711886096c322801f284a326a00fc751079643f441c87050e0e007a14bc28d021221fc3f7810f001a06c4147c9cf15710a36087800d00620a2e0d88d5a821f043c006828b017f14ec05f8ab885170a343d18109050a21f443f91af0fde3bcca2b828a851b5854084828510fa21fc8d788d90fde3bcc145828d16a62dcc5b883a3089638dc5a2428d821221f48d78f010b52358c2408cb8851716fc7808d00850b2b641838a48821f00c4b40800d1b362b446ad8031001a2dac08791c31b31043e3d782ed021e33e401983a31bca34c41bb92951045043e1e68ba3024a1fb4977810f071d09669758d3c84a748bc41385fd1145081e16a8de483e30f541708de483cb04a40cc41dd828605045a041c18ab21a5a0aac717051e03b20a7cdc912a504ee34a88f2825f03849b2409f8c4e0bac35f86c10d5219740e787430dc614bca14405d875e1bcc45382fb0cba1944a6e81cf106100ce1768e7a804b0eac0c183d905f64fc4a9b8321260a4c0c18d81cf03e100763ff88df2a15003629b8031001a0074012805d0066027c41f8843236620ec084815f0356210c41d883f236620f426b8537021204ec5bc409f804a06ac018800d003a009402e80330a6e04bc084887d10fe46bc8d9967b0aee53d404f412f831215fc65e8f9d12c1027e1ad8b3a80674f543cc853725aa09647cf92eb077204bc41e883f108646bc8d9883b02120c440a783910fce0afc0198b791f0215d404f414f962237ec61b412f8a6e04bc0848dd110fe46cc0aa8359029d04be097839506b20fa461b82bf191d055658b8957134d04be6338957197d017601281ab004a00740068031090e04bc243805c827746bc2b6853702fe15646fd857d0af634f424b8daf09e20f6c38b8d850e9e56f4afb854d0f1e119436b8835200e1284aef84d080bb0d6c1ac805c825f14dc2aa84f50af621f48d7967b03120d6c4b08b3b255e2c02084c5550bd901760c489151a0a4abc5fd403396f24f4c69f4025803a003429b8031025e0094019879123e24bac4d6805d0aaa13d42bd88870f96255c4ad405d86b22ab2019c025025e007400680310f2209648f892eb0066171c43f87ef1d9225da019c35b006618242da4033a8ae309a012c12f003a003429b8031006600942aa84f50af621f443f8887235e46cc3e5967b00ba0d6445094590e2e1e6480a869f0382255c53d4025804a2a2c1ac8f9d155900ce097801d001a14dc01881090b8e21fc3f791b31d921cd408e815527aa00cc1ac899117321c5c37c9007271a0ff2084c13b27aa042209dc0550276165458841c1ac6229aa097c00d06a604ba0dac68b005504be00e800d0a6e00c4243812f1b5e155427a857b10fa21fc8d787ef2cf606d40e081dd109e081a0eeca91175e469c0f0811d2749070629b855509ea0ef41d5857b10fe1fbc5748c07072658fc8d381e12496025c08e92dd057a24c20dac5370af621fc3f7828a825f003400e84870a6e04bc2aa84f50af621f443f91af236659ecafb83590dae07041d581e503ba213c0da8c9283bb077459441e58af621fc8d995bd0c8257dc36b88870f960d6491082bd09ba21e40da8b00838314dc2aa84f50af621fc8d995f70dae221c3e5835910fa46bcb3d87ef0382213c14b922106b62efc15e8aa119b24b2c38b81e50a524052097c031001a007424393f7094a04bc12985b504df1be40da425381c21a0c252853704a620fc3f791b32b7a190456e963f012e10045fd4253875648843948bfb057a05440a58936825f121c25283ab0ada04bc1ed82fb1146209c38b806d26061e3c94c84d10dce4fc2113c35b1a0d081e1238a512c7e025c58082cb238107761038a4e836b060c5d281ed240106361ac8cda82ab0f949c0413b96f2015456f401d803a0034018813b02aa06340ee81ab036a0ebc27141b58a6e155427a857b10fe46cc3f781b51d92501c56041b5a7aa31220c6c00d031a04eca7a81b484070beca7641b582aa4e020c6c1550276007400687550a6e00c49c083ad031a155427a857b10fe46cc0da83db05f6228c38b8827213a01b494c815b2a2203a41ae8253280e03b462441b58a6e09ba0c6cb55188a35a42ac940710aa233424b8d67235e354492a92911a3505560d8813b003a06d40db800d031a14dc27a85550af621fc3f783d50f3a379416a890725d605520dac13b001a52c40068031036e52dc90a812e827704ec0d5800d0276135c1018537036a155427a857b10fe46cc00e813b036e00341138f9d04df25ec307940727a62c2a101c00d04b214dc0da855509ea15ec43f91b3003a04ec0db800d0d223e7c076828506ae183a0dac01d027606dc006803116aa31140da8d6904b2359a0ffc0e305a2083ca1341b58ab2501c4668d67235e4954a078d1a827700740068537006204ec0d881b503fe155427a857b10fe1fbc4b6957b157d07fe0da957b1acd04ee2b9813b037d06d629b81b50aaa13d42bd887f0fde46cc4b68954836b2aec62285951ad104ee00e800d036a04ea0ebc2e7203104ee29b8031001a52dc09d84f50aaa15ec43f91b30fde080c2d480332ace2a3a019c7851de600cc702413b836a042202eca3d280e294200ec01d084a017400e81d7001a00c49c0826f0a4e04ec16e8bdc82770f840c1875503fe091c06f813a83ff0eac4468bdd03c2) (ReplayFast.packedGroup 6 0x508460043fd91ce09920e9c1d303562df20e9c1d304cb0d646a141d389ae36dc1da855318d6100437992db05f60ff432083211986074c1d4824512ae2104132440186b6342a1fec2fb0de60fdca9c4043876a154ca05804287530afc63543a797261b8c282408d86ee0dfc17f808c872f14fc1d4438f9a160d546a1436398d60d8c571424984924ffa1b2c3250ed24e3a050cc4701422af20e3c1c7039220ca1b1ccc30c1235b21aec67d1c9d0d4ea4b9406863f1e64a06431182ba42f216bc6b509290b0e2a184ca803b00747c242978c361984360428f8742137a0fbc1e1238224b40fb9104851b0f043f687ef0d724caa0f6c53d03d90a2e16591c884df45a48be84351fdd07b615f83bd0c09078e38a865e838304e4220406d835a01b41d784e300b90526036826f035901b6036800d006207040f181ab029213d40f6836506b234dc28c8b4483c7078cb0a81c100da0034084887d235e0a2c146805d001a0d649ea8d5e851b003403681c103c65854084887d235e0a2c43f91b30fde06b402e8d371a322aacafb91a70dae04741928bc903d20a9c69a428b89ea07b4146858106b22d120f1c1c100da00340188148838306b4036805d001a00c41ea879d036206dc6f2961505ce2fbc084887d235e2bec4118bc8835b01b40068031038206ac0d881ad03c614c467041e386ea2aac1aa8ab88383070402e84d70b9d07060e081ab2c2a0704036800d03c6042443f87ef03620a3c1ac86dc83c700c4006806d038234c41ac828a838307040368031001a078c27a81b70a6207b2146c14302822d120f6c2c316a5078e698835719f10706036800d006258540e084f5021221fc3f785bf27a61b720e0cd991a622b445b581c119f102fe29c95bc80db01b40d581ec80db02fc17d81ed075a017401887171146209c036815b2532179ca7386e707f905863818362817f01740f680bf076a1bc40b040bf83da00340db828d006200340f681e3017e06dc084887d235e0c7a0f1c05d001a00c40f781ad03c60a3629c95f506b633fa0f1c10910fa46bc38b8799100a0c440f141ad835a356a0f6c05d03da55dc1a9426fa96201720f7d4b700b907b600681ed15aa003402e8031052e0b5c0f68ab92c2a042443e91af2cf655ac52441edac2a00c4006805d052e0b5c08488870f960d4c1c7835d03da35845fa871704de03a414641ed90fe07b46af88870f9631744ab8cb50e2e03a45f941ed85f607b41d581ee871f5854018800d00ba0a5c16b810910fe1fbc7798cfd06bb0174ab58353852e4e0218fcb6f2cf6357a188d67b0b52326a16bcd5b15a201545b593d51b2d0a5e90a805c829f0b5c0a7405d801a039402e8da481cb017418f80e5001a00c40a48d35050b13d42ab83c70e120c44288962482930a5c6ad40e580ba039418f8149001a357c101800d06b905261a9831f01ca1d4c02e800d050a060c1ec826d001a0524084887f0fde0a3c1aec35b19f9052629d81491571078e0f18b5286a70c7c072875300ba00340188d5b15a201541ad8b6b19f2060c1ec826d875e0bec7ca952f0dfe18e4190826d24090c7e8e180e4850b2dbc56a810f8a760c1a072c0e512ca03940d58031001a01740728d97021221f446c8e3710fe13d41428da31a6a46cc6af8ad513160d6c08795f719fa317436b8024850b06c4072c00d00ba039429c8da281cb017400680e5060e2dba072c00d0062365a02ec00d050a017407285391d2e369a142c2851d2e017205fccf906b602fa142c00d01ca14e4288805d050a06ac5b843119c6e050c26c4285806200346cc84f502820f346ed87091a6e395467f835b036e3582072c00d006203941428d9b021221f48d7967b16e606ac02e428581ca01740d58284851b317c4ab8cb6850b0a140068031051a13d418388490e1239545a2428d86b239546984285806200340d581ad060e078e1ad8b34835b0d6c67c40e5801a03946b1805d035a1ebc02e83a7006200346cd8b730b52551c65c40e580ba003401880bf060e06ac0db8b52817f06dc6ad405d801a02fc02e853b2c2a078c0a4405d817e003401880e5050a2b4456c84f510921c24555835b0f462a6c9d9805c850b00c400680bf01ca0a1427a810910fe1fbc8d38ef306b204741468d0112ba34e2146c8490e06078c4ce86f10f4620c2142c35b03c633e2072c98b051a2b4456c828515ae13d4084884901f637c443f88870e12190415e91b30f960d6c555876314be2a6c36b80e510f22a244ab8a74851b262c02a828d021221fc44387ef0f963bcc1ac831116e6340469c835318c2255c65c80e517ed0c464c58109110e1f2c1ac887f0fde3bcc8d984f50aaa0f04424924b22721c1438382bd06220c7c1ae8d3709ba271a1aed1b3078244e4188835306ba317c5fa895701ca32da1aec3c1227203ec08787630c6225c440843538df2009218fc05516e2258c0878b0e8623268c67f80fb0ec618c4408428d9b363664146829786b234c2146c35b19f21be41e0805516d6009462c837311b2596c381810f09e213e42c89224821f0f042ab924b1c3203ec43f87ef1c2d02fe00680bf051a0034084887f0fde043c3d1945723860a3a087c28d021221fc8d987ef10fa236444384f5021e003414b8309036227846b18ab91ac238dc0be83a12956214470288891a32047c2e086d707b2))) (q (ReplayFast.packedGroup 6 0x178c54542bb89f205241e981b71992042c27c81490746162c2da82fb057638fc547410b9526042c658458b89f2208c3fd86f90a92104ca568a86814b332429c85590af602942bec87f10fa0e8c1e782fb089644fc549400ba35e208c0058c9489df137c596855702920f4c5958539074606dc133ca3f0a92099c084857b164a105c27742678aae21f443f91af0896104c13382851639137e0a483d307460f5419b879d07e62ca42c581f105ce040c12980a509e215f426f40a58a7202922c5c14907a62ca41d1879d07aa0fcc19b8cbf09ea06dc54882e70a76094c4e445158fb22a1a271ce292602519a174c2e929810396016806d20e24e02016c02d01ca07cc0d88ca087a7153c47d41f3a7aa0f4a072c1b109c6039401681f3001a3382271c1b101ca00b41e98ce68823115c82044098472287caed40e581ca0f9e0f9806c81cb00b407281b103562afc1e9c4d900b90d263a191ed2cb107a68d987ef07422144a558765012e047432083e681cb0d2402e802d09b203940d883cb0aae14ec2a484e320b21454af4867d012e3924a8440e5830610440d88d7481ab0f4c2cd401f87961d44122839d0a7605f46fb913921fa03ec43e887f110e19fc384864910661fbc2c5801f021a063a016c0d5035a07cc01680d5190e039420483c103d114c633e9058881306ac54043fd92fe189c5cf402d81aa06b40f9805d005a035429881ab154a0ff454e8285152a4b342044531877a14c40d580e10ade4c4c5518aa5153a19f429c89b48a630ef42b581ab01c2105c9898aa3154a2a6433e853909f244e2016c05d0ade038498985fb03060f842ce802c87fb153c3a9856b01c2115c46284230a620ff2259c87f09f215ea06ac06d0bc2035425944df89ea137a259c4d9096510261ec80e10ade138c24c93130bf601bc0a5966f0d42169c31e848927fe102423644df89f232a2259c6f90a920f940c1857301c215bc22b84e30fd2137c98990af25b617ec39689250f6612cc3a245e389e213d427c8cbf0e6232a226cc183082303842b794c507c31a3422b87e9061a03cc20790ae83e707cc06ac3e10eaa152406a84d883e7060c0f943af922a38dc56e4349869210440364349875e01b42a794d9030603842b7834883d303842f1411f8a16165a02cc2eb03d2536a016c56f01c20ef40cd8457092a19f401682a118e500b629d83bd057e09144ab8911107a20fc410811f0fde4a84b1f8089005a01622f1c2a10cfa53122f0c41711d90a8629d91390db605d4a614059853e0a840e280588b9f14e429d8aa28b8b1c44aae45bf8df253fa2dac7d9191516c605d8667133e097a2bbc7270e4203cc2bb457f8f321c5c07687430d0a1a2c23d43f18f321a4c35f421787e215fc10b8d6c8b3b57a43f4866c8b23115c2a492272526482a2c0c50b0afb101c2be92588aff0d6c10b8d0a8afb116424495190681085e17582168aef1224913840f11f115a62ba856882c70044007816287e30bb41f845758aea24641374575885a10e421d8fe88ad33f9c7f644dd809210521d4c06f02b50e9e03f807b0041085e26e8bda835306a40ba81771f8506a684d81711fed027e1d481b1042e027c1d383a903524f2200cd0b9003241f40b68fb8842f027c1d383b30ea60784379888f24025964089821687530e9ca2b87a70751085e10b9456880317e40154217aa5e1bfc16e88811dce028c17f807910ca085c9f943a9837e0e9c212809e874f027c20082e10f4e375c1d48665074d0b360078136819f038c1ef82b480b3016416680ce8803027c48284011ad908c601582312a45074e93781be813f027c1d78e8f03a50fee16c86951df1077e17594be809f198c3c981df07f6013c1b6868b0f1217cc35b45318a9614c22a9c0d7287d14de2b388c50b4d080e2b388f6813f470c04f820324623392101c35b013e080a298c66304d9027e0e987ab013d14a63d182d90a9e198c92888e30ed9027e294809f17b514a604f84dc8a330afc5d544dd86b62ef2256c56711dd027e0e987a3013d1266070934883a7074c8e18d6c892f038c2b384ac8823153c28c41618ea22364410883302c21dea1f8c3f12b190ea63d3958c871f036406e85a708220082132c1412359080e1ab8d1c83a709941c781d31b3a153c1c18ddd040610021c7c1d31b3a153c24b849907522df428c838e8933125c6a181d31b3a153c1aa8f631a15125e0e98d9d0a9e0ea45be84df07522df40e984dd1b390ea66358cc30752074c6ce84991b6e330c1de854f0ea6115ca77883d235e387478080c7092e36a224cc1d309323672256c45724e614d425683de8a4f0f742d984d88a334b6c271c0e10ade138a28ac0e10ade4b94271c2a326250e0e06f8def0ade387c22b849502a2052c2d3925d0962482c204838289bf0f64070856f2692115c24a81510296169c15192e489bb153c06ac3d901c24d240a8814b0b4e0352208c4110905119622b846489b315bc0c1845701c24d24162853481ab035490544a38abe561224bc56708cb23141fed2730546108c13641f98ad2153c3a98457262623140fc84230b4e121470384d10b6212b472685e286c715b4071952684db169c97241d384ca074c231836303061d4c1ec835b04da342a1b1cc6b15c63b243f691af07ca2df41df8dc71b520ff46db836327de54c46a181390e3a) (q (ReplayFast.packedGroup 6 0x54aa2bac4f10ae916462d881f4865f152419744df877e137a251c5590945162e16589588493002c640400d86120032054c0a9049115f61de8f56800f004400345798b921792296c6190129149e22b8549065e03942be42618a4e408413090168a4f4434326915886d715641b5857a8a3f192c6b94515a80e556446644f38c4a43b226fc3cd0792329206ed3c701b912ce3cc82d90d26201438684ac88e722e4147446585e6537c7c243698fda23341b4444b90ea1d92002c751079a071c0024355985631241aa8c3a87bf4c94016414982922a12187c24502fa0c3a19dc33b1939058e0b1968723ee0312197c18509560cba177c2ef08950ebe1c885590af619ec1d7905b10f90ebe2ac857b117624521a4c6170e8d0ca634987990d790a961528826849b15e41f44005aa62001470e41ef8ae60c24006834903de010449541ef83de01b2103c695128507be838824d03de0c24240800c83df01b483883490ae606fc184800d0692081c1d183af03de0ca41ef853908ca2bac6d884f50b8e4f4c43f844b1a95119629c830715ba111469e93d309e2162a1efcdaf15d2043c6dd43299706293c5bb85c709e60ca20f7c309001a0d2410383af07be15640f78dbb15d614e437c8549295a104c2598d9083df0d241d78309001a081c1ef83cd03de14e4232847309f21f645654473a7a657f4493891488cb14e41a48309001a081c1ef8559088a1be42a494ad08261fec43f88230af613e469541ef8ab22ba463884df0ff61fbc23281ee87bf07e45c18a4f170a155c37c8549295a104c2598b64840f0f443ce820687a7140491243af80da41c41e9824d86924e0206dc15d05f9035e06d87828157093406b845b0156484a1ced09d2a210e3e17d899300460c82150c3c105410d260368309069200321b5d54910fd0d262a481830ade1fa40a183490a5a00a4285866a82a7182c083413381be0f74a668153029a113c2d3813283cf01f40f3434987be41621a0d62d233907c630980f30c3a21b20f7c39d0a76063a0f4c12d0041050e1c185268267093497341098b4a168439640e58a92115c1c7401f9bea3f32006c00d09ea0394005802d003e04241e781ef1169042627a8141079216a42888ddb0e06371c3ff88df0a7614e403683d309a6170c084834102662acc1428aec8213134c0db83af15d9007e072802d0016003400f81090f5e00ca084d21505f601b41e984f50746134c45a8e550a3e07e43818109170643f4456887e803f01b4072802d001600341e984f50746134c0ae81e903e20ca43d783410266050c5218b09003e2d3a0a1c539021220ec43f874f07860a140a18b1914a63abc122839f1c7e0bc41b541338df21ebc1d19005026653a4192837705fe1fd41f98f89210e1684396874286830e8c2cd83791ddd07c65a68285170d07a6a5b879d07aa379403683d30df241c40fc81f102120b9c43f8b8303d2293a197c7550ada4cd2194cb4b050a2e12133ce55037d07be1e484d30b5205042888ddb0e064ed4b3c9222801b039400681ef05c601b413387af1bc907be005802d01ca00c4006834106920f242ac80a503de0bb41d194b7065e1ebc6f28377065238fc3fd887f033e05bc2bd43298f5e0ca427884f90df253246c34329abfa04e46d993d32c4a0ca469f432f80160394018800d005a02941a08349296e0f240bf82ed074629dc56f8ae1048a1d3c1cf8051155a208c09f87fb065e4ab21a4ca4b014a2de417683a30bba5a045bd83cb0f5e1be41f983771c7e54dc46e919b06910d060db80e4801b00b4072803108e6003428a8b771b2e36bc0db80bb15ba164427884f90df20d046c245918a720b842ac83a30f7215ea28ad59700d90036231800c88e700b4072803116ee01b428a83d318ca11cc2788daf0b1713e43988d8488e714ec2ac857b10fe1fbc8d9969708e636ba2bec591092914560db8adc83e31e740f844ef861a12b226fc19f24aa04e44038d4889934ffc01044bd8c4e1d2a256c6bd0d7e18440794465823a16fa174c3a305d100c62f0803087fb1a4435f42bb89f2047c56340dd8f322ecc3488ec11096037438684c905750fd63f791b309790aee07986b684cf0de41b68eee83f314e429d8a5083df14e42cc41ad8ace1d4c2a781f908c905268e18a90821719040ef40a5a4de07ba005c0a5001600b458d814918fe13d40858c850a720c1c9e98c87242a31da0a4c00b035a02940168b1b066e321c1e6810b190a14e427184f9082e31ea085d1c3014b00b40058b1b18f20efc0d68055150202945d08c850a72374463f80b9021613e463d94ad24ae1bd420e86e50ca600aa085c00b035a00b458d805515022e8464283bf0a72374463f835918ee50241fe8c86814b320c005c02d01ca02940a483f504ce0aec08581b7001612b427a858a895b14e42ac857b27a621f42be91af191e3c0464b400b999a2a440058cbf10fa171a085c2670ab2052405283f527ba137c25684f90a2a042c1e6817502de4bba256c14907ea4f7426f85390ab215ec2be84ac89bf15646668a91001614ec43e857b09f21be4a568cae895b15642bd93d310fa46bc46c84ad192d0aee01680e5296e0292133c149014a0fd41d18b2b0a720aec596855704ce4f7459282851caa2c7215dc3a307aa1fd457840a582920f4c26f84ef036e029427a82bb0b17) (ReplayFast.packedGroup 6 0x1b40c081b701720edc19892450c8203ec1ad84f91aa1074e061800d03a60f7c027806d01ba0adc2f08d0887bf074c006804f00da037412b806d01ba06040db83311a120d6c6b541d3818600340e985390b52037468982b780da0e8429c80dd174604943fb836b11ae13c427c8597005216cc6c441d3818614e400685a900da03740e982578bc22b820e9c06d01ba06040db81ad06b60cc46b541ad81ba344a061c00d0186074c0d6804f00da095c15b85e11a0d0ade29d8399174604943f6836b235e05bca984257a59a01b20d6c2b70a7600340d682571de6344212bc7ef062a36ba0d6c06d035a01548e18d6683a7030c29d800d01ba0f7c027841f009e0034036825703a50f7e29d800d01ba0adc1ef841f9a2a36cc1cc812506d6105c30a43df801a01b40d681d381ba34241ad91c31ad5030e061806d07be013c1f3806d0ae6074a1efc0c307bd0f9e2f08ade87bf00345508ae92386089e1ad8abe835b0cc40d6818501c9030e00680c3030201b405c8ba1036e013c1ef8331044d0f7e104841e81870f9c1ef800d018601b40c083310949030e0db800d00da0d6caf191af107a255c08580c318550f7e0c0806d07be0cc40db8d6687bf15641ef8306883f56046b443e7836e0604006806d01ba0f9c20f835b066234221b3c0b906cd107e06e8d7729aa35aa1f3c5590b520f7eaf1814109ea14421edc00b01ba0dd45494385824a0daa076c7990e2e03b212cd3d3199d03761f3825900da02e426b856d065e03742934367a4b2116c1b3437d8c820eda1b3d51b083e0302189c3ed0262163a12cd38104b20d8c03642b78a7616a212cc25906fa01b212cc00d04b200b400581b70b9e52dc19b82b71a090b1e27884f90e6233ba15bd4b70b522cea12cc1b7056e096419b879d25d60d5c556425983620cdc3ce8ba30fda46bc15b94b716ee208c12c42b7836252dc0db8375056e14e454785a9149d0ade1ba81b7152206c427a855514a20f242d481410a22371a076c3db01da094c41391170d0a189c875927a854f1404313874b0e9248d437a846903a21eea057c6fb0a160d9c03280af24b222dcaa942638fde216212fc17f08c9095e2a787532b02115c211853683e7038c275419d828606fa0c5c36f2d25055612b8ea2829f536c20495a503f6003c8ff410f91920fea085c6591ae5034e05d866f07660a2a052c7db098d013e03684f502aa07cc0f780a5009e14e406980b9036e042c598814127a637442d4819d199e0ee400580c705b21a4c1c282b6821701b40698551017205540f984f50aaa013c29c857b10fe46cc43e91af014a07bc1ac967b278656f459786d70c820f6cb04930d090a103c29584590aee188c0da878e81a705540f984f50aaa013c29c857b10fe46cc05281ef00da1e64259800b0b522904702810b15e5013e052804f02aa07cc0f7806d167a034c55181b719d259ec8d7883d0f3212cc12f800b12ae30b2069c14103de13d429d80550b520674674800b018e053a052c15503e607bc27a8555014a14e42bd887d235e034c0db810f16623c0467540d382aa07cc27a8555014a14e42bd887f23661fbc43e91af03de01b4269810f054e33ac5528b3f05da1ebc1d088511112381477b825f012e1b5c32080c7185e062c083826301a50a9e0aa81f309ea155429c857b10fe46cc3f781ef00da0a141838b31148226dc59782ed0f5e21444448e0500a61b5c3208b070316385c1318e7921ed043e27a85550a7215ec43e91af03de59ec59f863f0c4e2bca052c15503de01b405281b7021e2e84674410f814a05540f981ef09ea01b42aa8ba1167a34540a0967b0a220c1a052c15503e607bc15380a5167a2a8c0878d14854f05540f981ef054e2cc4675810f152d0a9e0aa81f303de01b41538055259a2cf2153d2cd154507ce036815507bd034e73c80d282ab13d4036855509a60c241638539073607cc0aa80b9036e06ac2bd887f23661d943b186412c124c343cc825f063e39e40ae835b03ba0c4c858415583e60b1c1cd853909ea15541ba857b10fa21fc8d791b30eca190415385910f4205540ef8a5924aa28ea2c8d381054f0b1c1cd853909ea15542bd887f23661d8c36b87650c8207cc184806d0f320a9c0ef861b0b2255320f9c2c7073614e427a806d0aaa15ec43f91b30eca19041db82c7073614e427a85550af621fc8d987630dae1d9432083750612134c2b981f305be0bb43d786c10d7a077c30d89af0cfa13d42aa857b10fa236414283070ef221345218703147e401c0e842df86ea0b7c256c375060e126e1ad8a44874f0e9c37d42c780da0374163404f809e01b2163c06d093606dc5d082c700da126c25681ab174206dc05c828506b634845ad83d7028246b433e8385284912b6036849b174206dc16384ad00da126c5d081b709ea15541ad8ca316b60f2c0a08dd11e02144628888e4895b06ac24dc37500da0d6c24d80a505da1ebc5768285156606c40288a5106de050495691ad0e0619f4aad84ac89374b3456042df86b62b0a163c35b1aed097e33382df0b61054e06f82d907ba3e5c12380bb04be126c163868f02a60ac22ccc61b0d811346313857e87032324558432f8ada02ec2a495e9065e381c32d80e504e64c4c34d84d10b3a0e04aad449b8cce097c2c880bb093509b62a4826c800f003c00340398072))))) (q (q (q (ReplayFast.packedGroup 6 0x10c02a8ac706b62adc3d782a714b90156002806d0086002c16c84f5015613c401684070c4a0e9c25594490dea1b940e881f10d761ebc079841d01a5010e27a806d0bc200b456e4031a38601b42a78753005a002c2b9819c800b02bc2ab8043015e001402a802d001600c405f82d501720f1c0d88a5103f20e6c07d91390c8219f47728a4e817300b405c40bf80aa0d5c016835b154d02e60d88a42806302e4142803100da153c0058753005a050c52540b980da153c3a9802d0016050c52140af80aa02bc1ba835700da03742f08d40815f001401680dd14a6274401680dd00aa251a002c05500da00b405f8005017202bc29c8ab3050a0f9a057c005005a4f4c18380af155900162ac817f00160a2429d839906d615ec093812110fa21fc00282628173470c05c40bf80aa02fc29d8399070902fe01680dd06ae2ad202ac0550aae010c05f4005a35e001205fc055017e030c08f81b10aae00b452881f9073615ec43f91b30ec61b5c527804f0f5e56ac525411f80aa02fc061800b283a0b542ab955910fa0c2c2bd40c3805a002c06180b92b82126a061c0c3005a034e1ad8aba818701b42a480bf00aa002c01680c3070600b406e81f905bd030e1ad8909060d02fe8e1806d0a9e002c1c1805c817300b49c140af879a138c036405d805a4e0202ac06d0016015429d854917461fbc43f857b0bc201b406e83832d010156036802d01ba095c06e802d009e2baa021c53b1b8a15ea016c00b01ba017405c80af01ba01740f78055005a13d427c8d0506ce33ca016c1ab0186010c016805503de02fc09585391a2102fe05f805503de30aa05fc043005a037402e80b9001602ac02a855103de0b2c0d583ed0b160c4c72c811f026203049f08641042202fc15a85390cfa2cf4a328cda808700b402a81ef01ba002c68a85391a260b640d58148805b037402e81ab03a62e8400581ef00aa00b4104812b01a6010c1ac8cd901ba017405580b902f6030423a86ce8413037402e8ba101a630aa0e9c0dd00ba2e8402a81ef1a2505260f78055005a002c06e8b3f077e50d4afe8149018e04e4ab78bc2817f00b402a81ef1c3221fc8d980bf167a4f4c66d4149805a07bc06e8892825700b402a81ef0312002c1d78b3a805b06dc02a81ef01ba017409581b700aa07bc0168ce90a720374675855700ba02e4005857b10fa46bc46c8149255203ec673864105b206ac92b81d3166105260db80dd00ba15440d5831304b22cc2095c4f509f2338c1b38cde805b07bc0db805501ba01745d081ab16621d6c6758181005a0cc467140c381ba017400580b9015f07cc922810e80ab0d6c0db814901860e6c02a853901ba0174005812b09e213d427c80ab05b206ac0578d5116a208243208765119a46bc22688231a2d082625380b90aa25824242930d081e116473a8077119a243c105876283a700a406e805d0302002c4fc88168293030c3ad80dd00ba060409584f509f202e40e985810291074e06e805d0172002c055855103020b2c1f68131018208cc0a4c3311aa104ae02a80c30736037402e837d01f5047e1d8828a8187037402e81810186047c095804f018504ae1048d68823f037402e8ba10187047c06180dd00ba060419883571a35047e06180dd00ba0604005811f017202ac1da892902f61bc492380c10cae073c803802b084e359a08fc3311ad1030e02a8357018606ac0168b40818706ac02a80dd00ba15440f7800b015602e4189802d16b6010c0bd80c108ea2bda016c0dd00ba002c0a092ad235a1c0c33e802d1ae501560db800b00aa037402e804f03e635aa02ac0dd071900b61da92470cae02e40bd812b026224a42d580ab0446491440c93a7005619d4aad400d8a160d22005c00d01ba017426c800a801b002c0d880dd00ba002c0168183001a0dd41ad83311acd0036006800b044e00b2006c1ab0017002c006806d03a6002c0068149056e26dc29c80550aae01b42f082bb009e292caa583f50fee21fc46b857b023e030a15dca4f06ea2dda15bc00b001a01b415b8b3d259a2cea15bc1490ae63774036800b0292178415d82b70a76470c52242b78292015400591c3056d0aee528837516f10ade2568b548293002c006806d0292074e59d804f0bc22cda0a4c05502920e6c03683b7056e190427a80fa8293002c1ad806d036e2d6c5d08b58818713e45b0405580da002c00680dd167e17845bd837514a606dc1ad8b5c8017030c0e980550a720f34005806d058e17841ae405583a6030c00581490a7601541ba8ba30fde0c5419d41498186002c15d835b02910aee03685e10186002c0db82bb0016013c1ad8ca0858f01b42f083cd0016374454581b705770d6c64e41d38186037403681d307b6178466041d381ba002c0db835b1949030e00680c303a60aec29c83070792156403685e106ba0fd443f82c70af50d7629c8307074215645d181250fda1fdc977836b11ae04fc27884f90b2e0e0469342bb83a6030c00683df0a720c1c036841f0bc22a741cd806d0a720c1c1e4835d157621d415d857c86bb01b429c830705da1ebc1ae8ac709f2272a1aec7af05da104477a864106b9107e29c83070eb601b40c081b7076e0adc7cc83310c824aa42258ce287bf030c0e9800d0a720c1c1ef8aa100da06041988d0487bf14e4183806d056e178456e42b78736) (q (ReplayFast.packedGroup 6 0x10a1f9c5630e790cbe6a88ab70aba050497742a387560bfc3738320809f009407e82e505963b14027832f05450096170821705ba42140df86f9004a14a21bdd09d258d0cd608c815a83a7074c06e81bd1abd03760e9850903a606e456a8563066a36941e08543036616245b783591a6a03746cb8f0106b646bc06980af17e61be417d8da31dce0dcc62e40dd83a603743d28da2866b1f740e942ef823a081215cc5410e9e05f441e8473107d0a9604f84f883c70e041ad831281870d6c1c240b185f620f4177883e8117022c58a81b30615022e15c8c65061605fc2ae80b101d6030c62483bf028259ec0f187fb0ffe034c3f791b311be3b6c638874f0a824bbc42885430df2047426584a1105e25dc045830b1db631c41df855d12f20cb4639877d0efe222470287050e0e18cc2e0846708a9030e18587b10162078c06983a301860ee41e683c507920fcc6398c3b054a306a061c30b0162078c0698edb18e231940a080eb05721ec42ae819b25de047445a86f902ba0c943a58e7d003d02c618580b103763122058c35906b602c472a80c28573142418541e38a1203ac09283090b1631940f18c73079a157c15c92ef119e31c215cc139027e110438e8c3a83c7129c2b085430f36078c15c83350bf60dec273944d08f5162e2c58c73065a0d5c61d458b828215740758125079a4bbc63891c306b63122145c3cd276d03ae0758a3d03660a2a075ca7b0b1e162c538828b0a861eb40758a770fc629fcb3d87ff11be0d6c7218a6d0e0627a22c7c5090515162e0de828a8b03115c2b182a3092915f62be908302e23f422bec16b02ce3f0200fc01f02ee05d47db457b93322dba2bbca7b23462b522bac031114a093a2b9c38d0adb0c4c2ca82848ad318a4175823e8acb0504018455989e20a2c0fc81ed0509155e189855586b20d221b4c0bb0cce1222069c36901a606cc59d45198ede20fa069c3690aaa14643d28d110f36344c06180d31a0a157467383bf154226cc0a08dc7235a1fec3ff91b311be381444488690c621b142e086d88aab0da428483690aaa2034682455586d2150c0618aa10a32339c1df855d1b8e1fec3ff87ef2366237c2ab8d130aaa30ac7648ebd19f9155e1b485650b111556ae88d110a8221a4aa793c28a3306f41b44005800a146210bc005042d027e002809e814300140504551800a47ea2a7c0052b1914ee00295e68a730014adb4537800a562a294c0052791149e00294bc8a23001469d450b800a3062281c005164d13ee0028cc489f300146da44f5800a367a278c00515c9127e002849e89d7001427d44e3800a324226bc005155d12ce0028cd6895b001469944a5800a34a224ec0051a39126e0028d44890b00146a34475800a318a232c0051b05116e0028b7488b3001456d444d800a3652225c0051ac9109e0028da8883f00146d5441d800a36b21fac00516c50f9e0028a4c87bf00145b643db800a2d221dbc00516710ed60028b56875f00145be43a7800a35ba1c6c0051ab90e160028d52870700146b64381800a30a21bec00519f50dd60028d0286d700146724369800a342a1b3c0051a190d760028d0e8693001461c433b800a31b2198c00516250c560028c5a86270014623430b800a31aa183c00517f10b7e0028bbc858f00145d542bb800a2e5a15bc00517990a9e0028bda85430014601428b800a29e2142c005157909be0028ae684c700145644259800a2b4a12bc005153d093e0028c04846700145314227800a2fc2111c005180108460028be68417001424e4209800a32ca0fcc005151907ce0028cba83e3001466141ef800a327a0e9c0051b3907460028ae2838300146a141ad800a2dfa0cec0051b1506360028d7082f700145c04153800a36da0a4c0051b41050e0028db8826700146634131800a31ba095c0051b19049e0028d7a82430014678411f800a32aa07dc00518a103761e6855f0ede23743fd8e43033e1c0c0e040d3800a342c2b08aa10f4a1e6c2818d111a26150c2538e7506d1030e00281b91a1502fe00280bf0a1235ba05fc0051ade150c6b980050eba35ba05cc01508be0a6a05ac5cd26b102be2a387a50b1101b63ab8759005501761b6933a80ab27e490b404f81763ae2021c5690aea010c137843122d9010e21e96448063001457f402d8e22188a005c5630a69001e2ad8868800b07bc018800510ae002a002c06d0062002c16c802d00ba037c02183a100aa001409980b5020e00ec01c864101f613c40034005805a01542ab80430062002c036805d02a6037c02782d9000a338c61383c105420dcc33e88d91eee21a41bf824f0e06556c05789a10c7502be079802b0c361aea02ac00b00ba00c4027800501ba342467595c11125010e018800b00da017406f82d9000a010c09995c1016a041c01c8663031a33a2021c04f00da14a46834031808606c40168031008601b4002800b20b219f415085490bc20e0c6718285199d010e0028b3b006200b429d806d000a0c1c2f08d04806300140d6402d800a00b40058043006201b2021c02d000a2a82018c04f03e62a72002c005008600c402a806d001607cc03684f10e62043c00540558062010c036800509e213d427c87310bc23612018c06d00620014005805503e6013c1ad88571ad1015627a806d0bc236ba021c06d000a00b400584f509f2) (ReplayFast.packedGroup 6 0x46bc46c855f0e3a068409e834c80e701cc06940cf81a606c4039c35b070501a61ab849c809b06f40064041874a4c1201cc1d102a60ebc0698069084d003602081b1009a00c401c800d0e061c5c38e807306ea506c1ae4073836e08cc127830700d31504145404d83620f44026806906e22262034c7f5075d01360ff820f07a20b540db8039001a0104a0e826f06ba0494aa587ed0fe21c4438d871d121646bc3f5841d02563bdc0a084f7018e05e415880732af21f5a01cc09f001a0a840d881ad283a1c5c0a1400d807206f400682cf044500e63d782d507ae0d82006c00d00821a540de854e801b0b54026803907de0032005c54508ae002a01cc3d727c900360de809f009a06dc006801100d200e4067820f0155033e1eb82d5009a164a055c2a1057608cc2ca8226809b0aa40ca403985aa003400885a70102013416a83d705621fe4055803b007200fc2978ffe81570b54083404d801a00442d38069037a027c16a81b7008203e415780ab04da08dc32086a52526013415082ef046502ae0fa8e79047e25d4244406987ae0b5412385db01461fe48e4827d12464384067400d87ae0b540db804100d20dfc1818301026e008415980ab056226244b480e7001a028c164400d837a027c06b80ff010a484c230800c81af035c35285a281cf06f404f939d0a5e09fc3b980d78afa0a8415d864b044d01a616a8069037a027c0d8867d07ae06dc020834b069a083c15481390cee0e2c3aa80d701ce1b5c11981250571035e1db91ad06b901061d181b7037a027c020811d01ae25040748135055209c436b82b8826b035c4a0821b026a3d0206bc0d7068e09d406b804105aa39ec1d182a90e5e09c610c82fb064238541c740d7808206c41eb949d0e3a01bc94c404183620e8c02082d507ae0b2c06b85f90c020ad407c85f305a5035e1d182d505f60b2c19186cb29ce13b41eb90ad0fae09c406b956285a70bec3958601293a08fc1ce42cb8746403c27682d512823d0410c821b21521634154813585f60b549fe83a304e20bec16a93fd03620f5c2a99299026a230215cc2a1256a08ca13ac2fb05aa4ff41d183d70aa6226c10d827105fa25ba138c2fb07ae13b4807832329ce42a437690ac84030b4c87641c58fca24e402491b4829b150c97c412f9f9e05a47df412386b20d6c259410d818607bc1e5818c81870f041de81328137030c0904099884203ca01ec1b1007a03846f7809901360d64259409b83620d6c01e409981321f1c19c81b1013600f204cc0e1036200f46f7809901370d640e0409981c202646f7945501360a1c969409b81c237bc0d88528813302640708def036200f41ac852909c6070431382eb07ba1a54a1f81e7089d02660d5809f036200f409480e11bde14dc1848271039209d415c814d0512027c53e81b1025e20f441f88d910661fbc8d995bf0132135c2ac881b0a62096204cc1c5295621447028889021a048c2e086c701320d243e686450b3d02660e2881b0cfe1e34100889f0132026c98842b9836203846f782450aad09d604f803483930d64242414d836200f40d580e11bde0a24138814d013e29f4097883f236617845ec93c30eca17040e4855904b10726363812f107e1fbc41e8821039214dc18494ab021a09d4340867f0f2a0d643df4275853e0afc2aa427182fa072e1ac84d6829b027c53e81290a6e06c4419883d025f255c2ab41298ea21d3c0a140bd832612c4094404f8cd21c4a01ec1ab0706027c05f856b03060a1401e804f062616541f0838c809f108c054802501c2013c0518021020e01f4153404f815200941c1803d0d1a19f404f80bf050a013c0c680e11bde12741e38011029a113c1bb836d06f2506408e820529564ad432087ed0dae09fc46c877b06ae1c0c1b580bd121900f60708def04e207bc1c18285013e02fc82c8f1d025e108c9c5845f050e09d40128317039612641bb836d06f200f4a0c811d040a190435d873f0e6612ba01ec02501460084083803d2555072e012814d09c2072c0519475020d09d61c6809f0ada02fa138c383013e02fc34a81ab1f2e4c942b940b1813e02fc14284d9071a1654189404f86720e0a01ac3590935009601281b905ca0b7453280b10766013c17281d3004a06cc16582e1006a2d6465087a5079214fc2a387710dfe203406993b71acd00d602782e503a6040c01a80b1004a06cc16582bd06b6034ca2b898d06b6034c1c983e9107e1fbc39a811d06c902c6172802503660b7458082dd05ca00940dc8a6505c20b741728bdd05ca0af416582dd004a013c5d683c903a614fc1ad80d3072600d408183e9107a20fc8d787ef2bc61cd408e8271016236ba138c3ab236e16dc36b832681631be48da403585ca0b741658bad009e0b941388275004a06e416e82e1006a02c41ad84a08163009417082cb05ba0b940dc81b3009e09d4138803507e616142c3898d03a60af40588b83149e14f491085b7072e20fc233876f05722ddc2ad879b170902c61ad835901a6301c5328bcf0f3630240589220806b06cc0828b59157e115401a80bf0a12074c23987fb2bc620346b344738a8611ca22ac1d30a7e06cc5ac85870b0a11543fd87ef08e63bcc05f84a1aa5e034a239d1b30fde14fc0bf874f10a23814233876f051e359c250855d105d1156af18d670842105c90b8d550ba6))) (q (ReplayFast.packedGroup 6 0x644062809323fa1a2412a815d0582134c414882b10de218c88984eb093e45f2049c6bb05fa024a048c02102b2024444e801e8277139427484768127067406940418046012c72880410276008c0258e5100aa110c2ef860303b2007c011804b1ca201040b98092833b0d6c1ab8d1e8127394403880211dc6024c25392f48083038c01185df0096394430181d900aa110c2608543097e153428d801f050e012c72886030bbe069419f819d251a06fc36a88af005601040fd419d85560d0c14341918d763b14003413b896e4cf200fc13b003d05ce08c933c80fb01f403c802082db1ba47ea40f181e205dcb174169ac7a05b40b481731f9505b6849907f02da3eea021c04308a6026a0c7c09f0307158c0c1415396b205046b3413b82ce05bc0b58fbc824f1e9404f40f19fda05bc7e54011801e004446d40df8cfa541a03fc1b3007a01fa067c0cf06b2135c1a48595095901fe70f81b3000e0b6406f80f1029605440d393250d2a412c09d849508be4e2c34e9365021e1174206807f189e11ec09340f18366001c82189c3021e06ac0d9800705b2037c9928695209603c406289c480d301a41b5412b875a0792093c4cf0f2e38aa090c5490a820e843f791b3051e0644702852b29a5039e27e87dc8137039c04d838502421d346ac412181ce026c0908d570136039c0e083848243039c04d812116a20f341c28d550f5a049c4068d50824f134c0c781530a82026c07383850f5a0cbc9db811d03a2337a090c09b01ce06cc1c240fb85b60784a5040e7837a0034003819d0ff603ec01981b101ce0fd49f7812a81f70034003818f02a604840f8954b0fee235c07d8595024e067c0738217031e054c0f8854102420e6410886270a19067e1ab812081f703ec029835701cd0676003818f02a61fbc0dd8121024a552c8ad819d0a7e067a0ddc00d000e063c0a983a300660bb401c86211bc9067e9378126825752dc095418f8372026c0db8384827b129c9a1411f8caa1a1435e409b823e026c0cf87ad031e04f404d419f823e026c3a68d90831f20340dd41838f4a1cf208fc11f02f2060c08f88fd0135060e0c1809b023e06e43d6818f1b0e05048d68beb0cfa0bac785418f82a6047c2a0855f01361eb41e085430e7a1424291828f11ba1fec721819f0e061d1436b81672569060e04d811f03661eb41ad8b330a121be43a5862715f1047e08f8d8f03ae026a08fc09b023e2d941ac80e717d20d6c06983f7031e32b208fc1b30137026c0958183281e001a04dc11f007a047c1f283590136039c17d83d90632126208fc09f033a0f041fa835901ce07d4232821106b6371c09091af07ee20f408f8957000e03ec3e984ff02a507d61ac80e70e3a0f9404d8211000e189c1e941f1813e06720ebc3e503833b6c0bc80d302f20d6c6aa41bb825607040a981d719ee395407381bb06b235620ebc1d70382054c0dd812a838307046c9812b1db633dc8e181d786b635620e0c12b038206f46ac41c1838236220e8c5430a12068470441c18256070470288cd235e59ec33941c1825619046c887ad03be2fb20c7c395051a063c0dc8152831f157c1df83950a8213fc0c78167033e46bc1b9800918a5068628d94c682f31d6c0bc8837007105e60bc809e83370a9c1ad82de83070d6407341798a120fe20a9cacb0012098a09ec359065a039e252813d1a2e054c2a180e70a121f8c69741538366129209ec1bd0949039e5a184a507820d6c6688bc71db634b41ca80e7119654c48d691af0cfa054a073c4a506b6334476d8d2d072a2f1c1e080e71c86504c381867d027a04e4a9891af02a720f41f482bd045634aa073c4a506b6334476d8d2d11ba237c3f787ff2a62059ca5580e6827b11042524135a0e61052074c48b0299039e0dc8aa881bb014c01c40d78b3213ba050c0a10719033e2b983a680e70e541cf83128073027c24d803906b20e9a01cc039013e06c40d64039800e00e401a809f093601cc1ab836680e7027c150809f09360f1417682e90286157c9f787ff11be189c37c93910d7d00d604f8035017d00e604f849b001a0d6405f400d8f5e001e006800706ae0702006c0d300720e8c11182e70da6054c03982a5036e06c40e883af074254c400687fa80e7001c0e0813f01cd0036152854123661d943f78851000e07041e2817f0e9e38fc178882d04b600341854039800e07041ac8382801b00941c4400780e6033c1d780d702a6157c00681f10792001c0db81d1054a034c14c803881af0a9400381b703a2150400681f1019e0ebc06983371762109a039c00700e5033e0678007800e39540e84007800e04d41d74007854a035c1c182fb030650b4213800703e20a74185859501ba03a41e0836302a503a606b8383054a060c17d942d084e001c0f8829d0616165406e80e906c60beca16842702a6156c298877e800f035c1c182fb077a03a409e87030e2e001c0a9413d84460f6491181fd1e5a05440a580d707060ef4152813d061616541b982bf048a03744108531053d04f601280a303ed03a615288dd11b203a209ac0d70336099a074ce3f06e60eac18540d781ae1e7406b83a3009a075c12940d781ae054a073c1b1075d035e15281b70362074422283ae80730a943a780d3042e0e6c06783af02fe01cc1e781b7009a07440f8954b079226543f681530072) (q (ReplayFast.packedGroup 6 0x165415f820881af02441ec849902a20384055803d08ea156c31386bb0cfa1dfc46e925d0fde487c0ac40c98a820e4c0be83e9236e032441e85c1038e035c18a84750c861f148ca40d787260fa40be883d038e15048db85c10b2a1914122844d1066465436386d8819701fc07080ab007a41642d3925d020e056422380050f021222051c1bf00fb0f6403e80ab015212640708151029611b4051894b020d01f61ec80ab0152126407081510296028c083807d03350326104957d0a150266003956b037d008e27d95e3083d00360068285039600340df802301d602a405583d901c212640a8814b0146041c03e823280470034142802304de0f0404f8255013201fc0fc855912ae096441e88d9007a416406f8458804700340df802309ae02762b8831f000d026600681be804700341ac8284801b00340fc807f07ce027426b809904ae04fc1e8809f09e2008c07680eb015637943ce826f0486051c8d688cd08b219f4a0380e324e6096204cc09d06ae135a006c00d04ae027c278802301da03ac3a7809d09ae02640d883e681330bcc12283c302fe0584ada84590ff6009c9f7826e801b02ac04c800d1bc902661ea826f03620f9c01180eb048a027c27880ed0156027426b81470986116446694a5280e001c12c87af0132035a011c02300ba001a011c023013b001ca5b826f05da1ebc119809d08b2156c02681f90796189c0d8887b07ce1afc3548f010cfa1ffc46f946f0da1027631382ed00a20dbc3d783cf013a1c740ef834d06961d243a186bf208e14ba059c0cb01920a54059893483b307ac0fb41d781fa040c2c08eb88247048c03441d585fe1b9c1a041c1a0ce067c82e41a7a04a40bc0cf902c8213063c49940fb837202aa06ec1bd015503563a18109233901861c487fa8093010c024801e80bb1ebc240805301aa06f407d8517006212043d7805301f6145c1718de5036e0ddc981805d0caa018431281a680c3120417187af1bca06dc1d283791dde03ec029851700ba06f406e83b906ee273406a894903aa121426b855f03ae0704030811d04fa4bbc8508551086e1d120ebc2e30f5e014c24080fb0a2e075a0eac48105c61ebc6f281b7074a0de407d80530a2e01740de80dd06ee0ee44e680d503aa075e4a592c0834f1d2c3a481a70d7d0756777813f1292145c0e0811d00c209f48508745086e128c977823280c31aac1518913008501760de80dd139a014c171805d012e0adc119824f00c221420e8d4a50a0903ee3d783a505c637940de80dd036e0ddc4e680d500a6120437c850101f60c8c2a8811d046652ac3f691af026654c401841c18646007c373815d086e529c11a417b97062ba41df957c829320f4b0b40ab81560bac0034131813e02fc27d833b0c1213c2076c3a1073e03aa058c1310b2a0522055c007042e009415e82ed05b207040e881bf016208cc04f80ed021a0a8453e83e9107e1fbc37c85410b6e52ac4288641023a025c1928e912a5a02aa099c41d02f6578c09941d1a10a085a0e0c2ed0a5106ee3539292834f1b2c20041a5807e04d204dc4350135067e219809a833b10c404d4197885e026a03ac0750135064e21d809a832313dc04d4173887e026a0b6c43d0135058e21c809a82c30f1412f415985d6271208bc0830ad1045603681d88227152c0b640b58d4602d2080c0251241039e76d809e81b7012420a84b70ebd02de1e581608167070c0ea40ad804a02ca049c0170599023e84e867680e317bc068402781ce009a02ac42d0135009e01e802680970d6c1db404186b60922013c337129d001600282ba8047135c1ab82568037012c2ef802300e2180c728810100aa0764221804100360a1c083808f004e09ac10680b704ee028c50b8301003e0d34b138221037e158c22e889c804f009c04780230096394408080410bbe180c0ec810700360a1c73c8093036e163412880c48127006c73c85df0096023c02080231ca2015408084031ca2180c0ec8107088611740498193113a158c2b781be8127007c9469224812306cc00340278046012c7288055020201042ef860303b2041c22180710806169c23f8191004e123c23e408f8046012c7288055020201042ef860303b2041c00d8287088600ac0478e79272a43949468345015a007a047c4a9004609ac10682770c46285c262801e804f045408c801e80370104011804b1ca2015422180270bbe180c0ec810100e2083c0498113011e0aa4156801a811f177c02580231ca2040402a80410126044c013820f0c060764038807f020e14cc13d8417011e036c2d6408f9ca2180c0ec810700fe083c221807102c6031417e808f012246842b181be8227394430181d908fe041a00dc107015a012c00d801e815b012c2ef80230636064c0fd813704ee044a049c0230bbe012c72881010082180c0ec8107022e008c2ef804b080639440808055004e01041078093055a0aa4221860303b201c400f831b03f609dc08980ad026d045e01185df0096100c728810100aa009c020820f0126123c08b815908fa139416241598046012c72885df0202010430181d9020d045e01185df0096100c728810100aa009c020820f01260ab4154860303b201c400dc02300fe041c08b81590716006c13b819681270a24221842b1ca2180c0ec80710d76001c2b181b900fe041c0de80910036) (ReplayFast.packedGroup 6 0x944c7862703be1afc43d85af061a016409140cf8006048c0df87d3000d00d6463800f249d008e04f802306ce0d6c05f4023813e02fc01a8e550045028600181be807b0284001c003036214a40018039035606c401e8147000e027c07081df0e7616f426c80ce81c3048400386270d4a0382090c003007206c40038627028e06ac0068025013e1aec32081d920b2033a070c007004a1aa436081470df2000c03f809f0e8656943c384d90cf100f6001807f050e053c0a5814703620524003800300fe009408b8239047e078403c8151007a048407083590a22138c0c8925d20a504860018039093a112c1898e3706a623741c681ab024105460e4818c829f06c40018528829706c400185290c4e001a0a4d3d5000d051e0d8800302450486090800c82871ebc31386bf0d821a54346814e81bf050c1df83bd0776037c6f9940507b5050e29d80030a6d04c6091835b00060eda094c35d06ae121208cc5470f52162207bc0f702323d4c0b98de28233064c0b18dea81ef03dc6f340a5a49e0294266410d8abe1a5a06fc5030006138a064c1b7001902c613c84251cd1028629c853b076902761ed8357076d01f603e8055033e453a03ed14502c64522001c09d0362001c0bc807d0006028403f80b10356003406480df0122078a064c33b057e13ea058c07f021a0284001807d000e05e4058833b09ea55f40d5800c816301fc08680a1000601f40038179025220540d5800d06b602c406486b0820b03cc10a840881431364003400380fa001c0bc812906560e9c0d5810500fe043426c831303de0914006854102fa01cc050838d2d2e192c3f687f3293220cc40f86c704d217242bc86df00060be44584105800e13640038179074e003403e8313071a01fc086830f03dd040e1b58809074d03f61ad835c81f71e6431383f10d7e1aa4ad281b481d300941fe40dd836a245a06bc249057e0e02065c0e924b902de35d800681570db4944408f806e1012037cb55027e346a012c0ab0012051c05585090a26023c037802505a22fea012c06f011e36bc15e80d700de023c07d8025019602dc3e083e9107e46cc0af815903a5032e037808f01ba02ac0048d66811f032c04740eb82da03aa065c0cb0f5a02aa075d09702ca432a065c02701ba03ac6ba80251892035c5ac80cb017e02ac07d8abf0b2a08a40e940eb815606e407540cb819602ac2b080ae81d7009405b80d7004e032c0558561057a03ac2a184a7119e03f4b0b883d107e39d42098dba81fb2e145c1851927f503ae01280b701ae032c05582bd01d6293cb0b883d107e46cc07e81d3280e144c09840fd804e087c57540f79e9e05b47b640eda01611bc86940cd9c0e125a065c4fd0155023e40680aa80df01bc00480aa80df02ac284810501da02ac07e80cd011e035c012806f210a032a037c0e70b460504269806f02ee3f42037c06f07524a6408c86f9058503b626980d7019a023c0a080e701fa02ac08181b9028600942d1806f2532032c07b8ff4819703f406680e7011e134c01280cb0aee59ec04587fb0fde03b20a1c0250b46402486290cd08de074a085c47103a503f606680e7004a02ac28486f90286040c07e810a828702ac2a2810306bd042e75c81bb1d8903360a480cd0216051c055802503ae168a085c0ab02063ae407d80cd057a023c01280dd0292042c0a1814709a6137c6e387fb0fde052a066c0ab037203320a1d67b072a050a066c0cd028e0b4406e808f0292042c5f081410aba0f340a8897301a5054606e8abe8297022c55f80ed9d92074a066c35b01a5023e04780d701f6293a047c4d30156023c07380ed02a2052c08e85430df2382425580cd01ae0c9411783a9003d052e1ac80d702960b44580414b81ae02ac15e81610fde20fc0a5416181ae52ac5c141518a1202aa0a5cb8327f62d2c196968881db035c06e8b58819b009408e86f92485023e0c480d701ba023c4d58af6811f051c05585090a86035c01282d1011e158c94b8159015e041408185a30af603340a881911fea45fc0b880ed09ba4262047c2d101561424012808f0c56020c8ee8e79081608f42b18603050e171407e94e30055023e0a380ab0a12134c0c8808f0a26052a047c0d7020a06a47fb808f02d6433a0acc1d70155054694b862b08a610342fd848b083601b435085350c7a12ac264414b85a2035c01280ab01fa040c0eb85a30af623248379037102644da0a4c1830155051e3a680aa828746bc0a4413182f631c2095d1b1049903b60ce819322dd035e0d980aa819703740128c490a3e074a061c443097604d421440b787260e4407540a3814645cc8c3819d1ff1028e051916b03263faa051c05501363fc204cc71d07a5001600282a6812f025c2128474812f02ac12a809703e607b4838844c812f0bec1eb80e30f9e0fec34a943f04324d9447a812a812302440df402381320244051800d067606b40a180230ace025c27d89570c1220f447b84f48047008c04bc3f70541008e27d8957107a46bc011409181460264094800d072605f41ec807f01220cec0a184fb02620afc4ab824509ea20f482c867d016d024603f80c307b212640a5815101c2024401e82fb0a82032c04b80d70161025e2a088470b6e025c00281590631035e04883d9093205440a58541019601fc01e83090c82032400280d701bf)))) (q (q (ReplayFast.packedGroup 6 0x1417d930301520084019830d0dfa1c4418240338c4a001417d93030756000c01280b70caa073c1a7841925324ba40154031805a00740098419043900b60118005004a252c17d9303000a004c001837b010a018c1a7871b0e221472011d4a5000a0bec9818900800b008c0068005007a000c13340058046004c006801d000a000c0128799004e094c0394023801a004c0cd400da96e00b40098003004a00c40068139027e06bc15b400d80261ebc01280230d7e003402e83a31bca0ddc37c8340801b004c127800300620f342af800d013e0a8402580c8801b004c0018031013e0a843d7800c805b1ebc0098003013e00b401c80410a4e0a8401882b70aca128c006c033036e0b7c4b9800c8083007400982c680731ebc01280230d7e004c30d835705be01741d18de50df20ddc8ce402d80260c1a011c023005a1ebc0098025007201741d18de506ee010430d86a303aa1412020c0130dfa035201cc1b7001a004c016804b007100b601187af003a004c01283cf006606dc006802d207e04e40098003013e01040928031049e0f3425192ef0541010600982de805b0f3c0128051005a1c6c0db87af0066014c468821d291a0d1c00a800f0126041c00f8155018900b61b7818b0bfa0d2a011c01d0026009401183cf00a21c741b7818b0696055c46840238f5e00b4351804108d2008c37e8742808300b431a87af004a027c011805d1bca19e4a1985d9008d00b601187af004a1b0430d81d0804706dc00680390026012a00ec041004a00741948857007a013430d869501c64e2c011802d06650136012801d21d9012e0018031056e093c08682de8083007401284f3021d008e01286bd0e7202da00ec013040e0fec10d804d280a008c3208013003a01a42e280f3008256f429e82268083000c4668031004a556200ec04d280a063400183b507f6086c01180250b8a08d407983130a2a0e32009c01d0f9e004c1f28077004601a400e80df00da19043138025013e016438d8215069e04e402094330812012c55888cd1c0a41c4006404b87ca01a404680788083007402c821500260f9403b802300d201b432080030cce4b4c020804b10ea56f41ad853d06f9016600e806d00b2171411a40918c0e225c430820a80b3024400983e500460074036864106b6059c102800d012e016472a813080b3004c1f280770046037c034862727f620fc8d9883d11b2016403686410b6e143c43486c50efe17ac29e801d065600940a0870b117a22fc9428861070e082c8a740978122004c1f2802300da19040b38205001a0d6c00e8e5501ad024600983e500ee008c034801d01be01b4320835b00f2035c17d808d2a621fec8d987611c0a1b5c91c800c811b000c19882bf0a0501e61f2802300064fec2db86b1107a14f400691af2a6204c483883de80ef134400ec01307ca01e2009c06d004a004c00e8077007a03ec386939480ef0074009803900da189c01281b705d20e8c24087af1bca0034ad286bf0d520ddc33e86fd0e860c8c03b811d29561fbc46e87fb00061544099953107b6542c22d401d802600e403686410c4e02343d781b7001a0e842a08091003a1d0c36b8767119a23548d787c92a96025a00ec091004a189c3d786a90d7e01b42fc801d273600ac2ea85010979025e001835d09664fbc1db401d804a1c3c0a180030aa2024401c81b7001a189c01287af0d7e19f43bb83b9013a128c4b98129096600741ba409180da009436980fb06de1c34aad408d802601e6313803d0f3203a2009c06d0c82027c009800d00f21714081806d0c4e009402987af08121afc870852f04821d0c9ad874a80f301e40098003074606fa03cc013001a00940368641013e014405f8205023a22ca009ce55036e000c1da806d0c4e0094009844b028217142a6857f031a023404881ef012e02a4330865507da08c403c80c0812f19fc3408003076a0f3404f80bf06d60e6c0bf874f00da189c0128313020a09141c69407119a46bc41981a305ee0bd40594091804a083c48d840880db189c001802503be02dc3d787990cfa008c01e809700da0ed40c6941311ba1fbc009800d2a9602641b5406d80da025c0ef80130f5e1e6401e8003013e0244025406d83be1e643d78069007a025c38e80230c4e009405b867d282623748d980a100da4f0a050c5410026003204bc1df0f321ebc3138025016e19f40468069007a008c0018695012e116c2ad80df03be1e643d780690c4e009405b867d0efe23843e580030a0600f404f895702620cc43e98090812f000ca0988df0ffe06fcb3d835b012e0dd2046c003076a0634132844a80db1b5c280874680b30094b1487610a1e190402c4069807a027c07e8e55012101663bf867d016d00f6294803d013e1ecc05080590fa6048a02cc0a10302027c01e87b30c4e000c012805902460eb403483e300da1aec34686870dfa0cf2036c02503ce027c35294332b4a01b41438679022e08fc22e863900f2599c06c90f480d30eb43138003004a027c071869521da03bc9c593650b5e02f49c6819906660234b0585ac80b302848388122807b000c02c803d037e3e64003403d800606fc02c803d20e201a201ec05906b200f2039c551062100f60118073007a000c1ed84850692157c06784e3057e255c095883d04061542067c98f000d016600380cf013e) (q (ReplayFast.packedGroup 6 0xa407b889d02d2006400780eb04163ed47ef8ff310ba211494f400f82c6064c097400b830a12ac23e4007891a038c06c804701ea009403580810926002c009801d0006010401980290a6a227404c922b09561ad40728021000e02b40c886bb006232f2005c025002a3f8c6f48de701ea000c249806b1fee003c46486b51fbe0364149803d242e4874255800a801f00546f48de7001d00560358013002a05b4017803b0d6a056c7b78041095600b201dc0f5004a01ac0408003091a00ec2e88521013100ee24680f5004a01ac0408f6f013100be00a80f5004a01ac0408003005e01042538718805f01ac35a842901d6168402380da802b01d407a802500d6020424980031ea245348169181002a44b4033802f092205a2017d17f1ea203d4012806b0102000c01780770276001a017c04100d6004c19a802c802b3d44464800f891a0262001c015001e000c01780ff01f2400c82f906508d6496c0e9402f802a003c017905f20ca06747da402f8006005407a925b0092028a00ac015005e00ea00ac015001e01540c9802f1f66017435a402f819e00560078043002a00bc02a816301f24182017c0150086003c07c81c0802b010c007864f0086003c07c906d032e417a007c015005e003c052402f805e003e0078003002a03fc92d8049800e042a017c003001e429404b8015018e01a402880ff016a042a007c0c7005e010c02e80430bea00940068107085202c40498041001e404405d948f006f25d402c402f805e010a00ac015007601540c98043006e05bc7e4403b808603c401bc5f500ba59ba00ac015005e005401b817500a5005601b8015004a00ec067807d00ca012440781110042021c02b819f00e2462202bc03b00ca04440108087002a45a42f480d0809300dc024816f217d012601b80cf033e05bc8634037819e058c02a80151e723cdc03280ff205202240a280b322e900be26680a90e72028200ac02f002a00dc024805502c6033c8944049806e44940cf80cf225d00de01b912501363f7201bc05503263f6a00ac0370092058c02a8003002a015c2fb822d2aaa18b202bc17521210056031803b002a3ce479b816f1192011c860800d00ad012601b806300922324023800d02ea014c01d816f1ca200ec03c819f1eaa015c863407980763cbc85f805789ca19dc020809c80a7423c0cf90948093000c02940378182010a017c049225a232405e88c900ba08944648f4f1ea200dc86284e5001603fc04a802522ce172c0d3811b005e11c400380a4806f02548b385cb006e070c02b80ff03b6069c93380891006202c3c5932f2211012603c8197033a032406a9135016e0894885804901fe40d206ac079033a0324067c05d214901262e5825d009103260218fdf018301744644079a24e232403c80bd80ba010a03cc8c9004a451c001822521f601748b68079050e03fc92d902703a638342388295000e035c8b887df252d01e6012914722da089487d82891c1a16e2029c5f7045a0054316803b2aa900560319332800702f400a8023019e000c02680530d5e4de2001c36900f203d4464804700a24dec02c83fb00060c7205ec00f002902de01280bd032e451a00ac04300ca005401280ff010200a4053800701661aea053c047008200ca052d19122e6065c8c34015808603fc92d400f801a0104012805d118e429435a8047002a003c0838033018a001c39c84c7014a4e2c053824b0be1017603b873900b900f67d78fd71c1a3fca018d09d18ca359c15f8018805b01ac3c1933c8023284c05b4007804a03044758065007a00443208001005a00c40038029094e0324a3a809d001a1cbcacc40c1807a00443b480d50062001c01480f700864c2c25a80dd018100f6008876901aa00b40188007005200f407b8043261612d49a180dda67a1acc083403d80221da40328429007a24ca04ec53528ea02a422f81e88023035400380110b42175c021806500ba10a2024c46b005d004606a8031000e0374352809d01be010c8e280110091037e47580f92716131a06ec0d5000e035c02191c5013a003c084842881af019407c81090852063c3389359125d035601685cd0d5e1ce40938671016a18dc06a805d05ad03562e691c5013a003c46340cf8046122424186af0a4a00ca065c023030e471a060c04d0181032625380a881871b842ff8114803708fc00d82408183010409e40bd80fa455a001c119000502de06180028167032c00140b18a26000a057c1a5000502a69a880028023004400140a18342000a04fc135000502760e2800281330534001400b8016000a04bc8cf00050236720800280f702bc00140098012000a03cc79f000501de406800280e725f4001406d865a000a034c3eb0005017649c800280b33b1400140539bbe000a028cebd000501362b080028097141c00140478ac6000a020c543000500f63d6800280731e6c00140338b12000a018c585000500b62c1800280471514001401d837a000a009c1b3000500360dc8002800f161c00140058a12000e0038013003a370c0168013000a008c0068003090e00f406381950e0615d2016c0250026001401180f5001a000c0df83b1050602c40804023804600140068003004a1352011c00d0026066c002800d004a008c01e8799023e0a5c139939501b9008e00280251296008c016807b0062) (ReplayFast.packedGroup 4 0x400180070bc21142003c0030002001c2f080ae800f001c0018001007e0094253806500260214014800b242e08e2005c04d00ca073401f840f0196030c46091fc800f000c000803f00c60214003820f00fe003c8fe8213039a089401281150bae08049cb801d01fe12c41408029004202cc096800b03a60984296816302de03b2007c0030002018c00381cd015e008c07f80290199002e01286bb06a9001e001800100c6073400380af005227e2003c001000600fc0318085039a01341438215022a00a405c88c10e3a1b82000c003004a001c083800d008a4c2c0238029000216cc2119217013e493c20a829b0172122c06280ab1f16002c1208dc28017000c0038025020e01140008047005216cc04f8423082a02e4010829b09164c2c90b812d249e1aec069801d04765542000c003004a001c0838045000210542d0966f003e00940038107000200340018045082a16842149687002e493c07b88c9242e08ec02380292616227409b848b1eb61aec005819120a62eb2005c23b17f500064648003004a001c0838041008e00cc014801300b202ec207800b0bf60ea400787390be21ccc11b8e79003e03c49ca80db005618bc000819302de373a000c0011e223de47be8e471dd63a642e0829100b5003e0018025000e041c23c8463008e))) (q (q (ReplayFast.packedGroup 3 0x430c7588eb307fe3f4c0c9801a800f007c01184630016430c7588eb321aa05b40b18fd321a212e49ad800721b6437486c85bb0bd6024200fc04b00a1002e005805500370014868400b8016112400d400b80e6002a00dd0d100e60152001c0a700e6000c7e9816d033a435486180770069000e03980032186002c02f90b1003603fc806401b8b9611ac105885f23d2023a00cc0050002020c31580250036010a00bc1dd00dd005620b80008023001403d400fa6f6496c04680f5006d002e864819721a9001e03284db24b9000e032803f00210006003800101f2000c39b80588007000c000803f000e10542d08350800f) (ReplayFast.packedGroup 2 0xa005c00b000b001400a400b8002074c29f8007077e0094005967b276e1fec06987ef01ce0064764808b00c2301a005c01917f5001e009800900322c02000c00b000e0004025840702261064027400b8002002c07f924480170004203804b001e010a003c411000300140004003a192000c003801f0016)) (q (ReplayFast.packedGroup 1 0x600081d30a7e011c0058007003a004c01283cd000a054c6b39531276e1fec06987ef00223b2405f83891891000e00e8013004e01b401c801702ba) (ReplayFast.packedGroup 0 0x48001001a006453240018016007400080031ae9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40692 : (runProg 6 (evenMask 217) (s40692,get4 s40692 0) p40692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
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
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h64 h72 h76 h80 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s40692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z6887,(R u1 Z3 1)⟩,⟨Z954,Z4570,Z954,Z954⟩,⟨Z1735,(R (R Z5408 u20 20) u56 56),Z1735,Z1735⟩,⟨(R u113 Z2616 113),(R Z6028 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z183,Z3760,Z7181,Z183⟩,⟨Z1144,Z5102,Z1144,Z1144⟩,⟨(R Z1971 u104 104),Z5516,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2805,Z6224,Z2805,Z2805⟩⟩,⟨⟨(R u72 Z391 72),Z4154,(R Z7539 u104 104),(R u72 Z391 72)⟩,⟨(R u93 Z1292 93),(R (R Z5204 u20 20) u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z5624,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u106 Z2992 106),Z6444,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4365,(R Z7799 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z5306,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5760,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3237,(R Z6650 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3536,Z6975,(R (R u65 Z34 65) u97 97)⟩,⟨Z988,Z4687,Z988,Z988⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5432,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u124 Z2668 124),Z6080,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z267,Z3811,Z7285,Z267⟩,⟨Z1172,(R Z5123 u56 56),Z1172,Z1172⟩,⟨Z2083,(R Z5538 u56 56),Z2083,Z2083⟩,⟨Z2835,Z6274,Z2835,Z2835⟩⟩,⟨⟨Z465,Z4202,Z7576,Z465⟩,⟨(R Z1355 u92 92),Z5225,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2317 109),Z5661,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3038,Z6484,Z3038,Z3038⟩⟩,⟨⟨(R Z748 u16 16),Z4430,Z7846,(R Z748 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5328 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2506 113),Z5810,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3299,Z6694,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,Z7082,(R u65 Z66 65)⟩,⟨(R Z1041 u92 92),Z5060,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1842 u35 35),Z5454,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2734,Z6132,Z2734,Z2734⟩⟩,⟨⟨Z292,Z3854,Z7356,Z292⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5146,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u106 Z2180 106),Z5576,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2892 u104 104),(R Z6370 u104 104),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u12 Z519 12),Z4250,(R Z7626 u64 64),(R u12 Z519 12)⟩,⟨Z1401,Z5247,Z1401,Z1401⟩,⟨(R u45 Z2339 45),Z5697,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3099 124),Z6556,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z830,Z4467,Z830,Z830⟩,⟨(R u29 Z1557 29),(R Z5350 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),(R Z5951 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3325,Z6759,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,Z7131,(R u65 Z116 65)⟩,⟨Z1111,(R Z5082 u20 20),Z1111,Z1111⟩,⟨(R u109 Z1917 109),Z5480,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2773,Z6178,Z2773,Z2773⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3886,Z7491,(R u103 (R u72 Z335 72) 103)⟩,⟨(R u72 Z1241 72),Z5182,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u99 Z2224 99),Z5599,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R (R Z2972 u42 42) u60 60),Z6404,(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4306 u20 20),Z7680,(R Z563 u76 76)⟩,⟨(R u29 Z1472 29),Z5271,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2409 109),Z5723,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3180 u64 64),(R Z6620 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z920,Z4517,Z920,Z920⟩,⟨(R u93 Z1595 93),(R Z5372 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2574,Z5992,Z2574,Z2574⟩,⟨Z3384,(R Z6817 u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3493,Z6925,(R u1 Z14 1)⟩,⟨(R Z959 u20 20),Z4587,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1751,(R (R Z5414 u20 20) u56 56),Z1751,Z1751⟩,⟨(R (R Z2651 u20 20) u56 56),Z6046,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,Z7210,(R u1 Z195 1)⟩,⟨Z1148,Z5106,Z1148,Z1148⟩,⟨(R Z1976 u104 104),Z5521,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2817,Z6242,Z2817,Z2817⟩⟩,⟨⟨Z406,Z4170,(R (R Z7545 u64 64) u104 104),Z406⟩,⟨Z1307,Z5210,Z1307,Z1307⟩,⟨(R u124 (R u106 Z2280 106) 124),Z5642,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨Z3018,Z6454,Z3018,Z3018⟩⟩,⟨⟨Z671,Z4374,(R Z7806 u104 104),Z671⟩,⟨(R u93 Z1498 93),(R Z5313 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2482 u104 104),Z5778,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3259,Z6658,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3548,Z6995,(R u1 Z38 1)⟩,⟨Z1021,Z4703,Z1021,Z1021⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5438,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2673,Z6088,Z2673,Z2673⟩⟩,⟨⟨(R u72 Z276 72),Z3821,Z7314,(R u72 Z276 72)⟩,⟨Z1187,Z5128,Z1187,Z1187⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5545,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2871,Z6284,Z2871,Z2871⟩⟩,⟨⟨Z491,Z4210,Z7591,Z491⟩,⟨(R Z1359 u92 92),(R Z5231 u56 56),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2321 109),Z5667,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3044,(R Z6490 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z776,Z4445,Z776,Z776⟩,⟨(R u93 Z1530 93),(R Z5334 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2511 113),(R Z5853 u56 56),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3304,(R Z6706 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,Z7089,(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),Z5064,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u99 Z1852 99),(R Z5460 u56 56),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2752,Z6146,Z2752,Z2752⟩⟩,⟨⟨Z314,Z3866,(R (R Z7376 u64 64) u104 104),Z314⟩,⟨Z1229,Z5152,Z1229,Z1229⟩,⟨(R u106 Z2184 106),(R Z5582 u56 56),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u49 Z2908 49),Z6378,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z538,(R Z4258 u20 20),Z7646,Z538⟩,⟨(R Z1407 u92 92),Z5253,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z5703 u56 56),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z6566 u64 64),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4475,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5354 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),Z5960,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3337,Z6769,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R Z7148 u104 104),(R u65 Z126 65)⟩,⟨Z1120,(R Z5087 u20 20),Z1120,Z1120⟩,⟨Z1936,Z5498,Z1936,Z1936⟩,⟨Z2777,Z6186,Z2777,Z2777⟩⟩,⟨⟨(R u103 Z342 103),(R Z4125 u20 20),(R Z7500 u64 64),(R u103 Z342 103)⟩,⟨Z1245,(R Z5188 u56 56),Z1245,Z1245⟩,⟨(R u99 Z2233 99),Z5606,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u106 Z2978 106),(R Z6420 u104 104),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u12 Z569 12),Z4319,(R Z7742 u104 104),(R u12 Z569 12)⟩,⟨(R u29 Z1477 29),Z5276,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),Z5741,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3195,(R (R Z6626 u64 64) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z924,Z4530,Z924,Z924⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5378 u20 20) u56 56),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),Z6004,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3430,Z6842,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z6947,(R u65 Z21 65)⟩,⟨Z968,(R Z4606 u56 56),Z968,Z968⟩,⟨(R u106 Z1756 106),Z5420,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u124 Z2659 124),Z6054,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,Z7251,(R u65 Z227 65)⟩,⟨Z1154,Z5113,Z1154,Z1154⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5527,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u103 Z2821 103),Z6254,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4182,Z7552,(R u65 Z434 65)⟩,⟨(R u28 Z1321 28),Z5216,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u45 Z2298 45),(R Z5648 u56 56),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3029 124),Z6466,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4402,(R Z7822 u64 64),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5317 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2493 49),(R Z5785 u56 56),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u124 Z3291 124),(R Z6670 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3561,(R Z7011 u104 104),(R u1 Z42 1)⟩,⟨Z1028,(R Z4715 u56 56),Z1028,Z1028⟩,⟨Z1831,Z5443,Z1831,Z1831⟩,⟨(R u49 Z2682 49),Z6106,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3842,(R Z7319 u64 64),(R u72 Z284 72)⟩,⟨Z1195,(R Z5134 u56 56),Z1195,Z1195⟩,⟨(R u109 Z2128 109),Z5550,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2879,(R Z6290 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u106 Z503 106),Z4230,(R Z7608 u104 104),(R u106 Z503 106)⟩,⟨(R u28 Z1365 28),Z5236,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u109 Z2325 109),Z5674,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3080 124),Z6541,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4451,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1534 93),(R Z5339 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2517 113),(R Z5859 u56 56),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u124 Z3309 124),(R Z6730 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R Z7099 u104 104),(R u1 Z89 1)⟩,⟨(R u93 Z1088 93),Z5071,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1860,Z5468,Z1860,Z1860⟩,⟨Z2762,Z6154,Z2762,Z2762⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3875,(R Z7382 u64 64),(R (R Z323 u8 8) u39 39)⟩,⟨(R u72 Z1233 72),Z5159,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u106 Z2188 106),Z5588,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u113 Z2934 113),Z6386,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z555,(R Z4274 u20 20),(R Z7662 u104 104),Z555⟩,⟨(R Z1411 u92 92),Z5258,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2364 109),Z5711,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6604 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4498 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5361 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),Z5968,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3351,Z6774,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3733,Z7154,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1132,Z5091,Z1132,Z1132⟩,⟨Z1943,(R Z5504 u56 56),Z1943,Z1943⟩,⟨Z2781,(R Z6204 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u103 Z346 103),Z4137,Z7506,(R u103 Z346 103)⟩,⟨Z1254,(R Z5194 u20 20),Z1254,Z1254⟩,⟨Z2242,Z5612,Z2242,Z2242⟩,⟨(R u124 (R u106 Z2984 106) 124),Z6428,(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4333,Z7750,(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1486 93),Z5283,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2424 109),Z5746,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3207,Z6634,Z3207,Z3207⟩⟩,⟨⟨Z928,(R Z4538 u56 56),Z928,Z928⟩,⟨(R u80 Z1652 80),(R Z5385 u20 20),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2602 113),Z6012,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3454,(R (R Z6862 u64 64) u104 104),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,Z6953,(R u65 Z26 65)⟩,⟨Z979,Z4619,Z979,Z979⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5426,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u124 Z2663 124),(R Z6070 u104 104),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z255,Z3797,Z7273,Z255⟩,⟨Z1164,Z5117,Z1164,Z1164⟩,⟨(R (R Z2052 u8 8) u39 39),Z5532,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2829 103),Z6266,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4190 u20 20),(R Z7560 u64 64),(R u65 Z447 65)⟩,⟨Z1341,Z5221,Z1341,Z1341⟩,⟨(R u109 Z2313 109),Z5654,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3033 124),Z6474,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z722,Z4418,(R Z7831 u64 64),Z722⟩,⟨(R u29 Z1506 29),(R (R Z5323 u20 20) u56 56),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2500 49),Z5805,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u124 Z3295 124),Z6678,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,Z7029,(R u65 Z62 65)⟩,⟨(R Z1037 u92 92),Z4731,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1835,Z5449,Z1835,Z1835⟩,⟨(R u113 Z2714 113),Z6120,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3849,Z7336,(R u72 Z288 72)⟩,⟨Z1199,Z5139,Z1199,Z1199⟩,⟨(R u106 Z2176 106),Z5558,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2888,Z6354,Z2888,Z2888⟩⟩,⟨⟨Z512,(R Z4238 u56 56),Z7614,Z512⟩,⟨Z1375,Z5242,Z1375,Z1375⟩,⟨(R u45 Z2332 45),Z5679,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3089 124),Z6548,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4462,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1553,(R Z5343 u20 20),Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z5868,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3319,Z6752,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,Z7111,(R u1 Z100 1)⟩,⟨Z1102,(R Z5076 u20 20),Z1102,Z1102⟩,⟨(R u109 Z1905 109),Z5475,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,(R Z6166 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3880,(R Z7394 u64 64),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u72 Z1237 72),Z5164,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2212,(R Z5594 u56 56),Z2212,Z2212⟩,⟨Z2953,(R Z6397 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R Z559 u76 76),(R Z4294 u20 20),Z7668,(R Z559 u76 76)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z5264 u56 56),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u45 Z2386 45),Z5716,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6612 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z904 u20 20),Z4510,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1591 93),(R Z5367 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),Z5980,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3359,(R Z6805 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3741,(R Z7169 u64 64),(R u72 Z173 72)⟩,⟨Z1139,Z5097,Z1139,Z1139⟩,⟨Z1957,Z5510,Z1957,Z1957⟩,⟨Z2785,Z6214,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4146,(R Z7523 u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1278,(R Z5198 u20 20),Z1278,Z1278⟩,⟨(R u12 Z2260 12),Z5619,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 (R u106 Z2988 106) 124),Z6436,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4353 u56 56),Z7761,(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1490 93),Z5301,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2457 u16 16),Z5755,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3232 u64 64),Z6642,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z933,Z4550,Z933,Z933⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5403 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),Z6020,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3460,(R Z6868 u64 64),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,Z6894,(R u1 Z5 1)⟩,⟨Z955,(R Z4574 u56 56),Z955,Z955⟩,⟨(R Z1736 u42 42),(R Z5410 u20 20),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6030,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3762,Z7183,(R u72 Z186 72)⟩,⟨Z1145,Z5103,Z1145,Z1145⟩,⟨(R Z1972 u104 104),(R Z5517 u56 56),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6232 u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4155,(R Z7540 u104 104),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u93 Z1293 93),(R Z5206 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u124 Z2274 124),Z5638,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2999,(R Z6445 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4366,(R Z7800 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5308 u56 56),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2471 80),Z5774,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3242,(R Z6652 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z35,Z3545,(R Z6981 u64 64),Z35⟩,⟨Z1016,Z4691,Z1016,Z1016⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5433,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u124 Z2669 124),Z6082,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z269 u8 8),Z3813,Z7307,(R Z269 u8 8)⟩,⟨Z1180,Z5125,Z1180,Z1180⟩,⟨(R u45 Z2095 45),Z5540,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2867,Z6276,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z470 12),Z4203,(R Z7577 u64 64),(R u12 Z470 12)⟩,⟨(R Z1356 u92 92),Z5226,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2318 109),Z5662,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3041,Z6486,Z3041,Z3041⟩⟩,⟨⟨Z750,Z4433,(R Z7848 u64 64),Z750⟩,⟨(R u93 Z1527 93),(R Z5329 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),(R Z5812 u56 56),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u124 Z3301 124),Z6696,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,Z7083,(R u65 Z67 65)⟩,⟨Z1042,Z5061,Z1042,Z1042⟩,⟨(R u99 Z1846 99),Z5455,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2742,(R Z6138 u104 104),Z2742,Z2742⟩⟩,⟨⟨Z293,Z3855,(R Z7361 u64 64),Z293⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5147,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u106 Z2181 106),(R Z5577 u56 56),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2893,(R Z6372 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z522 12),Z4251,(R Z7629 u64 64),(R u12 Z522 12)⟩,⟨Z1403,Z5248,Z1403,Z1403⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z5698 u56 56),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z6558,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4470,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5351 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),Z5954,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3328,Z6760,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3694,(R Z7136 u64 64),(R u65 Z117 65)⟩,⟨Z1114,(R Z5083 u20 20),Z1114,Z1114⟩,⟨Z1924,Z5494,Z1924,Z1924⟩,⟨Z2774,Z6180,Z2774,Z2774⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3927,(R Z7493 u104 104),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1242,(R Z5183 u56 56),Z1242,Z1242⟩,⟨Z2225,Z5602,Z2225,Z2225⟩,⟨(R u124 Z2973 124),Z6410,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z564,(R Z4310 u20 20),(R Z7684 u64 64),Z564⟩,⟨(R u29 Z1473 29),Z5272,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5724,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3181 u64 64),(R Z6622 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z921,Z4518,Z921,Z921⟩,⟨Z1604,(R Z5373 u20 20),Z1604,Z1604⟩,⟨Z2575,(R Z5998 u104 104),Z2575,Z2575⟩,⟨Z3385,Z6822,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3495,Z6926,(R u1 Z16 1)⟩,⟨(R Z960 u20 20),Z4599,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u106 Z1752 106),(R Z5417 u20 20),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6048,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z201 1),Z3767,Z7231,(R u1 Z201 1)⟩,⟨Z1149,Z5109,Z1149,Z1149⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5522,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2818,Z6244,Z2818,Z2818⟩⟩,⟨⟨(R u1 Z408 1),Z4171,Z7546,(R u1 Z408 1)⟩,⟨(R u28 Z1310 28),Z5211,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z5643 u56 56),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R Z3023 u60 60),Z6456,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z692 u16 16),Z4378,(R Z7810 u104 104),(R Z692 u16 16)⟩,⟨(R u93 Z1499 93),(R Z5314 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z5781,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3260,Z6660,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R Z7000 u64 64),(R u1 Z39 1)⟩,⟨Z1022,Z4706,Z1022,Z1022⟩,⟨Z1818,(R Z5439 u56 56),Z1818,Z1818⟩,⟨(R u124 Z2674 124),Z6090,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u72 Z277 72),Z3823,Z7316,(R u72 Z277 72)⟩,⟨Z1191,Z5129,Z1191,Z1191⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5546,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2873,Z6286,Z2873,Z2873⟩⟩,⟨⟨(R u106 Z492 106),Z4211,(R Z7596 u64 64),(R u106 Z492 106)⟩,⟨Z1360,Z5233,Z1360,Z1360⟩,⟨(R u109 Z2322 109),(R Z5668 u56 56),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3045,(R Z6492 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4446,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1531 93),(R Z5335 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2512 113),Z5855,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3305,(R Z6708 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,Z7091,(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),Z5067,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 Z1853 99),Z5462,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2754,Z6148,Z2754,Z2754⟩⟩,⟨⟨Z317,Z3868,Z7377,Z317⟩,⟨(R u72 Z1230 72),(R Z5153 u56 56),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u106 Z2185 106),(R Z5583 u56 56),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2921 113),Z6380,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z550,(R Z4262 u20 20),Z7647,Z550⟩,⟨(R Z1408 u92 92),(R Z5254 u56 56),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z5704 u56 56),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z6567 u64 64),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4479,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5357 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),Z5962,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3339,(R Z6771 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3722,(R (R Z7151 u64 64) u104 104),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1127,Z5088,Z1127,Z1127⟩,⟨Z1937,(R Z5499 u56 56),Z1937,Z1937⟩,⟨Z2778,Z6194,Z2778,Z2778⟩⟩,⟨⟨Z343,(R Z4126 u20 20),Z7502,Z343⟩,⟨(R u72 Z1246 72),(R Z5189 u56 56),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2234,Z5607,Z2234,Z2234⟩,⟨Z2979,Z6422,Z2979,Z2979⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4325,(R (R Z7747 u64 64) u104 104),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1483 29),Z5279,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2421 109),Z5742,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3199,(R (R Z6628 u64 64) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z925,Z4531,Z925,Z925⟩,⟨(R u80 Z1640 80),(R Z5380 u20 20),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2586 49),Z6006,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3434,(R Z6847 u64 64),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z6949,(R u65 Z22 65)⟩,⟨Z969,Z4614,Z969,Z969⟩,⟨(R u106 Z1758 106),Z5421,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2660,Z6056,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R Z7265 u104 104),(R u65 Z233 65)⟩,⟨Z1155,Z5114,Z1155,Z1155⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z5528 u56 56),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2822,Z6256,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z440 65),Z4183,Z7553,(R u65 Z440 65)⟩,⟨(R u28 Z1322 28),Z5217,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u45 Z2304 45),(R Z5649 u56 56),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3030 124),Z6468,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4403,Z7825,(R u80 Z708 80)⟩,⟨(R u29 Z1503 29),(R Z5318 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2494 49),Z5788,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3292,(R Z6672 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R (R Z7015 u64 64) u104 104),(R u1 Z43 1)⟩,⟨Z1031,(R Z4718 u56 56),Z1031,Z1031⟩,⟨Z1832,Z5444,Z1832,Z1832⟩,⟨(R u49 Z2693 49),Z6108,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3843,Z7320,(R u72 Z285 72)⟩,⟨Z1196,Z5136,Z1196,Z1196⟩,⟨(R u106 Z2164 106),Z5554,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2881,(R Z6292 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u106 Z504 106),Z4231,(R (R Z7611 u64 64) u104 104),(R u106 Z504 106)⟩,⟨(R u28 Z1368 28),Z5237,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2326 109),Z5675,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3083 124),Z6542,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4453 u56 56),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1535 93),(R Z5340 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2519 113),Z5862,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3314,Z6738,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3654,Z7100,(R u1 Z90 1)⟩,⟨Z1091,Z5072,Z1091,Z1091⟩,⟨(R Z1870 u104 104),(R Z5469 u56 56),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2763,Z6156,Z2763,Z2763⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3877,Z7383,(R (R Z325 u8 8) u39 39)⟩,⟨Z1234,Z5160,Z1234,Z1234⟩,⟨Z2189,Z5589,Z2189,Z2189⟩,⟨(R u113 Z2939 113),Z6392,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z556,(R Z4277 u20 20),(R Z7663 u104 104),Z556⟩,⟨Z1412,Z5259,Z1412,Z1412⟩,⟨(R u109 Z2365 109),Z5712,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6606 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z883,(R Z4499 u56 56),Z883,Z883⟩,⟨(R u93 Z1582 93),(R Z5362 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),Z5974,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3352,(R Z6778 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3735,(R Z7157 u64 64),Z141⟩,⟨Z1133,Z5092,Z1133,Z1133⟩,⟨Z1945,(R Z5505 u56 56),Z1945,Z1945⟩,⟨Z2782,Z6206,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z380 72),Z4138,Z7507,(R u72 Z380 72)⟩,⟨(R u29 Z1255 29),(R Z5195 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2247,(R Z5613 u56 56),Z2247,Z2247⟩,⟨(R u124 Z2985 124),Z6430,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4334,(R Z7753 u64 64),(R u12 Z580 12)⟩,⟨(R u93 Z1487 93),Z5284,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,(R Z5748 u56 56),Z2435,Z2435⟩,⟨Z3208,Z6636,Z3208,Z3208⟩⟩,⟨⟨Z930,(R Z4539 u56 56),Z930,Z930⟩,⟨(R Z1654 u92 92),(R (R Z5386 u20 20) u56 56),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2603 113),Z6014,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3455,Z6863,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,(R Z6958 u64 64),(R u65 Z28 65)⟩,⟨Z980,Z4675,Z980,Z980⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5427 u56 56),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u124 Z2665 124),(R Z6072 u104 104),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z256,Z3799,Z7274,Z256⟩,⟨Z1165,Z5118,Z1165,Z1165⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5533,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u103 Z2830 103),Z6268,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z455,Z4194,(R Z7563 u64 64),Z455⟩,⟨Z1350,Z5222,Z1350,Z1350⟩,⟨(R u109 Z2314 109),Z5657,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3034 124),Z6476,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z724,Z4419,Z7835,Z724⟩,⟨(R u29 Z1507 29),(R Z5325 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2502 49),Z5806,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u124 Z3296 124),Z6680,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R Z7030 u64 64),(R u65 Z63 65)⟩,⟨Z1038,(R Z5057 u20 20),Z1038,Z1038⟩,⟨Z1836,(R Z5450 u56 56),Z1836,Z1836⟩,⟨(R u113 Z2719 113),Z6122,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3850,Z7341,(R u72 Z289 72)⟩,⟨Z1200,Z5142,Z1200,Z1200⟩,⟨(R u106 Z2177 106),Z5572,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2889 u104 104),Z6356,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4239 u56 56),(R Z7617 u64 64),(R u12 Z513 12)⟩,⟨Z1376,(R Z5243 u56 56),Z1376,Z1376⟩,⟨(R u45 Z2333 45),Z5693,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3090 124),Z6550,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u80 Z819 80),Z4463,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1554 29),(R Z5346 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),(R Z5871 u56 56),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R Z6756 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,(R Z7117 u64 64),(R u1 Z102 1)⟩,⟨Z1105,(R Z5077 u20 20),Z1105,Z1105⟩,⟨(R u109 Z1906 109),Z5476,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R Z6168 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z332 72),Z3881,(R Z7396 u64 64),(R u72 Z332 72)⟩,⟨Z1238,Z5178,Z1238,Z1238⟩,⟨(R u99 Z2217 99),Z5596,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2964,(R Z6398 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R Z560 u76 76),(R Z4295 u20 20),Z7669,(R Z560 u76 76)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5266,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u45 Z2394 45),Z5719,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3158,(R Z6614 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z906 u20 20),Z4511,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1592 93),(R Z5368 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2556 113),Z5982,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3373,Z6808,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3756,Z7175,(R u72 Z174 72)⟩,⟨Z1140,(R Z5098 u56 56),Z1140,Z1140⟩,⟨Z1967,Z5511,Z1967,Z1967⟩,⟨Z2786,Z6216,Z2786,Z2786⟩⟩,⟨⟨(R u72 Z385 72),Z4147,Z7524,(R u72 Z385 72)⟩,⟨(R u93 Z1281 93),(R Z5199 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2263 u42 42) u60 60),Z5620,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u106 Z2989 106),Z6438,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z618,(R Z4354 u56 56),(R Z7762 u64 64),Z618⟩,⟨(R u93 Z1491 93),Z5302,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5756,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3233 u64 64),Z6644,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z934,Z4551,Z934,Z934⟩,⟨Z1712,(R (R Z5404 u20 20) u56 56),Z1712,Z1712⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6022,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3462,Z6876,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,Z6903,(R u1 Z7 1)⟩,⟨(R Z957 u20 20),(R Z4575 u56 56),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1737 u42 42),(R Z5411 u20 20),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2628,Z6034,Z2628,Z2628⟩⟩,⟨⟨(R Z191 u76 76),Z3763,Z7205,(R Z191 u76 76)⟩,⟨Z1146,Z5104,Z1146,Z1146⟩,⟨(R Z1974 u104 104),Z5519,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2815,Z6238,Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4166,(R Z7543 u104 104),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u93 Z1299 93),Z5208,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u124 Z2276 124),(R Z5639 u56 56),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3011,(R Z6446 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4367,(R Z7801 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5309 u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2477 80),(R Z5775 u56 56),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3246,Z6654,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,(R Z6993 u104 104),(R u1 Z36 1)⟩,⟨Z1018,(R Z4694 u56 56),Z1018,Z1018⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5434,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u124 Z2671 124),Z6084,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z270 u8 8),Z3816,Z7310,(R Z270 u8 8)⟩,⟨Z1181,Z5126,Z1181,Z1181⟩,⟨(R Z2107 u42 42),Z5541,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2868,Z6278,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z471 12),Z4206,(R Z7589 u104 104),(R u12 Z471 12)⟩,⟨(R Z1357 u92 92),Z5229,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2319 109),Z5663,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3042,Z6488,Z3042,Z3042⟩⟩,⟨⟨(R u80 Z755 80),Z4434,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),(R Z5330 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),(R Z5813 u56 56),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u124 Z3302 124),(R Z6700 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,Z7085,(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),Z5062,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u99 Z1847 99),Z5458,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2743,(R Z6140 u104 104),Z2743,Z2743⟩⟩,⟨⟨Z298,Z3857,(R Z7370 u104 104),Z298⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5148,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u106 Z2182 106),Z5579,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u49 Z2895 49),Z6374,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z524,(R Z4253 u20 20),(R Z7644 u104 104),Z524⟩,⟨Z1404,Z5249,Z1404,Z1404⟩,⟨(R u109 Z2357 109),Z5700,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),Z6562,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4471,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5352 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),Z5956,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3331,(R Z6763 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3704,(R Z7145 u104 104),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1117,(R (R Z5084 u20 20) u56 56),Z1117,Z1117⟩,⟨Z1927,(R Z5495 u56 56),Z1927,Z1927⟩,⟨Z2775,Z6182,Z2775,Z2775⟩⟩,⟨⟨Z340,Z4122,Z7495,Z340⟩,⟨(R u72 Z1243 72),Z5185,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u99 Z2230 99),Z5603,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u124 (R u106 Z2975 106) 124),Z6412,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4311 u20 20),(R Z7687 u64 64),(R u12 Z567 12)⟩,⟨(R u29 Z1475 29),(R Z5273 u56 56),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2411 109),Z5738,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3182 u64 64),(R Z6624 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z922,Z4519,Z922,Z922⟩,⟨Z1606,(R Z5376 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2576 49),(R Z6000 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3388,(R Z6840 u104 104),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R Z6931 u64 64),(R u1 Z18 1)⟩,⟨Z962,Z4602,Z962,Z962⟩,⟨(R u106 Z1753 106),Z5418,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6050,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3771,(R Z7237 u64 64),(R u65 Z221 65)⟩,⟨Z1151,Z5110,Z1151,Z1151⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5523,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u103 Z2819 103),Z6246,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4174 u56 56),Z7547,(R u1 Z414 1)⟩,⟨Z1315,Z5212,Z1315,Z1315⟩,⟨(R u124 Z2285 124),Z5645,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3026 124),(R Z6462 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4379,(R (R Z7811 u64 64) u104 104),(R Z693 u16 16)⟩,⟨Z1500,(R Z5315 u20 20),Z1500,Z1500⟩,⟨(R u49 Z2491 49),Z5782,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3261,Z6664,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3553,(R Z7009 u104 104),(R u1 Z40 1)⟩,⟨Z1025,Z4707,Z1025,Z1025⟩,⟨Z1829,Z5441,Z1829,Z1829⟩,⟨Z2677,Z6094,Z2677,Z2677⟩⟩,⟨⟨Z281,Z3825,Z7317,Z281⟩,⟨Z1192,Z5132,Z1192,Z1192⟩,⟨(R u109 Z2121 109),(R Z5547 u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2875,Z6288,Z2875,Z2875⟩⟩,⟨⟨(R u106 Z495 106),Z4215,(R Z7605 u104 104),(R u106 Z495 106)⟩,⟨(R u28 Z1363 28),Z5234,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u109 Z2323 109),Z5670,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3051,(R Z6538 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u80 Z806 80),Z4447,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1532 93),(R (R Z5336 u20 20) u56 56),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2514 113),Z5856,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u124 Z3307 124),(R Z6712 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z87,Z3635,Z7092,Z87⟩,⟨(R u93 Z1082 93),Z5068,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u99 Z1854 99),Z5463,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2756 u56 56),Z6150,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3873,Z7378,(R Z321 u8 8)⟩,⟨Z1231,Z5155,Z1231,Z1231⟩,⟨(R u106 Z2186 106),Z5586,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2927 113),Z6382,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z551,(R Z4266 u20 20),(R Z7660 u104 104),Z551⟩,⟨(R Z1409 u92 92),Z5256,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5707,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3105,(R Z6568 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4494,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),(R Z5358 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2549 113),Z5964,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3340,Z6772,Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3724,Z7152,(R u65 Z128 65)⟩,⟨Z1128,Z5089,Z1128,Z1128⟩,⟨Z1939,Z5501,Z1939,Z1939⟩,⟨Z2779,Z6196,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z344 103),Z4130,(R Z7504 u104 104),(R u103 Z344 103)⟩,⟨(R u72 Z1247 72),Z5192,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u99 Z2235 99),Z5608,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u106 Z2982 106),Z6424,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u12 Z574 12),Z4326,Z7748,(R u12 Z574 12)⟩,⟨(R u93 Z1484 93),Z5280,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5743 u56 56),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3205,Z6630,Z3205,Z3205⟩⟩,⟨⟨Z926,Z4534,Z926,Z926⟩,⟨(R u80 Z1642 80),(R Z5381 u20 20),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2588 49),Z6008,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3451,(R Z6856 u104 104),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,(R Z6951 u104 104),(R u65 Z24 65)⟩,⟨Z971,Z4615,Z971,Z971⟩,⟨(R Z1761 u97 97),Z5422,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2661,Z6062,Z2661,Z2661⟩⟩,⟨⟨Z244,Z3794,(R Z7266 u104 104),Z244⟩,⟨Z1158,Z5115,Z1158,Z1158⟩,⟨(R (R u103 Z2027 103) u104 104),Z5530,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2823 103),(R Z6262 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4186,(R Z7556 u64 64),(R u65 Z441 65)⟩,⟨(R u28 Z1323 28),(R Z5218 u56 56),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u45 Z2305 45),Z5652,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3031 124),Z6470,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4406 u56 56),(R Z7826 u64 64),(R u80 Z710 80)⟩,⟨(R u29 Z1504 29),(R Z5321 u20 20),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2496 49),Z5802,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3293,Z6674,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z7016,(R u1 Z44 1)⟩,⟨Z1034,(R Z4719 u56 56),Z1034,Z1034⟩,⟨Z1833,Z5445,Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z6114,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3845,Z7325,(R u72 Z286 72)⟩,⟨Z1197,Z5137,Z1197,Z1197⟩,⟨(R u106 Z2170 106),(R Z5555 u56 56),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2884,Z6350,Z2884,Z2884⟩⟩,⟨⟨(R u106 Z505 106),Z4234,Z7612,(R u106 Z505 106)⟩,⟨(R u28 Z1369 28),Z5238,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2328 109),(R Z5676 u56 56),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3084 124),Z6544,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4454 u56 56),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1536 93),(R Z5341 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z5864 u56 56),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3317,Z6741,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,(R Z7106 u64 64),(R u1 Z91 1)⟩,⟨Z1095,(R Z5073 u20 20),Z1095,Z1095⟩,⟨(R Z1894 u39 39),Z5471,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2764,Z6162,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z328 72),Z3878,(R Z7387 u64 64),(R u72 Z328 72)⟩,⟨(R u72 Z1235 72),(R Z5161 u56 56),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2199,Z5592,Z2199,Z2199⟩,⟨Z2942,Z6394,Z2942,Z2942⟩⟩,⟨⟨Z557,(R Z4278 u20 20),(R (R Z7666 u64 64) u104 104),Z557⟩,⟨(R u28 Z1414 28),Z5262,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2383 45),(R Z5713 u56 56),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6608 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z900,Z4506,Z900,Z900⟩,⟨(R u93 Z1583 93),(R Z5363 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2553 113),Z5976,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3353,(R Z6798 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3737,Z7165,(R u12 Z150 12)⟩,⟨Z1134,Z5093,Z1134,Z1134⟩,⟨Z1949,Z5508,Z1949,Z1949⟩,⟨Z2783,Z6210,Z2783,Z2783⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4142,Z7508,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1260 29),(R Z5196 u20 20),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u12 Z2249 12),Z5615,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 (R u106 Z2986 106) 124),Z6432,(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4350,Z7755,(R u28 (R u12 Z581 12) 28)⟩,⟨(R u93 Z1488 93),Z5298,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2440,(R Z5749 u56 56),Z2440,Z2440⟩,⟨Z3209,Z6638,Z3209,Z3209⟩⟩,⟨⟨Z931,Z4546,Z931,Z931⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5388 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6016,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3456,Z6864,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3528,(R Z6970 u64 64),(R u65 Z29 65)⟩,⟨Z985,(R Z4679 u56 56),Z985,Z985⟩,⟨(R u99 Z1799 99),Z5429,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2666,Z6074,Z2666,Z2666⟩⟩,⟨⟨Z265,Z3800,(R Z7277 u64 64),Z265⟩,⟨Z1167,Z5121,Z1167,Z1167⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z5536,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u103 Z2832 103),Z6270,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z459,Z4198,(R Z7570 u104 104),Z459⟩,⟨Z1353,Z5223,Z1353,Z1353⟩,⟨(R u109 Z2315 109),Z5658,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3035 124),Z6478,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4422,Z7844,(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5326 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2504 49),(R Z5807 u56 56),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨(R u124 Z3297 124),Z6682,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R Z7033 u64 64),(R u65 Z64 65)⟩,⟨(R Z1039 u92 92),Z5058,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1837,Z5452,Z1837,Z1837⟩,⟨(R u113 Z2720 113),Z6124,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z290,Z3852,(R Z7342 u64 64),Z290⟩,⟨Z1201,Z5143,Z1201,Z1201⟩,⟨(R u106 Z2178 106),(R Z5573 u56 56),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2890 u104 104),Z6362,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u12 Z517 12),Z4246,(R Z7622 u64 64),(R u12 Z517 12)⟩,⟨Z1380,Z5245,Z1380,Z1380⟩,⟨(R u45 Z2337 45),(R Z5694 u56 56),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3092 124),Z6552,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4465,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1555 29),(R Z5347 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),Z5926,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3321,Z6757,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3689,(R Z7129 u104 104),(R Z113 u35 35)⟩,⟨Z1107,(R Z5078 u20 20),Z1107,Z1107⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5477 u56 56),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2771,Z6170,Z2771,Z2771⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3882,(R Z7397 u64 64),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u72 Z1239 72),(R Z5179 u56 56),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u99 Z2220 99),Z5597,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R (R Z2969 u42 42) u60 60),(R Z6400 u64 64),(R (R Z2969 u42 42) u60 60),(R (R Z2969 u42 42) u60 60)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4297 u20 20) u56 56),(R Z7672 u64 64),(R Z561 u76 76)⟩,⟨(R u29 Z1468 29),Z5267,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2395 45),Z5720,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3175,(R Z6616 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R Z907 u20 20),Z4514,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1593 93),(R (R Z5369 u20 20) u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2557 113),Z5984,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3375,(R Z6810 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3758,Z7176,(R u72 Z179 72)⟩,⟨Z1142,Z5100,Z1142,Z1142⟩,⟨Z1968,Z5512,Z1968,Z1968⟩,⟨Z2787,Z6218,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4150,Z7525,(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1286 93),(R Z5202 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2269 106),(R Z5621 u56 56),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2990,Z6440,Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4362,(R Z7797 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5303 u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5757 u56 56),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),Z6646,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z936,Z4555,Z936,Z936⟩,⟨(R Z1733 u42 42),(R Z5406 u20 20),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2614 113),Z6024,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3463,(R Z6877 u64 64),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3491,Z6918,(R u1 Z11 1)⟩,⟨(R Z958 u20 20),Z4583,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u106 Z1749 106),(R (R Z5413 u20 20) u56 56),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6038,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z194,Z3764,(R Z7207 u104 104),Z194⟩,⟨Z1147,Z5105,Z1147,Z1147⟩,⟨Z1975,Z5520,Z1975,Z1975⟩,⟨(R u103 Z2816 103),Z6240,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4167,(R Z7544 u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1304,Z5209,Z1304,Z1304⟩,⟨(R u106 Z2279 106),Z5641,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3016,(R Z6448 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4370,(R (R Z7802 u64 64) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5312,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2480 80),Z5777,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3258,Z6656,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,Z6994,(R u1 Z37 1)⟩,⟨Z1019,(R Z4695 u56 56),Z1019,Z1019⟩,⟨(R u99 Z1811 99),Z5437,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u124 Z2672 124),Z6086,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u72 Z275 72),Z3818,(R Z7312 u104 104),(R u72 Z275 72)⟩,⟨Z1183,Z5127,Z1183,Z1183⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5542,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2870,Z6280,Z2870,Z2870⟩⟩,⟨⟨Z476,Z4207,Z7590,Z476⟩,⟨Z1358,Z5230,Z1358,Z1358⟩,⟨(R u109 Z2320 109),Z5666,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3043,(R Z6489 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u80 Z757 80),Z4435,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1529 93),(R Z5331 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2510 113),Z5816,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u124 Z3303 124),Z6704,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R Z7087 u104 104),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),Z5063,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u99 Z1848 99),Z5459,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2751,Z6142,Z2751,Z2751⟩⟩,⟨⟨Z300,Z3861,(R Z7371 u104 104),Z300⟩,⟨Z1228,Z5151,Z1228,Z1228⟩,⟨(R u106 Z2183 106),Z5580,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u49 Z2902 49),Z6376,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z531,(R Z4254 u20 20),Z7645,Z531⟩,⟨Z1406,Z5252,Z1406,Z1406⟩,⟨(R u109 Z2358 109),Z5701,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z6564,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4474,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5353 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),Z5958,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3333,Z6767,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R Z7146 u104 104),(R u65 Z125 65)⟩,⟨Z1119,(R Z5086 u20 20),Z1119,Z1119⟩,⟨Z1934,Z5497,Z1934,Z1934⟩,⟨Z2776,Z6184,Z2776,Z2776⟩⟩,⟨⟨(R u103 Z341 103),Z4123,Z7497,(R u103 Z341 103)⟩,⟨(R u72 Z1244 72),Z5186,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u99 Z2232 99),(R Z5604 u56 56),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u124 Z2976 124),(R Z6418 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4314,(R Z7741 u104 104),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1476 29),Z5275,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5739 u56 56),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3183,(R (R Z6625 u64 64) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z923,Z4529,Z923,Z923⟩,⟨(R u28 Z1611 28),(R Z5377 u20 20),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u49 Z2577 49),Z6002,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3390,Z6841,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z6946,(R u65 Z19 65)⟩,⟨Z967,Z4603,Z967,Z967⟩,⟨(R u106 Z1755 106),Z5419,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6052,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R Z7249 u104 104),(R u65 Z226 65)⟩,⟨Z1152,(R Z5111 u56 56),Z1152,Z1152⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5526,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2820,Z6248,Z2820,Z2820⟩⟩,⟨⟨(R u1 Z420 1),(R Z4175 u56 56),(R Z7551 u64 64),(R u1 Z420 1)⟩,⟨Z1316,Z5213,Z1316,Z1316⟩,⟨(R u45 Z2297 45),Z5646,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3028 124),(R Z6464 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4382,(R (R Z7816 u64 64) u104 104),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5316 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),(R Z5784 u56 56),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3263,Z6668,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3559,(R Z7010 u104 104),(R u1 Z41 1)⟩,⟨Z1027,(R Z4714 u56 56),Z1027,Z1027⟩,⟨Z1830,Z5442,Z1830,Z1830⟩,⟨Z2681,(R Z6100 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z282,Z3830,Z7318,Z282⟩,⟨Z1193,Z5133,Z1193,Z1193⟩,⟨(R u109 Z2122 109),Z5549,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2877,(R Z6289 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z502,Z4219,(R Z7606 u104 104),Z502⟩,⟨(R u28 Z1364 28),Z5235,(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u109 Z2324 109),Z5671,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3079 124),(R Z6540 u104 104),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u80 Z807 80),Z4450,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1533 93),(R Z5338 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2515 113),(R Z5858 u56 56),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u124 Z3308 124),Z6724,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z7093,Z88⟩,⟨(R u93 Z1083 93),(R Z5069 u56 56),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1858,Z5467,Z1858,Z1858⟩,⟨(R Z2757 u56 56),Z6152,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3874,Z7379,(R (R Z322 u8 8) u39 39)⟩,⟨Z1232,Z5156,Z1232,Z1232⟩,⟨(R u106 Z2187 106),Z5587,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2933 113),Z6384,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z554,(R Z4270 u20 20),(R Z7661 u104 104),Z554⟩,⟨(R Z1410 u92 92),Z5257,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2363 109),Z5708,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6602 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4495,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5359 u20 20) u56 56),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),Z5966,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3341,Z6773,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3729,Z7153,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1131,Z5090,Z1131,Z1131⟩,⟨Z1940,Z5502,Z1940,Z1940⟩,⟨Z2780,(R Z6202 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u103 Z345 103),Z4134,Z7505,(R u103 Z345 103)⟩,⟨Z1249,(R Z5193 u20 20),Z1249,Z1249⟩,⟨Z2238,Z5611,Z2238,Z2238⟩,⟨(R u124 Z2983 124),Z6426,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4330,Z7749,(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1485 93),(R Z5281 u56 56),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5745,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3206,Z6632,Z3206,Z3206⟩⟩,⟨⟨Z927,Z4535,Z927,Z927⟩,⟨(R u80 Z1648 80),(R Z5384 u20 20),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2590 49),Z6010,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3452,(R Z6857 u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,Z6952,(R u65 Z25 65)⟩,⟨Z972,Z4618,Z972,Z972⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5425,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u124 Z2662 124),Z6064,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z247,Z3795,Z7272,Z247⟩,⟨Z1160,Z5116,Z1160,Z1160⟩,⟨Z2041,Z5531,Z2041,Z2041⟩,⟨(R u103 Z2827 103),(R Z6264 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4187,Z7559,(R u65 Z446 65)⟩,⟨Z1327,Z5220,Z1327,Z1327⟩,⟨(R u45 Z2312 45),Z5653,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3032 124),Z6472,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 Z711 80),Z4414,(R Z7829 u64 64),(R u80 Z711 80)⟩,⟨(R u29 Z1505 29),(R Z5322 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2497 49),(R Z5803 u56 56),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3294,Z6676,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,Z7017,(R u1 Z45 1)⟩,⟨(R Z1036 u92 92),Z4730,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1834,Z5448,Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z6118,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3847,(R Z7331 u64 64),(R u72 Z287 72)⟩,⟨Z1198,Z5138,Z1198,Z1198⟩,⟨(R u106 Z2171 106),Z5557,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2887 u104 104),Z6352,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z506 u76 76),Z4235,Z7613,(R Z506 u76 76)⟩,⟨(R u28 Z1370 28),Z5241,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u45 Z2331 45),Z5678,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3086 124),Z6546,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4455 u56 56),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1552,(R Z5342 u20 20),Z1552,Z1552⟩,⟨Z2522,(R Z5865 u56 56),Z2522,Z2522⟩,⟨Z3318,Z6748,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3671,(R Z7110 u104 104),(R u1 Z99 1)⟩,⟨Z1101,(R Z5075 u20 20),Z1101,Z1101⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5472,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2768,Z6164,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z329 72),Z3879,Z7390,(R u72 Z329 72)⟩,⟨Z1236,Z5163,Z1236,Z1236⟩,⟨(R Z2211 u35 35),Z5593,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2946,Z6396,Z2946,Z2946⟩⟩,⟨⟨Z558,(R Z4290 u20 20),Z7667,Z558⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5263,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u45 Z2385 45),Z5715,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6610 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z901,Z4507,Z901,Z901⟩,⟨(R u93 Z1590 93),(R Z5364 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),Z5978,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3357,Z6799,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3739,(R Z7166 u64 64),(R (R Z164 u8 8) u20 20)⟩,⟨Z1138,Z5096,Z1138,Z1138⟩,⟨Z1956,Z5509,Z1956,Z1956⟩,⟨Z2784,Z6212,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z382 72),Z4143,(R Z7511 u64 64),(R u72 Z382 72)⟩,⟨(R u29 Z1261 29),(R Z5197 u20 20),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u12 Z2251 12),Z5616,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z2987 124),Z6434,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4351,Z7760,(R u28 (R u12 Z585 12) 28)⟩,⟨(R u93 Z1489 93),(R Z5299 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2456 u64 64),Z5752,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3211,Z6640,Z3211,Z3211⟩⟩,⟨⟨Z932,Z4547,Z932,Z932⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5389 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),Z6018,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3458,Z6865,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3531,(R Z6974 u104 104),(R u65 Z31 65)⟩,⟨Z986,Z4686,Z986,Z986⟩,⟨(R u99 Z1800 99),Z5430,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2667,Z6078,Z2667,Z2667⟩⟩,⟨⟨Z266,Z3810,Z7284,Z266⟩,⟨Z1170,Z5122,Z1170,Z1170⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z5537,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u103 Z2833 103),Z6272,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z460 12),Z4201,Z7571,(R u12 Z460 12)⟩,⟨(R Z1354 u92 92),Z5224,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2316 109),(R Z5659 u56 56),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3037,Z6482,Z3037,Z3037⟩⟩,⟨⟨(R Z747 u16 16),Z4426,(R Z7845 u64 64),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5327 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),Z5809,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3298,Z6684,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,Z7054,(R u65 Z65 65)⟩,⟨(R Z1040 u92 92),Z5059,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1838,Z5453,Z1838,Z1838⟩,⟨Z2731,Z6130,Z2731,Z2731⟩⟩,⟨⟨Z291,Z3853,(R Z7354 u104 104),Z291⟩,⟨Z1203,(R Z5144 u56 56),Z1203,Z1203⟩,⟨(R u106 Z2179 106),Z5575,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2891 u104 104),Z6364,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u12 Z518 12),Z4247,Z7625,(R u12 Z518 12)⟩,⟨Z1400,Z5246,Z1400,Z1400⟩,⟨(R u45 Z2338 45),Z5696,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3095 124),Z6554,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4466,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1556 29),(R (R Z5348 u20 20) u56 56),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),Z5935,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3323,Z6758,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,Z7130,(R u65 Z115 65)⟩,⟨Z1108,(R Z5079 u20 20),Z1108,Z1108⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5479,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2772,Z6172,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z334 72),Z3885,Z7489,(R u72 Z334 72)⟩,⟨Z1240,Z5181,Z1240,Z1240⟩,⟨(R u99 Z2223 99),Z5598,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R (R Z2970 u42 42) u60 60),Z6402,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4298 u20 20) u56 56),Z7679,(R Z562 u76 76)⟩,⟨(R u29 Z1471 29),Z5268,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2398 45),(R Z5721 u56 56),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3176,(R Z6618 u104 104),Z3176,Z3176⟩⟩,⟨⟨Z908,Z4515,Z908,Z908⟩,⟨(R u93 Z1594 93),(R Z5371 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),Z5990,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3382,Z6811,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3759,(R Z7180 u104 104),(R u72 Z180 72)⟩,⟨Z1143,Z5101,Z1143,Z1143⟩,⟨Z1969,Z5515,Z1969,Z1969⟩,⟨Z2802,Z6222,Z2802,Z2802⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4151,(R Z7530 u64 64),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1287 93),(R Z5203 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2270 106),Z5623,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u106 Z2991 106),Z6442,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4363,(R Z7798 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z5305,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5759,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),Z6648,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z953,Z4567,Z953,Z953⟩,⟨(R Z1734 u42 42),(R Z5407 u20 20),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6026 u64 64),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3465,(R Z6882 u64 64),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40692 ok40692)
