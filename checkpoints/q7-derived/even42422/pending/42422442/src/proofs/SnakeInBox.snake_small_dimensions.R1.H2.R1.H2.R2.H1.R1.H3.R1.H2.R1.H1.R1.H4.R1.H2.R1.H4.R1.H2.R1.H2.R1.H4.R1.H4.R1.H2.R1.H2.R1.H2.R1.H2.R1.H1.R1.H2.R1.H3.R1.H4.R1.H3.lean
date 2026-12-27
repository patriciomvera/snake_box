import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s19454 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105558217064464) (lf 57349) (lf 57349)) (node (lf 2751782949) (lf 140747891376140) (lf 2751782949) (lf 2751782949)) (lf 13557612686) (lf 3359031)) (node (node (lf 40134926016521) (lf 6641611578635998052380) (lf 40134926016521) (lf 40134926016521)) (node (lf 104465350082702) (lf 76974940848136) (lf 104465350082702) (lf 104465350082702)) (lf 6510321741) (lf 3449251)) (node (node (lf 99516071190675) (lf 774711499985092648) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543159) (lf 17181081620) (lf 4362543159) (lf 4362543159)) (lf 6912794663) (lf 86866519416862)) (node (node (lf 1269899) (lf 95663954690094) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 6789149506826970382372) (lf 12953575607) (lf 12953575607)) (lf 1693417238545760312) (lf 13086916684))) (node (node (node (lf 1335443) (lf 6715326495137909162008) (lf 1335443) (lf 1335443)) (node (lf 57728185999369) (lf 1044920335634071572) (lf 57728185999369) (lf 57728185999369)) (lf 65426780905495) (lf 3342661)) (node (node (lf 11476770955) (lf 6346436652957855711262) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 9002758780282980319240) (lf 12282405043) (lf 12282405043)) (lf 193520556818524) (lf 107213926793232)) (node (node (lf 84023517546404981246148614) (lf 92365419773992) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107875993) (lf 17181212708) (lf 101717107875993) (lf 101717107875993)) (lf 13429720636300764741676) (lf 864785690951942188)) (node (node (lf 104464276209806) (lf 963869282075836468) (lf 104464276209806) (lf 104464276209806)) (node (lf 140750441906360) (lf 8560262135479863541828) (lf 140750441906360) (lf 140750441906360)) (lf 3318163) (lf 864774695634010128))) (node (node (node (lf 11074084997) (lf 6715398552731947221016) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 15838961772) (lf 11745468587) (lf 11745468587)) (lf 1777753) (lf 3359067)) (node (node (lf 1171471) (lf 774706003769131038) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 108861046964236) (lf 134702591025317) (lf 134702591025317)) (lf 1990891) (lf 107212584943640)) (node (node (lf 7895918115861830975622) (lf 7084369473998944649260) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548459) (lf 17181376568) (lf 1548459) (lf 1548459)) (lf 16443662515) (lf 819754092724666420)) (node (node (lf 99517413531813) (lf 963875879816708160) (lf 99517413531813) (lf 99517413531813)) (lf 125357547602052) (lf 3277077) (lf 963857187447488528))) (node (node (node (lf 2617434119) (lf 83568521445400) (lf 2617434119) (lf 2617434119)) (node (lf 1062944631225090188) (lf 91269867880486) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14564376728) (lf 3342697)) (node (node (lf 1140957193) (lf 7896026205547059920926) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669463) (lf 127552879132686) (lf 135802102669463) (lf 135802102669463)) (lf 15638241445) (lf 89620667334684)) (node (node (lf 101715094462601) (lf 810743596075876398) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094009373) (lf 135254426697816) (lf 4094009373) (lf 4094009373)) (lf 7986667575) (lf 100062001127478)) (node (node (lf 88859811120685952419553314) (lf 85221278859272) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 48933166948361) (lf 3178789) (lf 810743593928343568)))) (node (node (node (node (lf 1106053) (lf 5637734416) (lf 1106053) (lf 1106053)) (node (lf 7046766631) (lf 738675560569667598) (lf 7046766631) (lf 7046766631)) (lf 1089988771729391762) (lf 3359035)) (node (node (lf 79791760605869320014209030) (lf 783712103512260636) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154485265) (lf 9076437670186895654920) (lf 3154485265) (lf 3154485265)) (lf 761941) (lf 3219847)) (node (node (lf 99516071190661) (lf 783718699776720936) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542169) (lf 118757322850326) (lf 35737953542169) (lf 35737953542169)) (lf 16577781927) (lf 963857187447791646)) (node (node (lf 85837127663780156267462668) (lf 7084369478396991160372) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 1153012775078117412) (lf 12819292335) (lf 12819292335)) (lf 208914457788476) (lf 13087014988))) (node (node (node (lf 872488965) (lf 711652310450946072) (lf 872488965) (lf 872488965)) (node (lf 101716168335497) (lf 738675561106538518) (lf 101716168335497) (lf 101716168335497)) (lf 119311441748167) (lf 3342663)) (node (node (lf 24740957921293) (lf 7084306415907579953182) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308953267) (lf 1153029265873731592) (lf 16308953267) (lf 16308953267)) (lf 876647) (lf 107215269134352)) (node (node (lf 87421443301511) (lf 6641611587432091074604) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288604825) (lf 11140972582) (lf 106115288604825) (lf 106115288604825)) (lf 201218077835366) (lf 94568939356204)) (node (node (lf 417827) (lf 864791189114060854) (lf 417827) (lf 417827)) (node (lf 680003) (lf 1153055658179723332) (lf 680003) (lf 680003)) (lf 3514795) (lf 963853888912556048))) (node (node (node (lf 13221601413) (lf 783709904489005080) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 2097307) (lf 15772016811) (lf 15772016811)) (lf 53332287348761) (lf 3375457)) (node (node (lf 9961448974183116652550) (lf 783713201681711134) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759956) (lf 9396142092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1990819) (lf 711654507528044572)) (node (node (lf 31337759301653) (lf 864785691555921964) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564827) (lf 134153572876356) (lf 1564827) (lf 1564827)) (lf 2007157) (lf 98966985932852)) (node (node (lf 125906229469349) (lf 117654187327564) (lf 125906229469349) (lf 125906229469349)) (lf 12027736542807803314182) (lf 3408153) (lf 819747494782369808))) (node (node (node (lf 10134560903) (lf 83569326850072) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 891820488761327684) (lf 1433647) (lf 1433647)) (lf 761931) (lf 3309933)) (node (node (lf 14161207443) (lf 864777995511398430) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 135249460641806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16443547845) (lf 85768349966364)) (node (node (lf 119307280490633) (lf 819750794525327406) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559213) (lf 134155988795496) (lf 12953559213) (lf 12953559213)) (lf 16577781943) (lf 105558217089088)) (node (node (lf 96218610196615) (lf 10403020812) (lf 96218610196615) (lf 96218610196615)) (lf 1925323) (lf 3309861) (lf 95662612267024)))) (node (node (node (node (lf 1597573) (lf 117653516222480) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 1044920335231418382) (lf 3825541157) (lf 3825541157)) (lf 64327135043605) (lf 3408193)) (node (node (lf 83572078723204) (lf 819740899189112860) (lf 83572078723204) (lf 83572078723204)) (node (lf 4362444841) (lf 108860778528776) (lf 4362444841) (lf 4362444841)) (lf 761885) (lf 3441021)) (node (node (lf 810731505810817156) (lf 810740296735686696) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953443865) (lf 17181098006) (lf 35737953443865) (lf 35737953443865)) (lf 13282128667113555558440) (lf 864783498371137576)) (node (node (lf 990895282651873420) (lf 864790089333997620) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564847) (lf 8560118003799113007142) (lf 1564847) (lf 1564847)) (lf 17181884606) (lf 6443139139))) (node (node (node (lf 1409392645) (lf 6420241640352802766872) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 11007123492) (lf 128104447385737) (lf 128104447385737)) (lf 135804250415255) (lf 3457357)) (node (node (lf 80999653353768227677749252) (lf 6420241643651337650206) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64325255864357) (lf 8560262102494514708488) (lf 64325255864357) (lf 64325255864357)) (lf 1925349) (lf 13087014928)) (node (node (lf 118207768879239) (lf 7895990184446622285868) (lf 118207768879239) (lf 118207768879239)) (node (lf 516157) (lf 107764488110136) (lf 516157) (lf 516157)) (lf 201218077802542) (lf 107213927219244)) (node (node (lf 1466531) (lf 963870382258569270) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 1153051261475323992) (lf 1728707) (lf 1728707)) (lf 3211529) (lf 85768349646864))) (node (node (node (lf 1105927) (lf 7896017195049270280216) (lf 1105927) (lf 1105927)) (node (lf 7315234853) (lf 891802896575283236) (lf 7315234853) (lf 7315234853)) (lf 53332287332377) (lf 3490145)) (node (node (lf 96217938911367) (lf 6715425577628246376478) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 9003074034455920082956) (lf 1499191) (lf 1499191)) (lf 7047258181) (lf 783715955829489692)) (node (node (lf 31337759285257) (lf 94563100852268) (lf 31337759285257) (lf 31337759285257)) (node (lf 855787295240175770) (lf 127556637229126) (lf 855787295240175770) (lf 855787295240175770)) (lf 7852433461) (lf 98966986031156)) (node (node (lf 6641602578041397330052) (lf 10402988040) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1035945575395639430) (lf 3391773) (lf 783720896249823248))) (node (node (node (lf 11208351879) (lf 7084261378811794538524) (lf 11208351879) (lf 11208351879)) (node (lf 7449468967) (lf 107762542297156) (lf 7449468967) (lf 7449468967)) (lf 1810643) (lf 3244399)) (node (node (lf 29139004497941) (lf 86867056361502) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 1098956382189502478) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892455) (lf 810737553727979550)) (node (node (lf 972861642219094152) (lf 864786790799114286) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12684992669) (lf 135255768875116) (lf 12684992669) (lf 12684992669)) (lf 7986913337) (lf 963875879145463872)) (node (node (lf 100617059360903) (lf 882790748511567884) (lf 100617059360903) (lf 100617059360903)) (lf 12249124504285601153092) (lf 3227943) (lf 864790088797028368)))) (node (node (node (node (lf 1597575) (lf 702645111196188696) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 747682760227078164) (lf 57727112224777) (lf 57727112224777)) (lf 1761367) (lf 3547567)) (node (node (lf 92369178402948) (lf 864776896805077020) (lf 92369178402948) (lf 92369178402948)) (node (lf 1369129474180087848) (lf 135249057988616) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 6376054815) (lf 3383707)) (node (node (lf 47830836387863) (lf 864783492532666408) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719541) (lf 127554355527716) (lf 106115288719541) (lf 106115288719541)) (lf 15906726059) (lf 810742501865848876)) (node (node (lf 10551960982613777399822) (lf 864790090944610356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197728441) (lf 9002983986652628320312) (lf 141300197728441) (lf 141300197728441)) (lf 2105537) (lf 774702701744422928))) (node (node (node (lf 4630683653) (lf 774702703892070424) (lf 4630683653) (lf 4630683653)) (node (lf 1044928033423917192) (lf 13288824902) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 972895731106496662) (lf 3539285)) (node (node (lf 85771370446980) (lf 774706002158518302) (lf 85771370446980) (lf 85771370446980)) (node (lf 93091568025198314593337364) (lf 90169349013516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1925351) (lf 774708756306296856)) (node (node (lf 100615985488007) (lf 810742496027377708) (lf 100615985488007) (lf 100615985488007)) (node (lf 516123) (lf 129754720993336) (lf 516123) (lf 516123)) (lf 2105577) (lf 107214061240366)) (node (node (lf 88255274414894044227608610) (lf 963875879145537600) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 97926681115941660810297348) (lf 3195149) (lf 810734797835190288))) (node (node (node (lf 4764803079) (lf 864774696439644184) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 1107975678689460260) (lf 130303739076749) (lf 130303739076749)) (lf 6510288921) (lf 3178857)) (node (node (lf 783713206178758790) (lf 7896017198347805163550) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855654) (lf 101164599672846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7852564549) (lf 819744752848519196)) (node (node (lf 10330573028832560988180) (lf 94564443127852) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 532541) (lf 127557845188696) (lf 532541) (lf 532541)) (lf 134706416615604) (lf 864791188510081078)) (node (node (lf 8412526040113556504708) (lf 882790748243132424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 57730333745223) (lf 3359007) (lf 94563100622864))) (node (node (node (lf 13356032135) (lf 6420241642551826022428) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 1044953871208480856) (lf 96218744414351) (lf 96218744414351)) (lf 1728667) (lf 3482023)) (node (node (lf 83417800140907063963435012) (lf 963857188119035934) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772813337) (lf 127553281785876) (lf 31339772813337) (lf 31339772813337)) (lf 7986864231) (lf 864780749256523806)) (node (node (lf 253979) (lf 864786792409727022) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 2097262) (lf 4362592287) (lf 4362592287)) (lf 7852466233) (lf 13086851144)) (node (node (lf 8486285992611741450374) (lf 1062934733606715404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12249124504285601103884) (lf 3211569) (lf 864791188308672528))))) (node (node (node (node (node (lf 548869) (lf 105558753935376) (lf 548869) (lf 548869)) (node (lf 57727112241189) (lf 698139315632504846) (lf 57727112241189) (lf 57727112241189)) (lf 5839167571) (lf 3408183)) (node (node (lf 79790579942186610048679940) (lf 7084333436405832597532) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 104465350049934) (lf 5534662808028219293704) (lf 104465350049934) (lf 104465350049934)) (lf 794717) (lf 3506553)) (node (node (lf 99516339626131) (lf 774711500521963560) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772715033) (lf 1153055654958497812) (lf 31339772715033) (lf 31339772715033)) (lf 16577798375) (lf 107212987531294)) (node (node (lf 1286173) (lf 963865983540953134) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 8560036937906308562980) (lf 12953575599) (lf 12953575599)) (lf 208914994790492) (lf 117653516156995))) (node (node (node (lf 1597587) (lf 7084261376612771282968) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 85222084165652) (lf 101716168335525) (lf 101716168335525)) (lf 103367511432038939215151174) (lf 3162439)) (node (node (lf 11476787339) (lf 6420223629252828135454) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 7305793433487435923464) (lf 12148170899) (lf 12148170899)) (lf 193520556818520) (lf 95668450738192)) (node (node (lf 87421443301523) (lf 92365419806760) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288703145) (lf 101166210285606) (lf 106115288703145) (lf 106115288703145)) (lf 15906726061) (lf 878307491996762156)) (node (node (lf 303139) (lf 98962489638964) (lf 303139) (lf 303139)) (node (lf 565315) (lf 9002983993249698086980) (lf 565315) (lf 565315)) (lf 3350935) (lf 83567715745808))) (node (node (node (lf 13221568645) (lf 7084333434206809341976) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 1269870) (lf 11611234443) (lf 11611234443)) (lf 5973401685) (lf 3391835)) (node (node (lf 17043571204103) (lf 6641611579735509680158) (lf 17043571204103) (lf 17043571204103)) (node (lf 134702591025301) (lf 118756651761676) (lf 134702591025301) (lf 134702591025301)) (lf 1925315) (lf 83569326710808)) (node (node (lf 7896026202252887867526) (lf 819749695282135084) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548443) (lf 108864805060676) (lf 1548443) (lf 1548443)) (lf 16577880275) (lf 864790095440904244)) (node (node (lf 95119098552453) (lf 117653516222536) (lf 95119098552453) (lf 95119098552453)) (lf 125357547602052) (lf 3293461) (lf 86867861291024))) (node (node (node (lf 4764917767) (lf 963853888912949272) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674252) (lf 882806692436803640) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1777816) (lf 3178861)) (node (node (lf 1543675923) (lf 819742000042917918) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418983) (lf 129751902421006) (lf 135801968418983) (lf 135801968418983)) (lf 16443613413) (lf 85767544659996)) (node (node (lf 119307280507017) (lf 7896017207143898185774) (lf 119307280507017) (lf 119307280507017)) (node (lf 499757) (lf 17181638744) (lf 499757) (lf 499757)) (lf 16577880279) (lf 107214598307894)) (node (node (lf 88859811084653856798556166) (lf 698136016963354636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 57729259970569) (lf 3195173) (lf 819750793317302288)))) (node (node (node (node (lf 1138821) (lf 6443040784) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 747682759824424974) (lf 31338833174537) (lf 31338833174537)) (lf 64327403610181) (lf 3391803)) (node (node (lf 79791760605869320014209028) (lf 7084360458003596869660) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 4362461225) (lf 91268592222216) (lf 4362461225) (lf 4362461225)) (lf 6241820701) (lf 3375485)) (node (node (lf 99516339626117) (lf 7895990182247599030312) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543157) (lf 127553416003606) (lf 4362543157) (lf 4362543157)) (lf 15503777959) (lf 86867861594142)) (node (node (lf 121506572181645) (lf 819754093060210740) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292319) (lf 8560118002699601379364) (lf 12819292319) (lf 12819292319)) (lf 1711431637323710524) (lf 117658683621460))) (node (node (node (lf 1409359877) (lf 6420223625954293252120) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160359) (lf 882790749182656534) (lf 128105521160359) (lf 128105521160359)) (lf 135804250415315) (lf 3457353)) (node (node (lf 42333143965709) (lf 756691603649003550) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 7969885227341442498568) (lf 1482805) (lf 1482805)) (lf 843843) (lf 13086818320)) (node (node (lf 100615985504407) (lf 7084333445201925619756) (lf 100615985504407) (lf 100615985504407)) (node (lf 864792845495992488) (lf 134151559610406) (lf 864792845495992488) (lf 864792845495992488)) (lf 1648378493627318318) (lf 107213927055404)) (node (node (lf 1351843) (lf 7896071254737473241142) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 8560262136579375169606) (lf 1614019) (lf 1614019)) (lf 3547567) (lf 83569326358544))) (node (node (node (lf 11074183301) (lf 6715425574329711493144) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 747687708499165220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5973401625) (lf 3408225)) (node (node (lf 96217938911371) (lf 783713202218582046) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 134149814779916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8929278100447367282850) (lf 756694358065217564)) (node (node (lf 48929945346069) (lf 864785692092792876) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466539) (lf 135253084520516) (lf 1466539) (lf 1466539)) (lf 958549) (lf 98961684193332)) (node (node (lf 99517413499013) (lf 117654187327572) (lf 99517413499013) (lf 99517413499013)) (lf 98531217821732469624815622) (lf 3424537) (lf 864783491727163408))) (node (node (node (lf 11208302727) (lf 963853889584152600) (lf 11208302727) (lf 11208302727)) (node (lf 3154468903) (lf 972885282054144068) (lf 3154468903) (lf 3154468903)) (lf 778323) (lf 3342701)) (node (node (lf 7748434236364146507923) (lf 7896071241543333707806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 17181032462) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16443547813) (lf 107212853477404)) (node (node (lf 119309428007061) (lf 819750794793762862) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559197) (lf 135255500439656) (lf 12953559197) (lf 12953559197)) (lf 16577650871) (lf 107215269232704)) (node (node (lf 127005338443943) (lf 738675560435449868) (lf 127005338443943) (lf 127005338443943)) (lf 1663115) (lf 3326245) (lf 95663149137936)))) (node (node (node (node (lf 1138823) (lf 6443139088) (lf 1138823) (lf 1138823)) (node (lf 2751766537) (lf 85221681512462) (lf 2751766537) (lf 2751766537)) (lf 102762974726248130400632900) (lf 3440961)) (node (node (lf 92368171745412) (lf 819740900531290140) (lf 92368171745412) (lf 92368171745412)) (node (lf 3020234769) (lf 118756383326216) (lf 3020234769) (lf 3020234769)) (lf 1810588) (lf 3473789)) (node (node (lf 810733704834072708) (lf 810740298346299432) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543145) (lf 91270471270436) (lf 4362543145) (lf 4362543145)) (lf 15638241449) (lf 107213658783784)) (node (node (lf 10551816850382935736334) (lf 864790089602433076) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564831) (lf 1153040263003439142) (lf 1564831) (lf 1564831)) (lf 17181884606) (lf 13087014996))) (node (node (node (lf 2483134469) (lf 6641602569237720039448) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 11141341222) (lf 128105521160329) (lf 128105521160329)) (lf 135804116164807) (lf 3490125)) (node (node (lf 95118293049483) (lf 6641602572536254922782) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864341) (lf 9002983960264349253640) (lf 64325255864341) (lf 64325255864341)) (lf 1990885) (lf 734172511369134104)) (node (node (lf 118209782161559) (lf 783720899605282860) (lf 118209782161559) (lf 118209782161559)) (node (lf 499763) (lf 108863999754296) (lf 499763) (lf 499763)) (lf 17248919785) (lf 810743601377476654)) (node (node (lf 1351717) (lf 105558754000960) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 140751984771160) (lf 1613893) (lf 1613893)) (lf 3227913) (lf 756691601501437968))) (node (node (node (lf 1006706695) (lf 810731502253277208) (lf 1006706695) (lf 1006706695)) (node (lf 7315234829) (lf 1044925283906158628) (lf 7315234829) (lf 7315234829)) (lf 5973385289) (lf 3514795)) (node (node (lf 10671480967) (lf 7084360459103108497438) (lf 10671480967) (lf 10671480967)) (node (lf 31339772698647) (lf 82472901722126) (lf 31339772698647) (lf 31339772698647)) (lf 7047258149) (lf 878297595318222876)) (node (node (lf 48929945329673) (lf 94564443029548) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575925) (lf 134153707094086) (lf 4362575925) (lf 4362575925)) (lf 16443654372) (lf 98962489499700)) (node (node (lf 8412526040113757855906) (lf 738675560167014408) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 48933166964805) (lf 3440925) (lf 810742494416699408))) (node (node (node (lf 13355835527) (lf 7895918118056491204636) (lf 13355835527) (lf 13355835527)) (node (lf 7449468943) (lf 1107993270875504708) (lf 7449468943) (lf 7449468943)) (lf 1810635) (lf 3285391)) (node (node (lf 46731190542357) (lf 963857187447865374) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 101165002326036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7449944167) (lf 810734798842003486)) (node (node (lf 972878684850667656) (lf 864786791067549742) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 17181802604) (lf 1564735) (lf 1564735)) (lf 7986683961) (lf 105564055797824)) (node (node (lf 127005875364007) (lf 891797947766325260) (lf 127005875364007) (lf 127005875364007)) (lf 12249052438445024641036) (lf 3309863) (lf 98961684070416)))) (node (node (node (node (lf 1204363) (lf 6346391613663047041048) (lf 1204363) (lf 1204363)) (node (lf 3825541129) (lf 828747553519894548) (lf 3825541129) (lf 3825541129)) (lf 65426915254343) (lf 3195205)) (node (node (lf 1138699) (lf 85768350040092) (lf 1138699) (lf 1138699)) (node (lf 1369119578441187344) (lf 17180983304) (lf 1369119578441187344) (lf 1369119578441187344)) (lf 1585320401457348696) (lf 89620666875920)) (node (node (lf 47832447000599) (lf 864783493069537320) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974313) (lf 129753378816036) (lf 101717107974313) (lf 101717107974313)) (lf 129758144315562) (lf 810742495423397932)) (node (node (lf 855771350710796430) (lf 98961684234292) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304824) (lf 7969885260326791331908) (lf 106115624304824) (lf 106115624304824)) (lf 3162371) (lf 783709901133381648))) (node (node (node (lf 4630814725) (lf 7895981166252251250712) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468488) (lf 14496235547) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1108004270019068054) (lf 3359063)) (node (node (lf 94567463469188) (lf 774706002426953758) (lf 94567463469188) (lf 94567463469188)) (node (lf 101716973740197) (lf 91268860657676) (lf 101716973740197) (lf 101716973740197)) (lf 1990887) (lf 810731500307120152)) (node (node (lf 118208171532423) (lf 810742496564248620) (lf 118208171532423) (lf 118208171532423)) (node (lf 11584834534455200006170) (lf 12348932152) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 17181802728) (lf 95668450983982)) (node (node (lf 88255274378863047984037892) (lf 105559559340096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 97926681115943859833552900) (lf 3162383) (lf 819741997224149008))) (node (node (node (lf 1543626759) (lf 864774696976515096) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884109) (lf 882796796832153638) (lf 130304812884109) (lf 130304812884109)) (lf 5973286937) (lf 3211625)) (node (node (lf 9346855575561) (lf 810734800788160542) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 107761669537806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6778560549) (lf 819740898585133084)) (node (node (lf 10330573028832560988168) (lf 963864884700430380) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094074925) (lf 129756868477016) (lf 4094074925) (lf 4094074925)) (lf 134706416615604) (lf 100066497560630)) (node (node (lf 1368103) (lf 891797947497889800) (lf 1368103) (lf 1368103)) (lf 48933166964745) (lf 3408159) (lf 94563637493776))) (node (node (node (lf 1122313) (lf 774704902915325980) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 1062977065811017832) (lf 855780147877691534) (lf 855780147877691534)) (lf 1663131) (lf 3252619)) (node (node (lf 83418980732527781374738436) (lf 6420241649148895789096) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655861) (lf 129752305074196) (lf 3825655861) (lf 3825655861)) (lf 7449927751) (lf 864777994370547742)) (node (node (lf 1286299) (lf 963865983540854830) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 135256305746036) (lf 4228309039) (lf 4228309039)) (lf 7047159865) (lf 13086916680)) (node (node (lf 8486322021408760414342) (lf 85221547294732) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1663175) (lf 3244337) (lf 100060658843664))))) (node (node (node (node (node (lf 548883) (lf 963875879145439248) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 698140415144149006) (lf 3825541159) (lf 3825541159)) (lf 14430134419) (lf 3424567)) (node (node (lf 79791760605864921497911300) (lf 783712102706954268) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154485289) (lf 78074452492296) (lf 3154485289) (lf 3154485289)) (lf 6510321693) (lf 3539321)) (node (node (lf 86321931657349) (lf 774711501327269928) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825655849) (lf 101165136543766) (lf 3825655849) (lf 3825655849)) (lf 15638257831) (lf 89620801552414)) (node (node (lf 10478164998020038606868) (lf 95663954755630) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575583) (lf 747687705479266340) (lf 12953575583) (lf 12953575583)) (lf 208914994790460) (lf 10939531340))) (node (node (node (lf 7158066364012550996100) (lf 711652309645639704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 1107970730417373204) (lf 92919941079177) (lf 92919941079177)) (lf 103366625961301253300994070) (lf 3211591)) (node (node (lf 7453250302387237781643) (lf 6641584558137745408030) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 7969876220142187741192) (lf 16308936883) (lf 16308936883)) (lf 193520556802136) (lf 98966985670672)) (node (node (lf 100615582834835) (lf 92365419872296) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288703129) (lf 118758396592166) (lf 106115288703129) (lf 106115288703129)) (lf 15906676909) (lf 107213927022636)) (node (node (lf 319523) (lf 963869282746941492) (lf 319523) (lf 319523)) (node (lf 581699) (lf 1153040265016705092) (lf 581699) (lf 581699)) (lf 3416479) (lf 83567984181264))) (node (node (node (lf 10000375941) (lf 783709903146827800) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 16375513115) (lf 15772000427) (lf 15772000427)) (lf 48934106603545) (lf 3490139)) (node (node (lf 25840603766799) (lf 6715398556030482104350) (lf 25840603766799) (lf 25840603766799)) (node (lf 6936804533563976614036) (lf 127552744914956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1925283) (lf 107212585041944)) (node (node (lf 1253401) (lf 7896026213243641315372) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 118760409858116) (lf 1564851) (lf 1564851)) (lf 16577880243) (lf 864790088998453300)) (node (node (lf 125905692598437) (lf 6443139144) (lf 125905692598437) (lf 125905692598437)) (lf 1630279) (lf 3162391) (lf 774711497837576208))) (node (node (node (lf 4765048839) (lf 83569326751768) (lf 4765048839) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 101165472530488) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 778333) (lf 3195245)) (node (node (lf 10134659219) (lf 864777994706092062) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 9530359822) (lf 135802505322663) (lf 135802505322663)) (lf 15906676933) (lf 963859940924637212)) (node (node (lf 119309428007063) (lf 810743596881182766) (lf 119309428007063) (lf 119309428007063)) (node (lf 499741) (lf 129757942218856) (lf 499741) (lf 499741)) (lf 16577880247) (lf 107215269199936)) (node (node (lf 88859811120682653817520134) (lf 698139315498287116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 57730333745161) (lf 3227941) (lf 864786790262095888)))) (node (node (node (node (lf 1204357) (lf 5637767184) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 882790748645785614) (lf 57728185999399) (lf 57728185999399)) (lf 48933972254741) (lf 3350935)) (node (node (lf 92919001325703) (lf 7896017197248293535772) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154452497) (lf 101164197019656) (lf 3154452497) (lf 3154452497)) (lf 761933) (lf 3391869)) (node (node (lf 6641530511650192507012) (lf 783718700582027304) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825639465) (lf 134150485868566) (lf 3825639465) (lf 3825639465)) (lf 1908841) (lf 774711505823563816)) (node (node (lf 846763051944411276) (lf 819754093865517108) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564855) (lf 1153040262869221412) (lf 1564855) (lf 1564855)) (lf 17249001663) (lf 117653516222531))) (node (node (node (lf 2483101701) (lf 756688305114120216) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402121) (lf 1044920335768289302) (lf 128104447402121) (lf 128104447402121)) (lf 135804250415303) (lf 3391821)) (node (node (lf 42334217707533) (lf 7895963155152276619294) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638579221) (lf 8560181037701221892104) (lf 31339638579221) (lf 31339638579221)) (lf 106994141370981130044981282) (lf 10939367440)) (node (node (lf 118208171548823) (lf 783720898263105580) (lf 118208171548823) (lf 118208171548823)) (node (lf 864792845495992472) (lf 135251071254566) (lf 864792845495992472) (lf 864792845495992472)) (lf 1648378493627318318) (lf 94563637682220)) (node (node (lf 1368227) (lf 864791190456238134) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 1153040265150922822) (lf 1630403) (lf 1630403)) (lf 3383707) (lf 783712100156669968))) (node (node (node (lf 13221666949) (lf 7084360455804573614104) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 828752501791981604) (lf 1417261) (lf 1417261)) (lf 53332287332425) (lf 3440993)) (node (node (lf 10671480971) (lf 7895990176750040891422) (lf 10671480971) (lf 10671480971)) (node (lf 9002857884217955877012) (lf 135249326424076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7315726437) (lf 774708756574732316)) (node (node (lf 31337759301641) (lf 7896071249239915102252) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466523) (lf 17181474884) (lf 1466523) (lf 1466523)) (lf 958517) (lf 963869287243235380)) (node (node (lf 125906229502117) (lf 698134917183275016) (lf 125906229502117) (lf 125906229502117)) (lf 12027736550504384708614) (lf 3490073) (lf 92364614205456))) (node (node (node (lf 13355786375) (lf 6346391615862070296604) (lf 13355786375) (lf 13355786375)) (node (lf 7449468971) (lf 1044942876092203076) (lf 7449468971) (lf 7449468971)) (lf 778315) (lf 3162479)) (node (node (lf 1220629) (lf 864777996316704798) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 9002758783581515202574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15369543845) (lf 774708756708950046)) (node (node (lf 119309428007049) (lf 819750795330633774) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 17181769832) (lf 12685058221) (lf 12685058221)) (lf 1112522164304265398) (lf 105564055699520)) (node (node (lf 100616656707719) (lf 747682759690207244) (lf 100616656707719) (lf 100616656707719)) (lf 59928551710789) (lf 3162407) (lf 963865983540641808)))) (node (node (node (node (lf 1204359) (lf 117654187327504) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 698140415546802196) (lf 7046766629) (lf 7046766629)) (lf 102762974726248130400632852) (lf 3506497)) (node (node (lf 756688309476966532) (lf 864776895462899740) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4362444817) (lf 127552476479496) (lf 4362444817) (lf 4362444817)) (lf 6510338135) (lf 3506557)) (node (node (lf 1237015) (lf 819747496258879528) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 107763145932836) (lf 4362543129) (lf 4362543129)) (lf 128108541542568) (lf 783720904101576748)) (node (node (lf 10551960965571011592206) (lf 864790090139303988) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 1153055656166457382) (lf 1581121) (lf 1581121)) (lf 2097342) (lf 117654187327555))) (node (node (node (lf 4630618117) (lf 6715389545532692463640) (lf 4630618117) (lf 4630618117)) (node (lf 828755251310133384) (lf 13153894427) (lf 828755251310133384) (lf 828755251310133384)) (lf 135804116164759) (lf 3391829)) (node (node (lf 95118293049477) (lf 6715389548831227346974) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 1153040260990173192) (lf 64324987297813) (lf 64324987297813)) (lf 1876163) (lf 711652308504789016)) (node (node (lf 100615985488019) (lf 6715425585324827770924) (lf 100615985488019) (lf 100615985488019)) (node (lf 499739) (lf 118759604551736) (lf 499739) (lf 499739)) (lf 1941737) (lf 864786796906020910)) (node (node (lf 29140078370853) (lf 105559559307328) (lf 29140078370853) (lf 29140078370853)) (lf 46734412161093) (lf 3293449) (lf 774706000279355408))) (node (node (node (lf 1543577607) (lf 7084369463003828371480) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 1062939682415673380) (lf 59926403915789) (lf 59926403915789)) (lf 5973385241) (lf 3539297)) (node (node (lf 11745222791) (lf 810734799445983262) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508503) (lf 90169483231246) (lf 65424767508503) (lf 65424767508503)) (lf 7315693637) (lf 810737553593761820)) (node (node (lf 48932092846101) (lf 963864884029259820) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575917) (lf 135253218738246) (lf 4362575917) (lf 4362575917)) (lf 134706416615604) (lf 107214464090164)) (node (node (lf 8412490009117514285188) (lf 747682759421771784) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 57729259987013) (lf 3490077) (lf 819749693805658128))) (node (node (node (lf 11208417415) (lf 711654509474201628) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 1062958374113345606) (lf 61026049810471) (lf 61026049810471)) (lf 1810587) (lf 3309935)) (node (node (lf 46732801155093) (lf 963857187447930910) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 107762072190996) (lf 1515577) (lf 1515577)) (lf 7047274567) (lf 878300893987373086)) (node (node (lf 972878684850651272) (lf 864786791604420654) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592311) (lf 16375513198) (lf 4362592311) (lf 4362592311)) (lf 7852597337) (lf 105559559266368)) (node (node (lf 6715398561535624495238) (lf 972862741059141644) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12249124496039062568972) (lf 3326247) (lf 963869282075574288)))) (node (node (node (node (lf 1335435) (lf 6420178589958019465240) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 882790749048438804) (lf 7046897705) (lf 7046897705)) (lf 48934106488855) (lf 3260741)) (node (node (lf 1006739467) (lf 85768350105628) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 9002749773083725561864) (lf 1466419) (lf 1466419)) (lf 1585320401457348696) (lf 92369915805712)) (node (node (lf 30238650327059) (lf 864783493874843688) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107974297) (lf 134151425392676) (lf 101717107974297) (lf 101717107974297)) (lf 1941613) (lf 819749701120606252)) (node (node (lf 87421510402190) (lf 98961684267060) (lf 87421510402190) (lf 87421510402190)) (node (lf 140750441922748) (lf 8560181070686570725444) (lf 140750441922748) (lf 140750441922748)) (lf 3187075) (lf 810731499300257808))) (node (node (node (lf 9463472261) (lf 774702705234247704) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962452104) (lf 14496784472) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1108004270018969750) (lf 3408215)) (node (node (lf 94568470126730) (lf 774706002963824670) (lf 94568470126730) (lf 94568470126730)) (node (lf 103916265447589) (lf 101164465455116) (lf 103916265447589) (lf 103916265447589)) (lf 1892547) (lf 864780748853870616)) (node (node (lf 118209782210711) (lf 7896017206044386557996) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 134152767569976) (lf 1564861) (lf 1564861)) (lf 1990771) (lf 107214061273134)) (node (node (lf 88255274414891845003001860) (lf 963875879145603136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 15302435010) (lf 3211535) (lf 864777994168942608))) (node (node (node (lf 2617368583) (lf 7896071238244798824472) (lf 2617368583) (lf 2617368583)) (node (lf 846771849111306380) (lf 1044926383417786406) (lf 846771849111306380) (lf 846771849111306380)) (lf 1777878) (lf 3228009)) (node (node (lf 1140973581) (lf 7084369466302363254814) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 108861181181966) (lf 101717107859607) (lf 101717107859607)) (lf 16443580645) (lf 864780749122306076)) (node (node (lf 10330573028832560971784) (lf 7084360467899201519662) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4094074909) (lf 14496415832) (lf 4094074909) (lf 4094074909)) (lf 16443539636) (lf 100061195821110)) (node (node (lf 30239724216359) (lf 1044920334828765192) (lf 30239724216359) (lf 30239724216359)) (lf 57729259986953) (lf 3440927) (lf 963864884028997648))) (node (node (node (lf 22541666230281) (lf 7895981168451274506268) (lf 22541666230281) (lf 22541666230281)) (node (lf 104465350082726) (lf 127553751597160) (lf 104465350082726) (lf 104465350082726)) (lf 120960373571738) (lf 3375481)) (node (node (lf 83418980840614172431630340) (lf 7084324435803647606824) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558569) (lf 134150351650836) (lf 35737953558569) (lf 35737953558569)) (lf 7449927719) (lf 878307491057238046)) (node (node (lf 1302683) (lf 95663954657326) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 17181868148) (lf 4228309023) (lf 4228309023)) (lf 1693418338862694456) (lf 13087014984)) (node (node (lf 8486322024707295297670) (lf 1098963530625744908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1663119) (lf 3309873) (lf 963870381587218448))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105559559241744) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 10403037198) (lf 2751782921) (lf 2751782921)) (lf 16309182611) (lf 3522871)) (node (node (lf 79791760605869319544422404) (lf 7895990175650529263644) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 4362461229) (lf 6789041405042750504968) (lf 4362461229) (lf 4362461229)) (lf 6241820749) (lf 3187075)) (node (node (lf 99516339658901) (lf 7084333443002902364200) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655833) (lf 108861718052886) (lf 3825655833) (lf 3825655833)) (lf 16577781959) (lf 86867056287774)) (node (node (lf 10478164998020038606860) (lf 963865984212058158) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581247) (lf 9002758795676143108132) (lf 1581247) (lf 1581247)) (lf 208914994659388) (lf 6443073603))) (node (node (node (lf 1089541) (lf 7895918115857467949080) (lf 1089541) (lf 1089541)) (node (lf 128104447402149) (lf 10403102742) (lf 128104447402149) (lf 128104447402149)) (lf 103367511432038939215151126) (lf 3293511)) (node (node (lf 1155085) (lf 6715371534432717832222) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 8560172030501967134728) (lf 12282388627) (lf 12282388627)) (lf 827459) (lf 105564055535632)) (node (node (lf 118207768879251) (lf 963862685677174824) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973658265) (lf 127554489745446) (lf 101716973658265) (lf 101716973658265)) (lf 130307833233580) (lf 94563100622883)) (node (node (lf 352291) (lf 864791188845625398) (lf 352291) (lf 352291)) (node (lf 614467) (lf 1098986069003452484) (lf 614467) (lf 614467)) (lf 3449251) (lf 83568521052176))) (node (node (node (lf 11074117765) (lf 7895990173451506008088) (lf 11074117765) (lf 11074117765)) (node (lf 11745452171) (lf 16510050422) (lf 11745452171) (lf 11745452171)) (lf 6510288983) (lf 3318163)) (node (node (lf 81604190059559036492267526) (lf 7084333437505344225310) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002857885867424759972) (lf 129751768203276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1990851) (lf 734173611149213724)) (node (node (lf 13745439023113) (lf 819749696624312364) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564843) (lf 127556503011396) (lf 1564843) (lf 1564843)) (lf 1108019665060905138) (lf 878307492533633076)) (node (node (lf 99517145063557) (lf 6443139148) (lf 99517145063557) (lf 99517145063557)) (lf 12027664485213765386246) (lf 3375385) (lf 783718697226534928))) (node (node (node (lf 9597689991) (lf 83569326784536) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763625100) (lf 891820483057057819) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 761939) (lf 3244397)) (node (node (lf 12013723795) (lf 864777994974527518) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 134149948997646) (lf 135801968320663) (lf 135801968320663)) (lf 15906676901) (lf 89620667432988)) (node (node (lf 101715094446217) (lf 7084369475098456277038) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559221) (lf 15570157672) (lf 12953559221) (lf 12953559221)) (lf 16577781975) (lf 105564055633984)) (node (node (lf 100617059377319) (lf 698140415009931276) (lf 100617059377319) (lf 100617059377319)) (lf 12101532535098123534344) (lf 3260709) (lf 95662343831568)))) (node (node (node (node (lf 1335429) (lf 6443073552) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 972862741193359374) (lf 57727112241161) (lf 57727112241161)) (lf 64327403610133) (lf 3375425)) (node (node (lf 92919001325701) (lf 810733701276532764) (lf 92919001325701) (lf 92919001325701)) (node (lf 4362461201) (lf 107761266884616) (lf 4362461201) (lf 4362461201)) (lf 6241755165) (lf 3416479)) (node (node (lf 702645114753925252) (lf 7084360464600666636328) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825639449) (lf 135249997512726) (lf 3825639449) (lf 3825639449)) (lf 7047028777) (lf 810740302842593320)) (node (node (lf 990895282651873428) (lf 819754094670823476) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819226783) (lf 1153055656032239652) (lf 12819226783) (lf 12819226783)) (lf 2097398) (lf 10939531348))) (node (node (node (lf 4630585349) (lf 756688306724732952) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 85222218383382) (lf 101716168319113) (lf 101716168319113)) (lf 119311441649815) (lf 3440973)) (node (node (lf 42334217805837) (lf 756691605259616286) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638464533) (lf 1153030365385375752) (lf 31339638464533) (lf 31339638464533)) (lf 1892581) (lf 6442999824)) (node (node (lf 100615582834823) (lf 783720898799976492) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845495894168) (lf 17181229094) (lf 864792845495894168) (lf 864792845495894168)) (lf 201218077835310) (lf 963864884029186092)) (node (node (lf 1400995) (lf 100062001201206) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 1153049062452035672) (lf 1663171) (lf 1663171)) (lf 3178761) (lf 864776894657298448))) (node (node (node (lf 13221798021) (lf 810731500911099928) (lf 13221798021) (lf 13221798021)) (node (lf 3020201997) (lf 882795697320525860) (lf 3020201997) (lf 3020201997)) (lf 6510288981) (lf 3473761)) (node (node (lf 11745222795) (lf 783713203023888414) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 9002749775282748817420) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7852597349) (lf 878296495806578716)) (node (node (lf 48932092846103) (lf 864785692898099244) (lf 48932092846103) (lf 48932092846103)) (node (lf 1400987) (lf 118760544075846) (lf 1400987) (lf 1400987)) (lf 7852433461) (lf 963869282075697204)) (node (node (lf 125906229436549) (lf 698139315229851656) (lf 125906229436549) (lf 125906229436549)) (lf 14430036103) (lf 3375389) (lf 92365419511824))) (node (node (node (lf 10134610055) (lf 6715326497336932417564) (lf 10134610055) (lf 10134610055)) (node (lf 3154436111) (lf 1062957274601717828) (lf 3154436111) (lf 3154436111)) (lf 12765570287955020955674) (lf 3211631)) (node (node (lf 29139004465171) (lf 86867056328734) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076626847213796245654) (lf 9002893891570336563214) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9003074085041038983332) (lf 878296495940796446)) (node (node (lf 828746454143238280) (lf 819750796135940142) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058205) (lf 134156257230956) (lf 12685058205) (lf 12685058205)) (lf 7986913369) (lf 105558753960000)) (node (node (lf 127005875314855) (lf 828747552983023628) (lf 127005875314855) (lf 127005875314855)) (lf 59928551661581) (lf 3211559) (lf 95663954444304)))) (node (node (node (node (lf 1335431) (lf 6641530511643681980440) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 738675560972320788) (lf 57728185999397) (lf 57728185999397)) (lf 102762974726248130400518164) (lf 3522881)) (node (node (lf 92369178402950) (lf 7896071240443822080028) (lf 92369178402950) (lf 92369178402950)) (node (lf 4362412049) (lf 134149546344456) (lf 4362412049) (lf 4362412049)) (lf 6510338079) (lf 3539325)) (node (node (lf 30238650343447) (lf 819747497601056808) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825541145) (lf 118758262374436) (lf 3825541145) (lf 3825541145)) (lf 7449976939) (lf 878297596391964716)) (node (node (lf 10551960982613777399830) (lf 7896071253637961613364) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 9002893914660080746552) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 2015422) (lf 711652306021711888))) (node (node (node (lf 2483200005) (lf 7084324427007554584600) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962468516) (lf 13154607172) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 135804116066455) (lf 3424597)) (node (node (lf 774704907278172292) (lf 7084324430306089467934) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337380) (lf 78074720927756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1876131) (lf 878294296514854936)) (node (node (lf 118208171532435) (lf 7084360466799689891884) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 127555697705016) (lf 516147) (lf 516147)) (lf 2105581) (lf 878307492130979886)) (node (node (lf 88253503491431971867082756) (lf 105558754033728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 97926681079912863791333380) (lf 3326217) (lf 783713199668314128))) (node (node (node (lf 2617319431) (lf 819738701508034584) (lf 2617319431) (lf 2617319431)) (node (lf 95119232770189) (lf 90170356252708) (lf 95119232770189) (lf 95119232770189)) (lf 6510288969) (lf 3162467)) (node (node (lf 11745353871) (lf 810734799982854174) (lf 11745353871) (lf 11745353871)) (node (lf 65424633159703) (lf 91268994875406) (lf 65424633159703) (lf 65424633159703)) (lf 7315693605) (lf 810733699330375708)) (node (node (lf 48932092846089) (lf 94564443062316) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575901) (lf 17181491270) (lf 4362575901) (lf 4362575901)) (lf 16443654324) (lf 864791194952532022)) (node (node (lf 8412526037914533249156) (lf 828747552714588168) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 40136939708425) (lf 3522845) (lf 864785690750451728))) (node (node (node (lf 13355901063) (lf 6420223628153316507676) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 108862053924934) (lf 61026049777679) (lf 61026049777679)) (lf 1728715) (lf 3342703)) (node (node (lf 46732801187861) (lf 86867861733406) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 118757188632596) (lf 35737953558581) (lf 35737953558581)) (lf 7047274535) (lf 819741998096760862)) (node (node (lf 237595) (lf 7896071250339426730030) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 16509747310) (lf 4362592303) (lf 4362592303)) (lf 7852597305) (lf 107215269396544)) (node (node (lf 8486322024707362447522) (lf 1044920335097200652) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 12249124504285601153036) (lf 3178801) (lf 98962489376784)))) (node (node (node (node (lf 1597579) (lf 6641539518842936737816) (lf 1597579) (lf 1597579)) (node (lf 7046766601) (lf 972862741596012564) (lf 7046766601) (lf 7046766601)) (lf 65426915254295) (lf 3293509)) (node (node (lf 9597722763) (lf 963856088607408156) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 1153011673687425032) (lf 3691421747) (lf 3691421747)) (lf 1585320401457348696) (lf 94568939094032)) (node (node (lf 47832447049751) (lf 963862685005971496) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719513) (lf 135250937036836) (lf 106115288719513) (lf 106115288719513)) (lf 7315497005) (lf 864785697394393132)) (node (node (lf 104464276209814) (lf 963869282075770932) (lf 104464276209814) (lf 104464276209814)) (node (lf 140750441922744) (lf 1153030369411907652) (lf 140750441922744) (lf 140750441922744)) (lf 3260675) (lf 819738698689216528))) (node (node (node (lf 10000343173) (lf 6641611576436974796824) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 15570526312) (lf 1400875) (lf 1400875)) (lf 1108003719927611542) (lf 3424599)) (node (node (lf 94568470126724) (lf 7895981169550786134046) (lf 94568470126724) (lf 94568470126724)) (node (lf 101716973625493) (lf 107761535320076) (lf 101716973625493) (lf 101716973625493)) (lf 1892515) (lf 83568521404440)) (node (node (lf 6715326495144419672198) (lf 810742497369554988) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548467) (lf 135252279214136) (lf 1548467) (lf 1548467)) (lf 16577896691) (lf 819754099167117364)) (node (node (lf 88255274414894044026257412) (lf 105559559405632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 13222035588) (lf 3244303) (lf 86867055984656))) (node (node (node (lf 4764852231) (lf 864774697781821464) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763674276) (lf 1062940781927301158) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 14564376728) (lf 3309929)) (node (node (lf 1140973577) (lf 819741998700740638) (lf 1140973577) (lf 1140973577)) (node (lf 135802102669479) (lf 118756785979406) (lf 135802102669479) (lf 135802102669479)) (lf 15638241477) (lf 864776894858919964)) (node (node (lf 84122774184073) (lf 810743595539005486) (lf 84122774184073) (lf 84122774184073)) (node (lf 499765) (lf 134154915053656) (lf 499765) (lf 499765)) (lf 2023543) (lf 100066497658934)) (node (node (lf 88858040197222780681601030) (lf 1062934733338279944) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 57730333745221) (lf 3522847) (lf 94564442800144))) (node (node (node (lf 40133852274697) (lf 774704904257503260) (lf 40133852274697) (lf 40133852274697)) (node (lf 96218677297294) (lf 129752774852716) (lf 96218677297294) (lf 96218677297294)) (lf 6510321749) (lf 3424633)) (node (node (lf 86321931657363) (lf 774711499716657192) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558553) (lf 135249863294996) (lf 35737953558553) (lf 35737953558553)) (lf 7986798663) (lf 107212987498526)) (node (node (lf 1269907) (lf 95663149383726) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 17181884534) (lf 4228243487) (lf 4228243487)) (lf 1693418338057388088) (lf 5637767235)) (node (node (lf 1384489) (lf 1107970729880502284) (lf 1384489) (lf 1384489)) (lf 1630351) (lf 3424565) (lf 100062001020944))))))
set_option maxRecDepth 524288 in
private def p19454 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7e60d681f883ef06b40fb418d82f606320ecc1ab03b1075e0d581d683a706ac0e941d5835607520fac1ad03e90efe1d583be87a30eb41e84409876210220cec17d0339066e0be819a979b0d945e64c0d80ea303264ec5071939308603a8c208ce701e43394c138756304a657c34b068e0baa133c12300490986130834104cd31be01c8c6e987b082461e4cad89ca0f025edc38917b5044615581108c1b01ac11485b68beb18342fa4cab843a144261ec1a504e230f2606c1ad05ce303263ccc790a2132a60d682df0a1207da2dbc1ad0b6d18d6347863498df0e8c2688c6e87730e8c1dc41e5834a0792653c0db010907f603a81ad05ce07f2652c0cf004931de0d28c76994713dc6404c8989a213cc28840898a7e13a404445b78a1232222cec5b70b3a1442650c59d0b6d32560b38c94993f310c0414c9d875a01dc21b83d08cf7069427e82770a2e324c0f246658d1219922ddc6870b7519c633d86709937094c26a83ef18f532662f6829a992f05a464ac03f0129324e29685f50c1a19da642c4df1909182634c8609067532460a28460991f0e1c641c599073932060d2820719050f1e1d283c6988b05a401f80908bef01942fb8c44960306b458045f7990217d21e1c3ab078517b62fb85ec81171414116808a8b8b1a1c2e243c1875601241e04c7b8a2e148227fc0e302410b5e1d282d709fe311463d8626983f0eb42818c1e991b13ec29642e580b20f22171c2e305ca0d420fdc1ad03f5022e26f851481130b0c2ac4001811200040454c8b84e214b2644c2df03f532161d58c84990f17442ed4c73805e31ca642c04d078531160d2850103c930862828c20829b06940a682d3188a0222641c26f03c532063068629189931fe1c9819e98fb186c3124c7b8c8e17ca63ccb190cb131de13881e298eb13042a94c738746136420583b88d1b0eb43464c718a7e13a42654c6f881a0ee25ffc4e9186d16d616b8bfe89ff13fc21083ca85e3191c2da42ef85de0d141784c6d807a316a635c4dd0a2930b60d18c2c97ff06945ff4c69870e2faa633c143001a0242632c5f10b7f19ec2df4c63801a002409f4bff89ee01840f242cf8466025a165c2cf067e0b2a580c07917fd2bde1c8859495e70d641b1893682a72bdc579815316692bde0a8815715ed15765be8b21056a2c020e8c1ab008e07422abc55d0966155a630c0cd0049317e1c482e88cc303940a0459d8c1a198212ac59d0cb106ee0d1803304aa06ea62ec09f01b1316e04f80ba98b314fc2ac40e982fa03a423e4c57835a07f628481fc8c0b1a043024bc987562f22121c25f04ce090c05c41a1871e06820c8c17b0321315604f80b898a706040bd80b898a306bc12180249877016461d462397760ca4086459d8b3a188c1e44c4f802e132a626c50107930e941e443bd87560ef2625c3a500ca0f2a624c2a106a1311e1a1834f04b931160f28c438cae16ba620c54d0a961fca61fc0850bc7178c34485b08bf719ec2fd4c3d8a22078c32b86588bef1a1c2fb4c3b874a0f2404286230d0e16ba61cc4130d2218de3408636986f0eac346c043078515062a085528b4b1a342d2864b093d30d61ab83968cff1a442be85a78b4e19fa1dbc3a3076d30ce2f08b198d0e188a589cb13164e080458c4b13842a08245894c31834606ea617c069012130b615784d3006e06f2615c2410146036205fc3930b2902f605e800b017d2f2e1c58bca985305e41be8117032d11a61b1851f0b110fe632886530c29067e0be819e87eb0fd423483f8889b11fc226849a984f0e1c2ca4427884e0e8631f85dc873f06ac02084eb058208bc0eb409987420cf41cf40978132002404b4c25809a0efa2e5c6810b95308e1c88596984306b416e822b03f517ae26981ba8b870eb42f545a18b42170a60fc42d07a13076051827901b1306e154835098330eac0d5804f004919b6343866c982f284c23e4c159822196a609c4ed009e0f0230fc6470c3d304634485e28bd710bc1e845a38b4617aa052c1810149301e0e180248bbf0ffc14045ab8bbe12842d586548bb3301c2ec4c0f83fa14242cb4c0d8a1207ea605c1ad03f9039e073813e9813039409f4c078d321922602c2410501300e2b18567099530065fd84a0834305f406b81a08ce706b428581fc8c3b03f430e85c18ce61702333c67b0ccd186e344861a97ff142c0fd463b8d3218ea5fec5d10c952fee5e0864a8c7f169c31f4bf98c3e191c2f44bf78a9a0d7c2c34bf5848209f22bacbf50aea15dc59a4bf5966e15e45ac4bf3967a2d7c2bd8b6897e316a434a4bef97822f925f6c36907352f961ae8be497d70c945dc4be9835e06c41a84be78482098a5f2c4910a9a161a5f1cbd5072d2f8630885d18d1e17425efc1c106da0972074c0e9033d2f76201842697b70a845ecc24106da0d425ebc177092206125eacbc10c212f4e1b78bd1820e063a2d6c5ad0c76109a4b4c37706ea25a25e7c29f05b52f362488586979705f4095819e979313a41e14bc78bc2195e34385ec8c2f16ac30b44ad8b3a195c2564bc581ca00925e1c17d03412f06347868c977f183c5dec6990bb12eee1918bb986ce0e6a2eac36d04bd16a62d485d48973130425c817d033e04b4095856c831f05ec0c74bb782ee12141ab8184894b05e424b8379032d128e252846509452ed628d834f08f9) (ReplayFast.packedGroup 6 0x1c944fb853914011b3e1d583ef146d1a8652a817b0d9e1a844fc4d6394aa1c5e38b8d6308f605fc0c08d61035a00946b2c3ad0801358e0c0817d01b1356613980d913c5295652a8d5913f12956127825314a935866b0827304de29826b0c47b08ea11e45058271182d357e0bf818103aa06ac25a80248e570de41cb472982fe0604394872b004927566af8201042627526afca4b040e274a6aec215197732ec2f5410f896a0eb41d5817b021e094c39586cf0d4302ac350410f82fe05ec4f889f313d613540ea81ff0446089411389ef139a27dc01783e300b213d4288865f05e2021c0a28151021e2792392c343069e098c4fc817f030227ec6ad81ad0e4a00940ff8215096a07544f54d5b93f627e42668343069e098c0bf8349030227b413e82710e2e09444f581ab183200944f883ad13e601941ea86788e2f05fc0c087170e2a0092392c4f3099a05fc0c081ad004a0eac1d689f113e60f54288865916320b943928d5984a227aa172c1ad02fe060417281ff043e27340208025096a0752172c18102fe30644f884f3035a355c01283ad096a27cc0ea83d5044a0b944e64d57830205fc60c89f1004e010402589cd13ca0f8c5f985110822197c4fe82f109d6355c0a889ef0446074a6abc08719ca01644f18d5587fe27ca392c3ad13e60f543924d53823206520e9c2c103a5354605781869a9f079c190823a87630ec41d684388c0b18143094137826e04ec0124d4d88c610f26a5c247050135261c5813d033d351e096819e97fb12146a08bfd093d35165fe84a09a8706642ecc5d9093d35061b080a9030d34fe0f3827e9a7b041c1654283879e100213fc283068e09fa696c36f1a59169624084698b4a11a2697c56b1a5d262e1858301131532be0f38caf04f934061858d009a7701045c041f78a1207da69cc0a7031934de2418bf69a6b03fc202c40501d534ce03881f49a6334743484d2f82660bb2052c3eb014934b6083818c99ff03b467f4861889e2182695c67f179934a627381d2856f0a7c17d82b69a4f11fc227849a9a4b113c20a4d238a3e12342c54d21891a11a268fc4430a9615f268ec6370829346e0f88c5e9a3315942b48cb18a4a148c2654381870232c268bc69719e51a0e32086829a2b07041624d1385420b22688c5571731343e27283c29a1b154415c4cef891215f4677858685730d7c15c4d0b8c0a1772684c39104fa01c41404d078bae18e215cc2b90bfe1a442c34d05820e0b22681c1c1058d34062a7857c99ff15241644cfd80e20092676c08d0479266e2a5854d133508be1178cec99f712245fb4cf981e2061267bcbc117ed33d6244854b0b0d33ce2a58bcc99e30a7c3044cef8b4e1a42676c041012918ce319869499d713ac0e943f78d2618c41fb4ce987020c645dc4ce789b600ca672c05301be020a5e2c06f1789338e28081e2987f00b40708c3f19ad3386070800098df10446374cdf89da0f0266ec04703a9336e15781b68223136c0884cd98c7a108a66bc4d300653356017808699a7134c2798cbb0065329e0148053194d334621786868b3b16740424429885211f2667c049077d31de12b83508c8b137c1e0453189fa31da297c4fd0c8912a629784a90a6124461578910999b0a841764ccb8a0a1452664c50b03f1331e0b18c2e8bef01742fb40338066093c6184cc580720abc0de45f7813a03742fb4cc389d6075a660c2a107120bb265fc36d17cd32f60348161012932ee608865b0a211a3626f868c8c4300ec26d8cb9055e18842d181bc997310341dc4cb7985a17825fcc21507be136c6188bf9077132d60fd81f903ae2f6c0ea4111807604440de420f89ee083c0f14cb3804a04d406c4407880e15140754cb1863e0e6a655c49f0b3e192a651c2a10589320612484ca814302841254811888e113c4084c7d871a0d42638c5d1176d1ea622c84470f5130b658c8c2c98df13641dc48ab905a247c08c88aa98cf134433c468f84de078a2fbc26f0d1d0b4e16985f697170a8c0754b8180d6024a102c205171608245c04c6598fa0f2a626c043187b137c1e14c0f94a211f25f9c69909a200e432d861b0771218e223845910c52e0e02e826f09ee078a34cc4d10a2118a63148c2c88c3058c230468f819231940f146298c5217d40f14205843a08145c1468987262f0a003c5c1000d1a1e28583d08cf7017433d468180de319a0a6c20b029919e627b8c3c8ca713346554651835a303a2bac57517e5191e0298ca28c8b015c6404643875631c216bc06505ad17ae0d185ea830b05dc0c2419382f2064a0ccc179033106e60d181b8837f068c0df41b7834606da0dec1a30379061e0bb8186831305dc0c443bb87460eea0cbc179032d06560bc819483bf06940ef43cb874a0f2a0f1c1a503c507860d281e0879b0e941e6461987be31ba303c6190c0d175e30c85d68c17194c30546418ca61942319c6530c65173632985cc8c4f191c31346318cf218c2315c6790c5517fe34085fe8b3f1a3c2cf433b8d1e0cea316c68f0c5911be34c846e8c031a6430045b98d1216e22cdc6870b3511be320846e8c171914237459f8c8611ba19dc60b0675001e2cf80068b37166c00342cf82da0b3a0ddc4d7037530b60328c4c842f085c6164c25875630925f6c38317d9170e03b85c2983b01c460e40eb82fe03aa125c1af0495)) (q (ReplayFast.packedGroup 6 0x335a1a6c05907950b960bf817d085e050215ac4df1995089e2f18082815f02bc520421b80aa051c04141d394720f5451f410f80b2133410f83dd09ea1672057c0af001e00441a1834f04c611ec1a48475069a11e45da810f04fa089c0ff82b50426087c10d842105ca295c53e81d314c910861a6847913d627dc4f781d389c214142db81d285cb11d423d80af08f22ed41a78349021e09f411381ff056a084c10f821b05ca0a04013800f00220d0c13180e1084210ec1f786d28877094c3ec4421884229b426a8c9b07de0f5c334861f076d108627d83a504a6145c2828421149a298c27084d519360fbc26586630e4e14f425644218a0a0d3423c8c210b6e108427081d38996074c2a34421878a11e421f8a4f145229641f7842112a90b960078011069a11e40278a5309e2293215ac22703fe0d3c1a4810f04fa11d423d8479176a02bc0078011069a0ad421d83b305ca085410889dd13ae13c628284df0b6e132c635854688770ad44e6810f1486145c13489d91936198c3368c8d0bf90ad6057804114aa010c1a1834f04c60d24087827d044e290c0bd8479056a0b944f88215042229b4531860d18420b3c5398a2b14d610ec20f887d12aa02ac3ee42b5869e0d2408780af0082295423a847b007e145c113827d04d2009c1a1826308f20ad44f58c9b0cc619b429684fb0bbe303a15ac1ff06860d3410a821109e20fbc4fb89e50a0a31ac4fe82cd08220ad449d44f189aa145c0bd887b0a42198c334866b0cda187c2d1852d077606fc27884f901ee07ec50d82df1449089e08780af004e089c2fc82e504a2135c61885e10cda194c4f0804314e1194e134834f0692145c29684fb0bfa010c2ef8a688bfb0d3c1a485df13b517e61a1834f04c609a41a482810bf217f428b8653139a326c33185df0cda32344ed4653808228c22fec9e10082295a2fcc4d5004e05ec1288c310bc217942f4866d0cce187c2fc89fb13c20fbc01f887b1202194c1dd45f98a2e14b464d84fb1aa917b660885f885cb0b94027804313a50b964ec8041149d089e1a78349021e09f41408269015e009c1138a550bda135c61885e10bca19b42fd829b069e0d2413480e113f6177c28b852d09f627ca113c34f0692043c13e828104d202bc1a1826302fe060460c822701c227ec17285df0a2e27cc27d80590a5a0f243138674844f012c0c0817f183209a4013817d0e2e1c6c11382e504a60a6c2fc85fd0cca0bc464d8083143a05140a381511456298c392c2dd18c50b964f883d71aa9089e0c0817f183202142d885af0b66186c58c85fb0536094c4f889e509aa31bc4fe82e513ee089c2828c6a8e3727ec538825307de24040e381e7044624e44a182fb14c91c5e0c0817f183201646aa871707fe29da38bc253053617e43328c9b0da70ffc53445ed804e11ec23a847914aa27ac52b80e1053617e42fe866505e2326c527804d142e13fc2f6808289ff05fc0be814502a2051c5268a2905ba04fa087c10f09fe28c22f6c05907fe303a27fc5ed021e13fc0ff89d5042608540fc850513b913fe27f810f148629540dd85e50bf61b3c0c0817d01b2281a350c4971a8513fe2f68343069e098c057810f1486295423a847b08f22ed401389eb139a135c1098c310bc2195c35084ff13da015c29844ff8a2e27ac26b8027042630c4608865b0bd20bc42f085c50346003c00884ff13ee14141158c0b13de1b4c4f883a30e2e12b429e851309951c5e27c84fb13fe27cc60f83ff13ea278c0ab8ce48da727bc4f581a3001e00441a1834d009a137c4f282c509960abc29e871b095a13e42b289fe89ff13cc28883e307ba0f944f889f313ea013466886870ce627944f3841905a201540a384fe8d430d0c1a78263030205f46ac88fa8bdb27a4057804306860d3c131810f148629540c0817d0bda1a840dd85e50cce17ec64d86cf01b22832367c27301ba0a6a350c043030205f452783ef125a09cc06c8a088bdb010c2f68a4f07de1a822f6c1ff0086085410086a107de29b42f68a5a8d431a844964653811e288c0798838821f043c52145ed8a0a07e2087c18102fe3064057804106860d3c13185170bda194c4f889cd09aa043c4f681f909e214144fb821f1aad043e103810e8ca7094c32983ef125a2404350c28d0fb1194e12989d90ca6296c0fc850b0a0a29a453683dd043e23fa329c271040e23ea2f6c04b008206040bf8c19004e07fc0e386a104a61b3c4ec8a1d01c2194c52d827109fa015c14d85ed03c5194e0ff818102fe3064111822714c629b40a884f30da6194c6508ce08da70d241a683dd07ca29a453586730d0e142c2e1842d05d91b3e129817b07de135464d892d10f624e433482710c3e0edc1dd80f71432273c11383e314411a860ff8517008206040bf8c1913e2273426a810f13da089c4fb84f31aad043e13884fd00ae324c0f140af86860d3c131817f0692060435081ab036630646af8025075a1b3c0578253021e27ec4f889f313da356c13e827113ee08c44e683d70e7102be1d6834f02f60d244fc8a7f14de29d438b827d14be09c439e80af0da51c5e27d803503fe089411389df14f603841eb8059010a328434c46cf94820d0c1a78263030205fc35081ab004a06cc1a4810f04fa1c5a350c343069e098c0bf8349030229543948d6304fa06b401286a10d9e) (q (ReplayFast.packedGroup 6 0x115c431452b80ba1a3a247c361091d09de1b282768a4301b40d244ff80ca338a27cc3e118e5139e01c8c6e89c30d8c69144cf84122e0a0dec4fb04e606f2256c0790d0d123e2478d5089570d9424885d11782061467f8bcc88f7079c62f421b891e086a23cc38f01ae066a23ac43f09960a945ec42dd84820e445ec82a305b910fe0f58bf4887716646134427892a121424f4031884e065a003c09d0062001a1d9c4990232065a1a4c3930b250d0e095838b05d10b961a5833f0382097a16ec27d0502027c67e42d786b233d213bc491030d09660388c56844716ac0cc421b8156061a107c44f1365074e11185b6810f00bc26884f503a6021c2d885af0c362c641dc84430699074e27a802f09a211542258c65077106f628b852a82af015c1074111982204420a3c06901ca057c0a1405182fe0604028412189a20f7c33c411d865208d2000c11d000201b42dd8c53015d031e08b8a2680970244049816d046d000600089d10b76012c520834f0692139462980c7015e01ac033827b0242019c503412180d6074c519826f0fcd02160328084823b00044e840ef8076136c61840c798a61832044c019189d0216280862880030004025c5351481009e26d8cc4800312ac520834f02f60d240258001195a28fc1ee83e30cc629a46298009004e01140238a1d149e29c41ff828109a6283402980df04e61eb404280830a5a16c42d78a5b1822171428586870ce606f42e1841905a203bc0908a2a810b05140a3843a80a306ac0238024800328fc025807b148201441d68001004e00bc016802b023a32b404440018096014400083ad0956021408e8049008a011c10d80df07fe2832042c04b0002055c2558a41195a296c2ce8057141a037c0428d61018d0006025800102af00246294001800213441d98051095616746b0815700a6031c12ac0df0109031e2d782f10cae197c10780c682af282c0ab80570cf1000602883ad00960474022800101be09541ff8a0284ab0eb408e80470a1601e426884ab01be055c12c84f30cb6197c5f98c1105e2103412a808707fe10fa000c04b00a20eb408e8047008a1344255800104ee32245114277895601441d6811d0096011402384d1000209dc2d885af0c36195c2e28619075a0474023804500f60d3c1a482d70502194c339823d05ba142c21f8079191212b420c868685af030412c4277875a0474022804709a20004042805304b332240abc47b08ea11e41ff8c16800300240be865b0cbe186c60882f1077202140008055028a095450a872505ca055a12ac14d09fd086e0be8a4f143a134c53884f30a22196c32f8c1105e2085c000821b14c605143928a2a829b03d40de4089949e2874273866d04b2076415f823a80a3012c255817b00a2016427a808918a602f40138047049a295c2f58c330791022627a84ab02f6022462980bd004e0124023824d149e134c65d408989ea0164255825519110146255817b14ee314c1a180bd004e011c534824d14a2322460a85ea809712ac52080af0c1a0024028804b04ee01c4333808913da00a404282f10cbe343c0634089895602bc13b80711482012c33384e100de014430684f709f21484014802b13e6279c16b89fb13ca10840a684cf13de02244fe44f9815e014430684ab010a16bc32b820f04e212ac27b860d187629da270c0af00a218344fb8a5d14fa00a429e42d793ee279c4f689ff07ba0b5a13bc4f9009701ec0578079009608e41a48073069e09ec028800909562904687827714ba292c4f684e114b509de057805104ee29f452b89fb14e213861f18c3e84ef138462380af00a2183429885f305e2021438d827711f6177c1f185fc809702bc039807900ee0144306807b0c3e08ec60984ab009614bc5098a111416319c506452f8da616bc17886570cbe031c323852f14f9031e52e8a611912296a025c4ab1826148438d80c707c6198c52d8a2b0096191c50e85f305e2086a063c71b0a4227dc5168a5d0bf229b404e83e1018d1c6e50883e31419031e0638a790b5e012c10d8a208da7329c4f4461f815e01cc03c84ab1ac20d240578073069e01e413d860d0f8d12ae52081ff0a6a12ac30f86d30cda02bc03c81ff0a6a12ac369866d015e187c03884f88cdb011c33647178ad60bca255c4ab13a11b4e5188219147d19b6273825903a912ae33681ff0956024a336c06700da13e22ddc009095700f405743438092314a0f1c34f068605ec0c080b9017a011c12f41df87ae0f220d2c03d012504760bf8181035a01e401240c7834a16ec32b81e303be031c255811d0b3519ae24883650b1119a65df83968ccf02bc0048a3f07c60f746878a688cc70f8c1f28a6a8ca701e4664461f840e087c52e45ed87960a6e2f6829a81fb09c464c8530800f001c07e460d815e27a406e80e1140e019c4e840af815e14dc52444e589ca30da0e9c1d3146d17f64fb824f14a5177e2ef89f08bf328441378a5c8bbf093c527459d869e0d240c0817d04fa0362113c22719b5151e193823482af287c0ab8a1a8a7b021462185308a5b015c64f8530809705fc0bd804b057e05ac0864521805200bc4f844f988f61002278cbc70a611386016802913d5137e27283bc895b284c5118a2f0c8e038c0a38a6102420b44605443f80a6015450785c3140910ee1728a2a8843019433c43cb842a) (ReplayFast.packedGroup 6 0x289c034853f09ba00fc01284cb0302288a504c36d073625e4504885f060e2c8c1388b3a941700f40484a0986da0e6c4bc8939038208d4047808d13f223b448680c515ae09c457249f98ee61ddc4ab493986da0e6c49c49ef8aa60b324f1c1cd09ba0b1a4e9c36517ae175c68b49af80ce024c106c00b01b1082e4d7820d04162a524d7cb2704422a2a4abc19f12ae2f0a4bec07100ea2b4a491c07f13691d8e03481428ebf0c1c42f460d97b60004306851d03c517ce0378c2a8a4700340a1447583e609f21a1c1d30a4611d216ec06b18ad074e29285f282bb064c0ae8343113627ec0e9824117be02d40e0817b05ba0dd41ac8be312450b763b1875f05b9248e1b689228687064c14b882f06860572491c25f0a3a278c2c44921888a2f72480cbdf06960b120aec1930e72240418d836d03820a8416280ed06b2248434885cb051e21244be89ef00fe116c0ae492186360a842ce854913c6161a480c19313f624041ac83970c222f041478a0a922f0e344fc42fd80fa01fc49041d383260a5c0e982fd12460d0c44dc38903ce2fd21a1c921012e0d0c18a89d285fb0a84147836d0e7222240e0831b06b20b1c162854901da28345eb41d383260a5c48b89231136090414b836d04be074c0e082fc91370d6428e889b0b121a5434b85a90c2e26bc17fc37505fe0e5a17ec2fd1242025c4e9c07f1519248e1ac824106da2064417849103822f7c12f80a70a3a248a48bc28f03262404424896f05fe0d641cb86110ba22822188cbd7179a03b44e942fd85fa0c4417f891685fb215c17e882e945701f4040886494530e4c4f64a27854603941624a2586960b3250dc3590b0d28060e0834b05ca2f7c2998c55007a08e24fcc56b0b2d27961c5819f05c2165a4acc1c104c1255e0918a1c8b47168c33b4647838e0b122edc1c7059516de1c8827d0a121c6a2d8c55f184516161ab821a8327064c19389d103260c9c2c28343848234241c88343184516160c983270e7112ae033806f02e10d0e2db8bf48327064c083836f14020d0c15085b1058a13ac50d8c22868716144ac41938b0a28044f286470542079c1a182a108f604540f383891a7e09f40608341052a21fc46084ab06f2176c0c946478b0a0d6414a894710fe0dd44ab85d10c22191a4abc29506b2086c4ab49e58b0a2742491c5890fbb2fc413b4585940228941b6810702f60d641c88a2913ca2fa428e85230a4a1f7447182970b0a1a5c30b839713f211d418087628b0b16242c2848d12451f761c887dd0e352896500835914522894513869506ea16a44d74a2987222f6c000851d13c9289e1c88bf5035a09041b68359144a1a5434b85a90c2e0e5c4fc81c117be097c053851d0a46149413b80010dd611d2512c39117ea21ec1208c230a1210cc2c28bdf02123152511c24506a1099e09482669443019c049458586da07042c24a019402276250dc5650aa5280650d82a106b2280444d828f1412175c34b85870e7215242ce4a1f808e02ea50ec0d318c1286e480828f12de0d6418083970c222f045054585858a0b2c17285490a3a161250cc1c1046d285e1bf8198942b0354652417f82fe0a8c5ec4a1389220d945068184819703440654a118a961154677440786de0a8c08182c9080e154a507c91d0526253a506cbf1179927e618989f894170b5c4c249af9126086c4d74a099112086c4c04a0598ba002462d4a038aa60b1a500c36d071a0a8408381f98b620b140e081cd0aa612ec2b282eb05da01d40fc49ff8aa60b224fec103021600924acc29512b127962f989e48fbb05f41b781071a5a2f0c6a389fd18b6011c16282cb054a1f742a04959928e0c044ac49fd97ea2f6428482a50ad927ee18a830110ad27e6180891693ef15242be412b825611e24fac379062a19a41d949f386260c5441749f186ee0de446749ef862a21224f6c65100e22f0a1a7c34b06820d3c4ed40cb8196009230ac3af1ac917362e6861493d7251c17f883c91371234248889a93d30e4406b8c0493cf0fa428d49e584820db45fa8281197e097c0d6809f00e2078c0e081cb196a2f6425e82a30049278e2468489138d27864a7828912f1277e30c85d70d2e33cc4df49d78ac2347a4e9c54905991b4e2b486d2886709f44eb82808323308c23e85070a8610cc2b6418f831e274c0c849dd820e0b324edcbe919020d42471c37906ea238a4ecc28f052a24ca480c377120125661ac894712b20dd45f182d693af01c40fd49d3808a02ea4e8c297052a24124e7c38d1a32165a4e6c91d12ab0a344bc4939851a2472496c071047124366158c5d17bd24061ba896e90f70e446024863813e2f7a3f3c2a506a112ce25987dd895e15b2132c26505991eb61a88be9048a132a0e9c36d072209045fa8d0904be074c2cb473d8036050a39cc297051e2432394c06703391c9e03581f48e4b028c12542bb85760d4238dc3930b2d1b4e2b284ca8d1f0dd45f146878c2e0e5a336c2e1033d199e14a893e8cc7031408b81928c8f0c041cb462987160d4230fc11f0932065a30cc4911a8117f6150859c84cb0d2c13245f986de063a2f9c36d039a17ae120825e810f0f5404345df88fe34922e2c03b17f1077e02c81de8b870e3469745bb8932354a2d8c36f1a0916be1ae8cf88b3b0db46814593806e336a29ec21519a514be01c8cb88a5b)))) (q (q (ReplayFast.packedGroup 6 0x22724fdc72717e233ea4fcc309062e16ba4f9c1ab035a08da4f5c03d0171277e2b58c2293a3110c68049c58602263a4d7c59915ed25f62cc80988f131e242e9490197de1844432c30b072d1ca61b287288ee70a9c23d475f8bae1a5c5f247298ba22f045eb82b317991c9e1ae848b01ee0612342c49101ee3432330c375072d186612086188c3f0df430f46198b222fd22e6c11f09320b6c68581968a4713742aa420b89220d94105827687eb011c66141ef83de2cda022c047008a0b12124c2490a4602ea17ec351059a091c0e380ba8493004c00480ba83bb0f5404240759202068403a419386de1732084c553127101d630c83f500ea042418d86848213186448083f507120a84084819303ce11ec175827d13c2277c2b5834104920504330802312aa1b4a0c9c09703ba0bf2084c61912020fd41c482a103261ddc3b9872703ce11ec175827d024a15942b4834104922764265810912a91c9e03a86848c3333a41fa45cd820e25f469643f58e5201d43af872907ea0bd403a86190b9a0a5439388ec88b7219422d845513892196434845310c91c9e23189d1052a1c9c08b89bf08aa2a4c3198b088c331ca41fa8075064e064c50745cd929e20f446089530c320d64471811708b60e5c2e6815a8e530d9c64743f587ea27ac03a87290ebf251c14a89ac8e5301d439484630ebe2cd44e8829508b626d23afc9fb0ebd0bf617e8a8c8e5326bc41e88c10c32045c5468b050c67318c61743f593d6064c4da80750326253c39488991a5a26fc4dd80a70a3e0ed41fa86331a411ca603a872893d724041c88bb88c33186441e47278e4e274414a861893cf035c13f49d190be0a5441e440582061012342c9d1141d181e303868493c714242b649e1835e06b413e49df83e2346c037827e93b328544ec4139858a25540ea4135827204d401249d984fe352c0f88024905f11cc1f5818e85fb28ac17e882e939b11544e5406980d20242323c36f0216191a4d7c9eb129d1e262e581588f0b1e143c4802492fb255466e82c492ab0b1427582c892730dbc08582cb008e0632314c2a10c51248e4ec89e0921b08dc11e806b1815240603a843b121a0a3c480490d887601d44ec89788bb704242ed49018512253a39cc06f027d1ca64ef894e8e4f248c42f466397aa2f3230cc07f12a5183607989d28bbb0a842e145c9941a1862105c5d71201020610580811519140e08a8158862f2f841cb40318ac2100c24c803083ef122c0fb431198ba002462a412982520672101c1a111d907de079818483df080c591412f825e346a0eec9f3123a0c5c42f41018e72273203ac101072201d20aec3650435020610f8207172101d6080837302ba0e1c1c9838d12f223b44d6807505ea26d4040832710be198c08b8728810304041c3815d123a0574080838712a901d60ae8101070e25e41c988ed018a0e344d6834506da077403a81c10b3a0b142a4850310be045c4be8c09060e2c1203ac9ad123a07dc69981f50e4e02045448a8700ea0b5454141dd82ba04041c38979072623b4062838d135a0d141b681dd0382167416285490a06217c08b81c106da08d418881ef15a5140e0ae8101070e0d1c1b681070a0626fc44c85d709120d9434b858b0a3a097a0eec15d02020e1c4bc838d135a24740ee8081072623b40628a8b135e2b5a281c0ed020e22641a1c36517ad0c8e65889e709950c46033890c82030404306810104820c440ae85030ee61ddc1a18590810302044da4319857e0632188c10106220c641918503048216421a1c24106da070412f851d00020d0a2c8cc230a1210ca281cbf502010c465f6810182ba040417a83110a0625e42c888ed06fe17744e6459182020c442c8831b14511646654871a8a070c8c65485990b210c4608082f502ba140c4bc831111da0dfc2e485dd864e0c6c42f89ad022e198c2ee85cb136a01fc22d815a8e53177403f845b0b96056a2e4c15d0a062732188c15d0a0625e4146815d0a06247405f8863062101a60348728862305742818101064e217c4da845b00fe0bd44da885f033e2f0c08a815b0b9217445e083110ec626ec1df89bf01220ed4547431183820db444c8a0106ca0c42480c6970b15218e0cf806f17851d8e1b6810b016a0632282cc770319140e1b68c8285db0db44f141ef944e01a409f41ed8a06165a0cdcc2b18ba098a080c15d06da0e6c3bb877312f224e450481c103360a840f681ef0b3a0b14080823d09ba1414476890d018a2a1450380e114460d4455b84cb008a14fc62880e505d914161b6815d073635245e589c108be217c2258923152504060ae8a0903820db40cd82a1058a24e40f6839b12f21ddc480850511da24340628a0706a2314408080908a0b24045e58090833728240e0893906da0e6c4bc86730ec608f42828c0b00e201d40cd88ed018a2a1456e80e1156e191456d83d713691d8e1b6839b135a28240e0893912f21dcc3bb806b13f2217c3b188ed121a031408b8ad3144e04fa3b1c19f120207041b68a270ec6218c5e1490183820db401f803d1201218e09b8c5110c527e649c806b05ba2824116867306da0e6c4d68979011e26d44fc88ed121a031456e8ae915c22b6416a83d915a6058c56f4a0986da0e6c4e6493986da0e6c4bc87730eee24e40e08235046e28244d682a105d60ba42ce82c50a06) (ReplayFast.packedGroup 6 0x115c1074089850a0a243e5400b8b2e002c008800901b209f42c88509064e071c047851b047901de47f8453120501ce22788f080df034c45080d3052a1eca009c06f0026185448b838d0b2e028c22f810b0ad215941b7817b17d20a841a88073020610244ec807704961b4c65881cd04c2062c23e8089058e0bb432183fb0a5a2b7c5ae8b4516b62d645a78b17166a06f410e81110cdd02261618539184a13ba03bc06f0026042c1b7817b071a2fa430a8073020600942cb89170146117c150835105a20fa428c840100f201dc29c82e9057e0222039c0130c2a245c1c685970146117c2b4856506de05ec5f482a106a20b44066831b05be09fc0398a2319621b4c0e682cd09ba0226589852d15be2d74592867b16b5004e00983eb041901ce12584b1025901be0bd836f071a0a842cb80a3021615a42b28917010a01cc081840900de2f6c5118089039a05ec044852504c2062c1fe847c80e705ec1b7838d05420d4448b85970146117c2b4856517d203340ea82e106360b7c5ed8a231856022403981cd059a2f2426e82c881470a841b78107063a0332037c10b071a165c2b2836f02f62fa41508351122e021422f81d5020601bc4ec80d504f20eac1d681410a72317c18d82bf1626067422c86b680df0e342cb8565122e02140bd836f05420d445f4810b03aa040c22f80a30496130c258802500de01cc03883c305d20c6c15f8539059314b40ce41d585420dbc06682e1063604b425a84b10e4a276407584710bf104b60ea89ee82170024085812d041a11cc2fc420d871a165c2b4891707a21002096c91706de0e342cb82a10216033418e852d0259073e227885a825b245c1b7838d0b2e0a8408580cd063a117c16f831b05c21594008856902f6021409689db039e0634166804909ba0ffc0cecb09168a2d645898b4f07aa22aa096c0090419034e24b83791a8502160428688819b0b2429f829c810b0214066819d025a0e4c38d836f02f62fa435480d3080a101c50e8143098e12d42188422880f0dbc0bd82a3020614145134405880e10141d8c4630761101e259840714a62872096c3930e360dbc0bd8be90d520e4c4f489ed0b320cbc0e0812c833b0334042836f02f60e4c5f4871b122e0a845e58565033a0d44069845f13ca0a740818c51096a108e2a985390ae907b614782971055042632084a2819b1d8c042c1a102120dbc0bd839317d21c6c04282a106a207b40ce866d0199067638d8615033903360668725098612c450e8135080d07b6150871b0aca2f2c2af842305ea0c6c0f686830a0d1cf63e287d105221f1a283c7c50a0d1cde14a828f052e23ea391c4590afd07b60f687c50f350216084836f02f60e4c5f4871b010a0bd418c87230d53255c0cf4319862a0c64180879e86330c0441a8289108102161c98bc3072627b4084871b0abe021462d8d2d06321aa403487370a0e1f1429c823a8e6f042438d855f0d051aa60f687e2863334b41c989ed0b320cbc18c812d80d204b2202ca1d0546101218cc36f063102161c981090e36157c08580850e461aa43f1850706ee0d641cb86130b4e1f140e382cb0a9211642be45078a0e1faa354c393010a1c6c08487230abe1aa2391c36f1a8e34b449c84b30a820112042c393010a067a28dc5130a66132c2a983e9144a146a354c1ed0d070a3c14a892f0a0f0d6450841ed851e0a54418408582160e4c4f6836f0b3206346368049008e0214197812d8a7208e2042c39313da042438d836f02f6351c25c812d064e059439287e70ada07b42838b13010a111c22b891e810b2c945498b4f168a0a3c1eb8084833b067409a83eb193a1002211c36f02160a764aa89fe8493125421141fd8afa1a0c251415386c624aa09bc0130e79042614e836f02f60e4c5f4871b0b321a240d0819f10c60334354813719660a842b282e1021625540848a08826f1aa43d081fd149a09242188539026e0c1c0a946a98e6e1c8c14486a882a70dbc085818d18da011c11c832f02a62a3214ec71b0abe0e4c1b7817b0b322f2c0d08d471a5a12e4344819f04b229342598c5b008e1c9408a87e706a215b42a9829d03da24e417a832713ae2c4c48d836311f91f8e3cf87a705ae152c22783010cfd04b61b783930d1203340cf81150e3606842af817b17d204b425c89570966092c3f383510aa60a7449c82f5064e295c3e287e294af0dd416d860317821f1452ac2d70fd51f16143828b0f89255e096895714a7131c25e856c94a30a3414287d693af1a2c34886010b4e0b6c1bd897513ae25da48dca4f12360a4c146892a923733d448d47a1906e210c14487a0949f33d4401424986de050c1248103031929364b387f905122502084c4c3096204246594a4b8e4e321c30f4a498aae2df4506c54d1419022651680890995290e033820d01211ce600a8738803702d4082818c802b006c00a80d88113022400f80d894830a7c2e6c37d0b991dce06a827e824b04943b94a3f870a067a500c0f1140128e61ac85888253287409480248c0b100c1da841285b30a7c1ba86610c0a0b62480c35d120128de595826b067528ce07b8afc945f071411b4a2d803a005c06c4a2b8ac2110c2be4a0f86f633c23afc75f04ed28362a589a294131b4c2cb49c5941227144cc4a0986160bec4d642eb85520baa503c551091203d415c4a0181ea)) (q (ReplayFast.packedGroup 6 0x5ce52787af06c21f5a0a0c35902820b5c3e6414185220c4c33087d4825b037c06e8a80820706ac1b681cd039602e413183471806165a074c3fb08520f3c0f180ae80ef03a420084770206028c0968c2310f609fc606843910220a5414b807682070f0c5ac82bb0206087c69d8a9281d303a413f8103025b0c641d880a2820709fc2518adf16b22c9432583c904122f04161890681d30afc58040d58016124c29c85370b320aac06083ff07fa03a40b981ff062202f40c583c308ba245c0818c2301aa0bb41a04103890604b40a082c902050c461b6895903820c421e1cb4f16b62d745ac82bb09f6145c6098529168a19c41ea865d191105ce2cc800b09260ff407480c1090605cc220845d122e0b841c88c2301aa186417680bd068302bc23e41738016124c1fe80e907fe030429c8537055605cc15d818b06da0984188c25f04820c4215dcb4f16b62d7458b8b5909f6135c28b8251042a14a40efc5a3037105ce2cc800b09260ff407483ff0182120c29c853718260aec0ef818b01460db40e580bb18aa05fc13185f302e5077e5a78a9316b62d745ac8b4509f60f740ef84cd043e31e2074c17d07261c6c0cf847d01d2150c21a840885db10ac22e42bf922e12b215ec4970bb2065a15dc04114410a9615e82ba85070a8463e420f971600920b9c171057e05ca0f6c45908ae20b2026c36d0092013413241d583aa07b20e7c917071a0f442b48596831f0d2c1a082cc82eb111c22789bc81cf073c07380d3031d039e0698297041d02163f482870fb1017e2418a1a80270a244bb400b8016120c009808506de166402f81071a5a2f442398401078a14e4141867301ce108c29082a505da05d40b7842f08b90a9621180a30786128424b82a485db128c170864f05da18ac1e489070fca25c406f850f07cd108e1938a188787192c32a8bc10c2e0bb450c82df85be0a92176c6550c2e0bd4193824b0549039e1b780130016017c0838bd108e610041418483010a166407383190316028c0378497018a0f0a141c27f05da0c9c58040e786de2f442398401020e120c251864b1782039c19382ed0ce6101c09681ed092e0f24141440783aa074c16483c984e609bc59440e7960209fc044c0e701110bb61c88c2305da0a021e1c4a10c962f040e943b1851e0a5c22789088633113c22b880885fb113c4068d210fb50b7e161824b051e0a2c18087c8858729541ac829719ea2422125c37904950a0e49585a512e507b645b88c705121ef2096c2c90259074e52a829505ae24ba044c1d314a2022447e41d39256241c14987e481cf1cdc39e405f8016120c00980850b32017c0de817f092e039c43d87630a6e14e4250852d077e19245de84a5022a074c0f681c105ca24342ce8279897612bc2a941ed837a11640f6844f0f4d074e3b1861506de0cbc0e082e504be0d1c0d782450b2e159c2b184cb09de0b0c2fc847108e603ac1418c50833706ac0d8827881cf05fc1bc8497090618541b7882f094214b432a82830c2e092c17a83190722308c4f08d4b0502158c4fe834b0539017e005801301ce21ec3b185370a72118c1df8b5b16b22d7456f8b450a2e13cc29486770cea17d431384cf164a19cc5a7805f07aa0f22073c00b0c2a004c1b7817b105e100423185370a722d745ad8b5915be128c28b84f30c9a14a42d386770bea133c59281ad0ce601e458084ad0722308c6a5828113fa157c2b1834b031a0a7417e82f513ed002e00585990146039a005c00b002602140bd80e70882074c0838d2d0956066c62e41d381ce120c0608085017605fe22c844f1049039e241800b002602140bd859901ce34b40bf819b872218645ec81d303820f0a0bfc0c118ba019c03882df05c1039e0058763002602141b7817b03360e44611861917b205fc12089e101aa10fc50a87e701ce0ec42b6419b8906002c0608013010a0dbc2cc85370a72290c170819b038224b2202c50f0b010f0e2a083271a790c16328823885db0d2c06642e1854a0b2616486a082070ddc08142df8382151a164c0d306fe0df44b342a585920a94147829711450b263db87bd05161eca152c8c7051a22a213cc4c9096e280a005c00b07220dcc0608013010a16640a0424b86b20e5a111c2d706b22f8a0a0c48302821a840ea812c841b2f04690412d949a04b446341d583aa22c414787b483ab0a1c14a87b68017002c0608085031716642418141814601bc05dc49706f2088a037c141052a113c3df400b8b2e0dbc0bd8be903aa0354067800b098e0832005c01306de05ec5f4859703aa033c24180c1010a166429c818b08c611740838d2d086202ec01e816f008e002c1938c1d039e2c4c037420f852a22820c7c7b505221eca0c5c08500260dbc0bd8be90b2e075406a80cf0a720ffc0c7847104d203042518b4f16ba2d6425486770bea083c5928c1d0a120d442b682a30872045409f818b020e002c50a420f841213fa106c2a50a7e27f41668a1f0319075604283ff0a6e14e45028d2d1486118c5a78a9315862d6c5ac802901c2043a0e7c1cf11fa246445484970b49073e0e786a106fa1fe41498940839f22dc14987bc837b11640e7419d86fe1a820cac8a9060a23720c5c6490c962ef45e0818b092e06520c5c7031a421bba0a0c8b908a622f2096c37b0d42042e3de8289116d040e1ba88c48147) (q (ReplayFast.packedGroup 6 0xcdc3434035806a0c8c37541d783ae1b143c980f5080d0eee5ea872a87570e4c6a3433b96662a341ee8b3683af0cec25a84c703ae05b420382ab0efa1e4c2ac854f075a0eac54b83bb16a5075e20381d70eee0c2c15584b5098e15542a68b3c87770f5c5a441fb853e0bec2b085cc83af0cec4be84bd096a006400884c702da0c9418f83290eaa155438981fb03ae15341d881b505a61cc21d8cb87040e2a7219dc1c90ef90c8e1b58c8e84630d6417f422d83820b2a0e4c1c908ae114c3c9420b89ae0ec20e5c24f041507261e981cb03920cec1188b8d064608b403283d303960eec0ff83ab174a2ec41e885e10cae14c45d9422d87a607240e5833b045a2e4a1e9c53906750f4612880ee86770cec5ac43bb867614d429b8bae86770c8c1ea83ab16890c8e1d68b4e83970eb45a784bd096a14540e542d386d2323a0e5c3ab16b20f545a241c987560eb40e581c90a720c8a0e4c1c907b60f941f08b9c83970cec29c82d303950cee1d583ad06450b4e1d683ab05a60f4c1ec8aa683970eb41d581ca85a72a8c1ef8aac85670b4c59f4243871e2f0a01ac3e7075a0eac121803516862d1c1ee83d9151e2d1420484a30c962f045e682b302da15dc59842b380320044048403587ce090c00c833b07ae0f4c1ea8b59152a0f4459b8035014e09dc62285d10bae2be4325869709462f341598406806b0f9c19d83d504860f4c5ac83d7152a0f4459b8b6d00320044562803507de3114663809115f22c2c0a280e30776192c251840887770fec394861d17820fec5e684d907750fbe1f7853716c90f4600c801107a10cee1f38243075a00640088b5107c60f7c5488b4f06762ccc1e8c16d01210cee25a84c70aa60f9c1d6824316a215dc5a94243875a090c29c8b568487090c1eb8539153612d425e85150a6a07fc1198231045a2dcc5a08b21165e2de426a803b00ca13c41e84243875614e45a641a98486123a0d3c1a703520cea204c40713f61e4a203c6b100ea1d521fdc5d117820d0c2088bcc87cf0fec25a84c707561dec2a9854b13a60f9c5af43fd8a9203b450943fb88821de43be83650946192c2e8821b0d550fd63ee866a81b701ac64a408381b6020a1f6c4d30a210ede26a83b687d70fac583841f16a90fae20e841b161d0fa61f38af508162bf21f3c40f081a2d221dcc03b07710f46128821118610f3e1b28be30cd502560b68094876f00d41db414785a210640a343c99316269c17d8990876f0fbc1db43c387c633521d9c42f02c61a02049c06b0452024a1d8c25118610d860358041044a024a1a0c36b031907de079878903ed03e6180866080730524071803901f10b0616083f486470c8c5578b9f07c22eb2191c323156a0f5c5d2432387a60f6c55443118a02312a182c03b037d0bf622c84a285db045c1be82bc84cb0db40e0826485d716bc64383b285d319fc50d42e5889e152c2468403092a349c324864b0c6a2f0420985870b060cd41f6846e85c30e5c16fc3f909450b261a9886485871254223849e857f33ec2a88d30810f016404341258642049215dc3270bb509161b18586833b03140ce424397e2348211cc379076508d61bc8c34841f34843eb41f5818a285a0f5c4971a89078e32584a0809b01341df41df8996091419141cb954a072c55841cf8356073a0eec45708b21e8a0e9c17d0c5107260e48ba107ae2eaa0e7c1af04bd072e1ea8aaa83930f741f18b9a832b120423f897e832334843da418b89c631d42934085810a2002026c04f009905ce223844f11e90506240847f0f0104b61c980bd817a067a03bc1ab00ed02f61c9871b1a8e2f2c05e8956820703a4353873505121c7a074c0e90d460a1c34f40e9852a0a3c38a40e7916e123c43840d5871a0ba2061c4b7098a149a05ec4c9097e15b203cc36d0f5901de0d6823480df06541898301114d01161c6856505d5002e00585990a6e14e424980d50c2a1a2403b80450882118c22e84a3064e245c074864b13e610045e0847707d601bc676823d02c63114047820e80df10041f58c13038e07240e080b900de01e40b981ff025a03741128ac1158a2afc55d83c903b901e630a848300f202f4061839118460a040f58563069d030e0e9828705ae1f6a05ec27f080d01e6147812d03a6089413f406f95c22b8c56e8adb156e0f5412983ef12a101162cc800b0a6e14e406a807703fe1a24155807908020f0c1f580c300de0db44ac887b05ca090c12f89eb001201141a3823906361942037c5990146120c29b80bd031601bc24b84a10c962f0417e8295051e037407340c38a6e14e406a859900161a2403c82ab00ee07fc1e180a309060704061806f05fa125c60040798b32002c29b853901aa01dc0ff849305560fec03c831901460a5414780c30206037407380bd06da21ec121825f001200f41a381cf0609039e55c8ac9158e135c073410395c22b9456a84d301cf077c25440c38a6e14e42cc800b01aa1a2403b80a31826070405e818b00de04b406e80c3044a2aec5648ac502422afa03ccadf16ba2d6451e8273095219dc2fa84cf164a01e428581cf0322302a03bc6890c2a124c24182ab00ee110422e84a3122e192c32a8bc10c2e03a420083e907d6039c1b6887b0206090c17082df001207d41e48b13120d039e24180bd0112308c13f850903f601ac073812d0282) (ReplayFast.packedGroup 6 0x6b426483f50dba1d9c24686a705620a343458711058e0c8419387570e8615541bd829f06be153403b8a2d0df205e4062860915e209d457642c78e2214d44f9425d81d206bc0d5825d01d20dc436e836d0e8627ec3b642b1836206ac2c4858306be15244ee874281d3007438f810d01d1086e030853116ee16d45b34207892e16ac067410d835a06bc086411386ba086a007c00f0e8504361c8827c801f01e41ab8383001e1d443a4848500be1a5434b86410c2e0b0c69380f90e9a125c39f810d0de1003e010800f022601e410389fb0f1d081e1c184b70992156c519830b090a0d5c5f2829302ce1a5438283750c821d6c161810d0f1502de1b681b103560b1c1fe82c480f302dc3598359097e12dc26481b10dce120c10386e513ea0b0c363864b02fa0e4c5e08bf70daa01e436682950d35081e05b86e70d660c541ac81ad0362081c36c810d071a15ac36382f306f2045415840b7816e081c36c42cb8912152c22182e8840f0c0410342b1892e065a05bc0b706421b2c14b869a816f02dc20e86e48527120c06ac35906160eec5fb40b7816e2f2c36340b781aa0bd41bc80b6850b120c02f825397f60b0a06ac0d5022a12641bc835904a61b54185819684a712dc26481ab0dc2154c244840305ae152c22182cb0d2203b468e420786ea02da0fbc435066e281a0e5c29f140d072612785c482cf198c1cb411d889615842be407782fa01da018c11f006104361c581ad036204f438b40c7892e1164061c483093d02de11186e0815f11540fb409988a20fea03bc39317d100761c380af06d60d9c03b80c3070612dc2648555001e06ac00e80b7013102be03b80c3035e06c41a881ab04a228c203bc97d035e005c01081b100ee0c9467483670d721c741a8817d0dda04fc063407792fa01dc0d781b1021a02bc1a8410d896e13241b583990aaa10a4086811d0e1a0ca40e4410d801e00840b3810c823b06b40d582ea8133094c1288ace80ef030c03b829301320dac1b3811d040e12dc0d684c9035615540e5870d04a22e3a103c1ad035610a420f8251153e081c5c4411d896e003c01084c9035604743118555050a10a41288b20850b06ac5c7828516050a4e03b839c850b09442134077818606bc0d8807706a201dc1cd81ab035a27540bd84b7001e00842648a3104a21c345dd811d0c4610a42aa81c9884e2bf203bc36706d60e6403b8285082e06b40d5853903910a161cc8367035a13240d582850392148c0d581ad0706072a142c39900ee1a720e5c4390761030e0008be901860d9c0e581ad035e0a4c38c828504fa1cca149c4b7099215542a681ad03562cac1008b1c83970dac1b384b7099206ac14986cb0e1e1c342aa854d03950a4e1b583670526003c00e89f3016e0ac2149c36b06ce003c01083990c460a4c35241cb83962c72149c4b7099215540d5855c818700040618be8823b06b40d5811c8187030c1b583670526105e007801d016e105c21142b1813214cc15840c386d6003c00e80b706ce030c21f89f3056313240d58ac716722c6c20d85230e320ac45b7443f86d60d9c007802103560ca43118ac715f6106c21340af801e005c00e817b016e02ba21cc21304022a8221accfb17aa0762215c35d13f10e0e2a683828853153438c44278e321ae407886cc88471c3c25b84c90aaa1534565441f8a9a1c3a20ec1b10b85106e129824f163503560d681b101a90e0e2a5874885270a4c0d681af052e0a3438f8715070609f220bc70d01521b2a20ac5670b1d104603a87ce881f047c17d856106fa2f3a018c4430061065e33481968817046422482bc8813114c1da8487082d101e106864a8803112424f41f58892109a067c49703e9029612080b3019e02921dccbbd0949045e18a8359022d09562a6830b05d1075e24580f703ad053601b861b182205341dc408380a60952014c0530052020a1fdc47f093d001e1a1800704ed0fb6141856c802300445e24079802201e20efc01103bd04d600881348253004409442678022099a065c01101950d3e008834e87cf004436943e18022273a15fc0111961009600880248223122415f40e581ca057c01f811087a7305410b43af845202521d6c4f507d90e0626a803b04a235720f5c0dd0701061e1ab848503d6061a184c309022d098e008826304be027c6034381842a093c2f6405180220144057423d820e3452108c483094108161ab80f883df31c432541d986a60c241cb41c9840a08440f7402386d60e02008c01100450506244840301ea0afa096c1d90479045e11c8bbf0e55007e08b80c515a50066318864e802305041f38019001612d42638553002204b41f084630392266c5af4019803e0062140c3910501007e1e983ad075e100406080ba80330f4c1d68019075e007c200800b01b21bfc37a8c2308ae0c2c2a6855f05d10fe61fc839687df002c2ca43e7875a00641d7801f15ee100405f80d887cb117c5b143e188b2113c36043d3875a00641d7801f080210ec3b2876b0392120422083d301b21bf457b84970016126c3a383db99ee192a1e9c43b0eca0724220876b090202fc005874707a32fdc084c1090d290bae5c7820117290ae61bf82ea83af1c9c68384148047008c2034035861615341ac82b8804700d43bb835903ae008c00c8011003e15341858785091a0ae65fb82b90d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x5b45058acd045e2c7c015c033049e17942fd86cf01c9009e0168b55007e00a45a5803516d613440138a9900962dec015861b009e2dc41db8acd006e144432f82f1005d00de01a8b6b03fe088410c8b3f05822c7a017c02f006d013e29b8b7e809700d45b58027153200a45a5802b0c3613e42bb84e716c22cfc57f816b08c500fe01a8b6b09e62dda016c03516d613d40148b4b004e2a6410f808716c21a6427a80590cb2197c58c82f1069a0f0c20c8c908057196c0148b4b004e2a6401a8b6b043e00b2013c029169600d45b5802b004e196c016cc8916ed009e0148b4b005a009c596806b007e325c57f802b006a2dac268861b1822139c5bd804b167e05b41cf882d029a2c7a025c06b006a2dac5238217163e01042758279196900fe0138b2d007e2d54015803516d613d40148b4b044a2c7c1c08b7104522cfc2bb8b7b0096196c34c404b982203bc126818a805700d45b5802b042a2c7a015c1ff007e009c596806b006a2dac0148041043a00ac59f8b61073e32f403b83eb07d210f44e1403f804e2cb4035803516d600b401f8043842a00ac0208b1e807f009c596803f06c22c7a01fc02d004e2cb40358043192e2bfc3298b01095a10bc01f8acd007a0ebc59f8cc11221010e0138b2d044a2c7c1148b3f005a01ac01a8b6b00522d2c5bb8c4519120f4c57f403f806a2dac29e8b76805b2d840168027165a08a459f80350af62daa016cb61005a009c5c08b2c805b00d45b58029169600f401f8041159a2bfc58f840d0391009e01a8b6b041200d45b58029169613440138b5508422dda013c02d004e2ba2016c029169600d45b584d100ba0192013c06d004e2c7c020803516d613dc0148b4b09a22ddc33c8c8904e2018432d8659161e186c32b81e105a20ecc5b0852f005a024201bc08301c900d629c8b7e80533094014402b83fe087404a4029806e2c7c2768c37153200a45b58aff005600dc58f804316e200d45aa810f01c2337c5664035806a0392021c037163e013c6874037806a2ba40148b6b15fe010c01b8b710096196c60883cb195a2b32025ca9916d60854025403795322dac10a80370416304432d804b81d20f741d64043804e2cb45b5804300962cfc1148a20806b304c58f802916d62bfc01b803504e62dda01ac0351532037c0298b71195a07ac5664053842a082c128829a806b07ac5668043004e2cb41e0809309d200d2014caff01162ba40338b5501fa1a3454c80df0056014c61e8c1300922c7c5668213049e027401480c904d2194c1158b3f00ae164c2f18ce48053027401585bd0b7e16e460885b3016206dc078802880cf2bfc3228acd016e2cb46098067163d03f659680b7804e02da04ac095167d022e04580b798262c7a045caff004e2cb432283ff159a2d54033c24f006e022c54c821301c2016415a822b167e089c02bc151190a2bfa01ac035167d012e5ff80358aee2dea016c15f15fd009e0168a99004e2d540258b4b0d1a2dac269820109ca2ddc5b8827104a203f457484cf0bde17c43328c110bf631ec10581b90532123401b80348097012c07e8ae8809700ec0138b55005a2a6403682010366076c02e8057159a00f45bb85310bde30441058b710a6a2dac025812116c1015e02e82010286339a016c057169600b40138b5500ce0392032c67916ed015e02b820100ca2dac05b802d0bde30441e5820b159a32b45b840fd804e03a61ff8b5481cb0ffc574406784de0804033820b16e2039429a8b6a81cb080427b83e302ae195c072406780ae050a032c02716aa0ffc57482010c8a2b345bb84fd0bed009e100806500ce009c0748a9907ae2d2c3228acd049e038407e8b7681d3019c0328201027e2d2c01d80b70bde3044074413f989a019a013c06700ca080409f8a99004e2d2c272864516e22b340dd81438bc2195c05bc53116ed009e033813f15320f1410080b7004e2cfc1198161012d04fe0168067040230b42f080e9841614d45b8406796d6019c0748cb70795019e5b58501040206cc0ed83dd07aa0f6454c8b4b16c203a4021804b0796019c2f08ae90cae14aa074cb6b159a03a41ea8ccf1695039626980e481d3134c2808201185a039632c851081b7133c574402781b62bfc01386210bc22d8458c83110832118206dc50100ca03942f7862503ca051c18840b796aa080405b8233059e2d8421e83eb123d02de587820105650036241854d0cfe2fda004c00d0012050a055c3570c1e18445de85d1094a052c0c2401f86a6007a018c37d006101e61a9830880ef08a406d404d89b60c12010c347069d007e17b82d8802f137c026400f87f2127a000c0e9001e0da40e7851d000206bc0d8838706a1003e07481af0356005c0e782610baa0dc4053800f003e1d7c36e401f801e029c3af8078802f04340748017003e0cf41b9851d00421cec1ac848d0b121a5c30b839705ea0c2c0cd873280430a3c3568359091a162434b8617072e0bd4185819b0d49007e28e8021003e0dc403b4021836206bc000873b00420d441b886d080ef0ddc03c835702ee14740d681ab0cd60f3c345869505ea16a405b8343001e0ab4157860904d609b45c240218d4602ac1fa4017821a03a412e825b04ea005c00fc51d00022fa200bc6a70d7a1cd400b8021071a01dc3ab813f145a007c37c427584b6029c39a851d096e) (ReplayFast.packedGroup 6 0x120c1f785970fea157c2a6830b05d200fc3fe8bcb0f5101ae67a8bfb1a4d0126024881480c30d64060805c8093018440280490526002c3fa40618b32012202ec199177a0062024c04900a709a42ca858f071a2de4139827115d60964597404995ee1fb200cc60f0c921a2c1cb80c30af2017a001c049003201ac00140498032000c02983930091000e0298393087600642cb855f00ba125400187710ad61d641f7874505f60032001c01900ba125402983930b2e157c001848504aa01841f7874e80c3000c00c80530726165c030856b0946195430b82050eb901760018019090a05dc1d483a71955014e02980190126000c029843b0df6017403b870880bb000c00c848502ee0ea41d380b080a7006424b8003090a05dc02981e28093351c024403b848e00ea00cc6af00ea1d4c00189fb0f21000e0018095000600643c884430f2a115436183ab0e16017404dc3790445025621d87748117023c092808d0039000e0018019089e1b8a02cc1050039000e00c80030093116402440058a9a00fa001c0190116025404d8d2d014e027404a80190136041c1b780b71a5a022c0a2817b0006304c166834507dd000e15580190746001400184a715ea2d2407d85a10bd215bc2bc8b4d1a42009c598872d037e163402c8b14816f006404a809b1a5a029c0458549013a017c634876e813b120c1d183a70d2618c41f9409b8aae120c1d483a70e9601ac5fb854d07561a545228707092e182a04ac44f0031024e22787068117113c3bf406b888e113c3c6406785ee00fa024c44f0d7d006600c804880bb0bd4180830b062a1d843a985dd0d850126024806b0ee21e3402e854b0c6e1a44169806680d701843c640498092022c024809300d610ec37d406b89060f44035859907260fbc3a2406b874a01ac63f409380920184049809505ea0c0418a875d0ad60e3404d8ccd0de62f2c35d409b827a04cc35a409585be0d6407c839706e6165c2b583ef0e81024e24183d0809310ec024408b892e0272043c35901f101ae1a48431086e2eb200cc3a9074a025400c86e9092a022c04986df010e1b241c28c7f022a1094035863d066a2f042c3854d17d61b5a043c01901261b7c1c3817901161ba424a809507520e9c0358115023e1b6c18f808708de157c3458ccd17ee1b5a035c01901161ba424a806a8127006437484950192024c36d808b071a0de41d483a5057a127c05b81150c920bd431d82490abe026a064c0190d92006404586e9072612541d483a5016e127c17a86490c760924212855f022a0b5436d809b999a0c2c36b408b80321ba423f86e28033025404580190136125407283a3074e03243b4849b0b4a192c390862d06e234e41f940c9892a0ea41d280c3016e1924325863b178209242b8805e81370064024c09b0f21006604580e507460e9c1a080a700321e1c1f980db0f21006604580e5003212541d483a700920324380404986820e8c1d28a3f070a2f0c43181150246027c035801d00920ffc5334019892a00641a0408b820e022c08280e507460ea41d3849519560efc51a401987460e9c053801881cb120c246878681b718bc31b805c813b05e404e409387520e94049409d874e0ea42418caa81171d4c3c884890115025604e86c3012a11fc35f40958d861254072809501b61ad2072c6c3092a0ea41d284250c7e193424d40db87520e9c064c179195502de1d483a7093e0324324833508dd027605b8119022a027463f87068197120c1298bf681930ea41d3800f067232aa00cc49b00320fca05bc0b7074a0ea424a84250c7e193406140b78f220276244841907520e9c045845f013a28ec058c495195502763a980750d5d026e0308774812b045463f408787520e94043405d87460ea402e406b87520e940354093823e187c1d0842481170e8c1d48cfb0aa230e2043c05319b1020e2a781d680ef1c1c16b89fb0c1a1a5c37986b50c2e081437b806d85420c742e1406b80a618f421240678f0613843974065862a092a030c3a30752152c2448c3905ad01762a584890825016612b82a4808f090419f82a704be2f9c023801c80af0c2c0fb4053874e0ea42cf404f871232ba025c45119f6044434a846b0c820262021c301060e0bec426403f86b21a3c50d40018002098a008c001002100f600081de8077000409a4039800204a201bc00104cd00d600080ca806700041f3402f80020f82012c001057d00760128001800200740868102805b002c05f401d803a00061268000805707142f5402983d21dca013c02b006a2dac0148b4b004e0f8c54c83d516aa01b41ef804316c100ae01a8b6b00522d2c01383e315320f545aa8b77007e01b40158b1f005a17bc2f886650ce22dfc29b8b710a2e326c56681a5044a322c596402d806a2dac0148b4b004e0f8c54c83d516aa00ac58f83df16c200b42178b0f04360d84596402d806a2dac0148b4b004e0f545aa84ad165a0ffc06d402b805a2cfc0138029169600d45b583d516aa0f7c5b083e315320e8c0d1803b005e058c0b48b0f15fe038c10b82af0bc2179c2e0803903060ffc574802b00b62b342cd803d013602e2017c02700522d2c01a8b6b07aa2d541f18a9900da282c566802b806a2dac0148b4b004e0f545aa8b7709a200aa016c03516d600a45a5802707c62a641ea8b5516ee01b41ef8b6109a2)) (q (ReplayFast.packedGroup 6 0xa5c46288a305420c6c0e0859d058a15240768bb70ba6174431b864b0bbe11ac69341298212040c24280bb02a21842084c02d0101040e02a808106da00ac0058135051e0a5c43b40f599e6113c08440978ad60bba040c55701022df46208055012e02fc040c9170102040c18c80f4820701540408097922e155c2418103012e043c05184a30c9605345e08bcd1105025e241809708ae04a42514103922e090461183910ac6159c219803d004a0714289810281031c6c2b38563007a245c4f48a290756020204bc3c906b225a41cb86111782266c50d408188c60cb404080968207098466784ee80ab245c02a40d986f20b2202ac0d9075601541b8831901ea041c00583ef028e163c20a834505ea157c2b1803d039a0b342a481fc81eb120c0818497093e120c3258bc101ea310450d4121857a0de4088c37f0fc9040e08187bc81b301540ee8917027e155c021832d18822cf204bc32d166a010e021811080ab0dc402a8483012e0eac0158121122e028c22b83c912d203642508497044623ba04bc48300aa0dc40de8121012e05fc0158497122e010c06c84a0812f02fc1c9812100aa27a448b859714520cb42b18567007a020629c8a2f03da025c040412187de002c2c78415068e158c012803d039a175202ac3710242015417a81310056120c0a58917028e055c24b849f0253192c32a8bc10c2e04a450d41578946192c0a8cbc1051e01c20a5c48305ea0dc448b81470296128c0a6c6490c962ef45e080cf0285052e4b382fb12b9051e00583ef020e163c1a280cc82872fdc469413180aa050c48b813f0087010c0984143922e044409fc00b08c62d8a02ac12106e2015401584a301b3192c32a8bc10c2e0a3c06c41358b1e10542b18025007a144c29d40d9849601c616b88ca80ab04d42ab8121021e04fc59e837100562df41b8801b16be2dd40b2816d02d614dc29c83bf161a2a5c0c68b6f16d22d2402a80df016613541f18ae701b219e40388b2a827f04d40878557027b2cf448b832c826b0dc400583ef0b1e10541a38563004a00f40e6825e824707042ea412187260eac091802d0242010c2cb856b02630c54185884a824300b409183ab024227a4095c54d0a960a3c4b0412997ee0d642a580f91319048e1d58393005a043c2cb856b02420446021811082430e4c2cb856b065a155c2318b98822321541878988821f15342a58994816b02d404b41038f7e1eec08187b881eb200c67d87f0809703d402540b5816a070c13040fd826203f2026c0b30099043622788e8820b1544478410385ee154401f402b84820e4461189170ac6159c2198025005600f207ec127003903ee17c81ca81df0dc411e40c98a5a273443540b788a6153c2c0405d8a5a0f92026c0b50039004e619804c801b0a7c17d8684800f10ec0248007001a0174009829510fa22fc064895a802727044a6889700260e441f780b70b910176003800d01de0124063829700ba227c4938075113626944d882f7053e1a144e5405d852e0d641c8887b18460fbc5fa80c10abe076c07d8379092e017207dc8ad11b2226c00f88e0818f001c00689c1112e23ac1b280c681df0124077828f110e261c46680c9892202ea006c0070092003407d839101920a5445f895b07de0a4c49e40c99382253406488ea81cb0dc407240fb86e20034072c17b012b09041c8835117ea165c171854513c50036024801301ca001c04f804901f60a3c14b8987119a242c24184970942192c32a8bc10c2e017c125854905ea003404a40fb800e0124077c9c112ee23ac0678bbd0c922704475849704210036083822c800f027c024800d000e27a4077829512b6308c2af838f07de279c095893d03b6007c4a240ef929a225c0d489b8800f001c1478887130e0e4c248859707de157c4b1825508ae25ea006c1a1001900d61c7801b0069003604f8049002600341478039126100360248013013e00344a640bd8a9a152c4d0408b8a26022c6a74039872602f400dc371003500364e08175179600e44d5899705f600341c9855f0b2d03ae1c883ee81bb120c20384a0800f225c4e0839307de265c4fd89bc8007000c00340b78a9a265a04fc0dd0876027c02480b710ba0a3c42389e9052a20ea05bc09f016e0d641c9859707de157c22c8315142200344d040e984820e3c0be8c230b6e0d445fa854505c615b205bc09f08760e4c2cb83ef08b2157c05b899681cb2534147893081bb21ac02489cb08be11542a5807501b7155c5af40b7861e0032058c7e707d9027e024843b013e21ac4e088f900ea26941bc81d90c222f045fb848d1391027e21d8049016202dc06d8391013e0fbc1498850813f120c04f887b01821164069409f852a0e441f7809e81b710ec05880b70192253412082810182125c24184a10c922ef40cc8331018d03261b180c7892e01ac4de40b7872223ac4138c230abe120c1f788d908b20952058c0c90092031c0588359051e125c05b40b1890602c44bb40c9809223ac14788cc818f217414788468177061c06e80ba80270a5400940b780d6260a058c0c506fe1164350409f927a027624183db018d02565fb8962806b090c0cf8123006900de3b18d2d013e00da049c025008d00e63b18bd31a5a041c23880b3006e067c1a280eb00710126024881480ef0c5400740498876201402487c10726) (q (ReplayFast.packedGroup 6 0x1254224849f0c92192c5de8bc1047201bc032813b15ee3484005814880df12041b88449092a127c3248bbd0472192c5e0817b00d202540384069892a019202ac055005e0d64240801700de0e4c03f8085092a112424f864b1782037c0d08068810b165c2af848108b209541f7888c80ff01bc1c9859706b21204003849503ea192c32a85d10c2e123c2d782ff00fe020406b847904fe0b9c0a6408187de24a203fc3590902037a037c359090201bc03f84950892127c324864b177a2f0411c815080ff21cc24b80a280df0e5424080ab00de07d432580e70ba20e341f7813e80df02ac0d488be80d3348443c4055802e00bc0038481092a112424f864b178228e428e8649177a08e41ca8055005a0fbc0058347071a048c037405589021254224849f0caa185c1188649177a08e43258bc10ba201541c889e917ea02040a781e7052e032c452405589021254224849f0c962f04034806500a901a624084950892127c3258bc10ba21614049835901c101961bb806480970db40e9402f805e040c00b843b000e1164251864b178212540168d3701a100be21d81470206005c240811d0892125424e864d0b4e172c3258bc1072602141b880e9005a165c2af802f14520cb4021811d08921c8c2868d371312046c03e815b121e01ec11d402f805a0474224802f021e117c2ab804b00fe2acc05a8068810b00b4240811d0892125424e864b178217440ae80848207050421d848102aa112424a849d0c962f04081838d07de032c06841418876005c0aa84810892125424e864b178219245de814107ca002c0a14141881616ec1b980c107de21ec0a04155802e001a081c4810205051e0a380170876012424084950892127c3258bc1041d040e0818d2105da22da0a8cd2110d9051e2408017028e0b4c00387f9092a112424f86490c76046c2b089211005053e43785af11a1051e0a5814680670db41c682a102fa288c0e680330e35052e1c683ee828f005c21d80490892043c22f80da82831254224849f0c962f040a1807701962572098c10f179903d6123814681c3125406fc377008100ee01d81d281a3169449b4047808e306c23a8024808f09041c5837102f62f9c12f80b300a20d4413d80d1008d01f608d807c80ef0dfc205401780ee052c00b8859002620e414a87a4810f1fec14a8942802f021c03b80170282037c1ba837911bd005e00b81a1029601dc22c88e7028202fe24182ed135102ae1ab8485092e0de4055849f001e04c415e407d80fa0c0c0ad40878342005a03bc017034201dc043814b1046004c3cb82951035021e00b849700ee26bc4ef80130902128405f86550c2e0374043883480ef004c00b807701ea052c4ef80e1116e22d41ba80de81eb01dc00982fd0c962f040c840778026120424b80770942192432a8bbd0c2e052c24b8c29002e0e444ef80f506f2076414a814d87de24d203bc497090212843248bbd1852004c00b814b13be125c3fc837900ed052e4d7801682932fdc45941478712312203bc7d500ee1fe2055c357028e02ac39585cf029e0ee20a3cbb706ae02ac0aa872a80df0cbc0378b4081cf192c0a385d1062a039a0a3c64b0caa174430b80e706b21984437848f116905064ef8016827f16bc24788b281c302b424080e0802f10ec00b413b9a4222c209ac45908ae2182098c14903dd04a624b80408157121405540ef864e03ba090c44502810476009800682230d5c0b3410b86f2065a084c3070239019624180648123120c04840a386f2010203bc355008101961ac804188b201da00bc0a3002e010403280bb86f2037a032c497032a128432a86170c962f04422835901ba161c418854904960bd41ac829301f20c4c41f88410bfa20aa020c4830146005c02084970942195430b80648083028c00b82070081005e0518017021220741ac80bb06ea245c46241098146005c0848377122e20841808223104904261bb80de8147005c24180a31086231c24b84a10c922ef4614891712cd028e24180170026042c24b82070146200207ac497090612843248bbd01ea192c5e080bf1852040e690894081eb216461489a881c30374690851f08da0fda05fc85901ba20da00bc917002e02fa06fc3590177116418a82e0814703743eb40859a6e222a020c0130f360a1c3cc4017801601040098043065a075400b80c1148628145468abd01c2077404284810d42034c088401780820cb40218013014602240ff8017160a016c20c8b3b04e612a433b86750bea189c2988b230ce6353429c8b3305ba0cec1e340a383aa0cb402181150e7218cc00b8a8d01be077404284810241010663f800b065a14e409d801314520104044404b9366012c4c8409186b2003a020c23704760104048405184820142049cd370fc1020669b87b880a307c4040805106a1020615481f30125018e2a68a1280ab2fdc440403d97ee2672009c2d30025005e021832d15b1004e009803d02062bdc02a81090026028c00b403d9006004c02a80f50f5d005e2518649177a005c067888301ea25d200bc87101ea23a2009c0810176040c00b8b4d0556093420c858f085a158c2b3843116f22d5c01e8b1109f6073403183cd00262c8205dc10316c602ec18c41038016020200bc3bd09d2005a05dc08106da00ac0848103090a02ec1ab808106da04a414788cb01f2) (ReplayFast.packedGroup 6 0x19f40018d1f137d003e001800f0026233c14787c28027003c0018013002e0a3c4c2401789120352009c00310260c2c02f82cb010a1ffa007c43b000626fc00189bb0006110c2448cfb0d2226d431b803e8017000c5fb8cfb091a271a004c37102f60294120838918362fd40f98051004a097a001c00b0906003c00b805d000600b40048013109e1e740038295092a20cc03680e906e2205a00bc05d08760064007c05d0006005c016400380ba003c0018009103d000e0298003001e0184009800680c30de402e806b00c2120c2058295106501861bc849704820184140406b80f61e72029c00f00ba028a00cc0091099000e02e800300a60a3c02e843b00322bcc001805306ee003c3ce87b9090604a200cc05d0006014c007811d051e00643ce4053801e017421d88d3109a020c24b8bbd0c9202644ca400f80ba003c08e849500a621ec060809100fe0d6403588d68123014c007887b0182047424a805d0876120c46984470d420cc404f405380ba000c007811d00a60a3c007805d000604740298c410509014e02e843b0fe2120c02988d28107017421d87f1019e234a00bc9e9001d004e00b8013001d0176041800f002e0172041c01300b9006600c87b8803b03f469a801c80ff120c22380d280ef04d422d407380062592004c145001101b66a2815c80cf0c34202400f8876003c0058067126e252c03688b7092e0d7c035406780ce003c036810d012201ca033c00f00da120c0398067092e11a2033c06711c901ce007806d0016239c4c989b7092e0d6c03540679a421a4c31886950c82147c03985a5092e23a202fc54f05f601fa01fc54f0c09003e01f800f0526002c1ac849700d624ea01fc00f00da002c45d88b30902032c2a6800700ce245c45a400f8016017c0078497052a00fc06c820d0c2100fe1aa8082801f017c007806d001601dc14a848106160a1c2a687b7007e277c14a87ba8123125c06e407389020ed4226846d07e1017e005806d00be125c1aa829300d6267202fc8d50906017c03985b104a9017e14388c8801f0d54005805f092e003c149806b1341003e241805f0016003c24b844708d1003e2418379092e0d54223849f001e192c5e0830b05ae267202fc06d0016120c0b9805f11b20a1c048825480bf002c03681730906125424f864b1782017a048c55f18462332042c55f071a165a02fcd2100be041446a4077852a1ee2038c9df000d01b61d581a1005a0176065800680b719fc1224053888e0672023c32706de0a840928047025e191c00e4047830203d2005c2ab01d6002a017c37906fa215200cc48300ed002e001800b00a5000e001801912520474001896105ca257a00cc003005a230c24b83630129000e0178c69005a00bc02d80470006111c24b835900d604743f58295125d000e1ac849706f200645de84a5033201ac2418179005e051424f80910c960bd418085d11782069c001805f0a92024c1b781071a2625b2023c02d008e25d408e82e512e5016e4638359119601c40358697092a185c46680f900b9000e02d80030309017603688c4805f10ec017883f005a230c05d895c805f10ec0174047918e125c023402f805e004c005805c808f25d40a9806a805f00bc0048046805f210c0178972805b10ec0548085005a2572054c0ab05a600b405580a900720474042888b090a0b0c3258bc1026102ae055802d010a10ec3f840ab805a021421d8289126d02a601680850147002421d884c813f01ac4ca409d8d120e4c39284b90e35021e1808086812701ac4424085810a00b40498929023a0d6424a809580d62582049c02d010a0a543f040878ac20b2a042c02d051e0d6414387d3023a1254041c06b0fe502061d5800680ff103c3038a2a80fb051403e401181e2056401e80110b8d01f622580c880ab0c2c02a406f863a0a840c940698b9a0ccc08540658806110c04140558626244a023c831052a1e6a020c43b10be219c3d5807510a6010424680d50a9a2fdc14a882900ce1a5441e88570b52011c08988188083217c3d5828f1091000e0718002807b01542d7401188ce16b2004c02f00d200f400b809f0876002400884830082193432a86170462169c084854b136d00461b78449092a26a43fd80c30c9219545de861700de0a3c4b589a901d2021a004c02f0876005c04f803d00d2120c02086490c96193432a8bbd0ba22f042e5861700de1a2463f81370012004405c8065089212541188801112a01f45fe866b179a24644a4851d0a920992032c483135222443fd8a3900be0a5c13b851d0a922454132806480f7120c205406f889201bc03d84a50462237a03dc11b0232237a037c0bf11cd01a6034802d007b005c22f802f08b2120c2ab8b5f017a01043258bc10a9600f2034c14b002e00bc037848300d2102c198849500d6032c4ce406f91e602744cf406981962352032c7fb0152250a02ac0f10f11011e1c5837102fa09040234041892a1002017c065005e0e5402a83930b2e157c2408017000e112424a849f0c9a169c2e5864b178200b41ac83150afe0104286837700d211e44f3811505ce30340ad84b3065a002403d812c80d3005c003839301260a54065808080cb00bc02a848113d20e4c2cb855f002e001c2248495093e19342d3864b178200b40348093062a04ac2be405580aa00bc240801702aa)))) (q (q (ReplayFast.packedGroup 6 0x12e6a48029012a00740908084805310ec1558099001600945f286950b52044c01440398876024c01c806d001e01261bc8223007d00e60d08039013210ec0498377016601640248357001e0c5c0078093120204441a180690a9203b402540b3849a02be21d81a10025012621d809300720d5c0078c7f022a0124057802a809300e421d809d075601242b0800f016502be057803e817302e402f8357008d02e61a9835d009902de037805f009a292c0184035852200d2059c0b3007d02d6028800c8167152c2218d2a814f0c74053407781ee00c201ec43b0756003c01e89170152155c196846300ee2e6202ac09500aa0212058c073051e017a055c0f3005900f61d5871b0876157c01e8051001e00ac1ac8a11007d003602f804d0116003401840a38146024c04c828b006900f60498d4901160eac035805100be03ec01840118022119401e404b8066063c02540978a961224174408f81ee021202ac08f01f601ca011c443010d006622f807d002b02a406d400f8122003c059806a801f02d417a8015001e0c4c05580210032004a007c0b5002a003c02a8021051e02c200ac0b5179602d404b800b009a017c00a809305ea01bc05b80230ad6043c01881e7004e1c9c00d85730b9e0dfc06281d7177a11ac0cc40b7812e002c026805f018e019401840b5814a025c052830100a20272059c02b0616014403340b1861601ca00cc2a106da07042ce8ca30a920062053c2a10012041c1b780071946033409982ef06c205ba04bc0510125024618a830f00be014418a80928033041c0768051007e00e40488019091610241b286390c6e175c34881890b16029c28e8958806f088c01b407980e6006c04a8079012d000e00189f0815b000c500405580060152020c003008102ae00184108153000c50640a580062712051c0030201028600188e2813f000c414409d80061ffa04cc0030fdd025e00188ce812b000c42440938006201a048c003101d023e001896e811b000c449408b800626b2044c00311ed021e0018868810b000c4c24083800623e203fc003113d01ee001887480eb000c46d406f800623b2036c0030f8501ae001885e80d3000c3fb40678006214a030c0031349017e001899880bb000c435405b8006206202cc0030fbd014e00188ae809f000c43f404d80062262023c003111d0116001889c8073000c3d840378006249201ac0030f9d00ae00187aa8053000c4c040258006222200ec003130d006e00189788033000c40540018002002419380ef020e001c1518d2d003602cc02680fd011a05ba00bc00311c62402005c0250a72006400580010012001c48b832b011e02341148013072209f41a582470039002e0018009000e00640008557141a00ac1958017006e004c1c88c230012001c0058029006a0ffc21b8d4b00b205c201bc0010012001c00b8003141a155c0098c23085a00d654b8b6907ba2d4a015c9df002500960018a48804704cc04b4019800600240038557141a245c4e28b3c802f000c4da8953052a202a009c0130006248a00ac00300aa2664186891c8027000c40387df050e1fba007c0030fee0c2c403400b81fe049c0b8400185a600041b880090056001a000c009000e003c0008003122e271414780048003000c4cc837100161a442d385ff0d160d7c0078557141a006c00480070072000c4bc88ed018a05e44df89bb1332245c4e289ad056e283c4da83bf036608fc22983b5016e019c5cb8ba315de2ea42868537123a05b400a892d0001003e0018557141a1fdc001880700161a2c1a9801b0012001c01c80030f8605e440788130fde245c3ff8a0f10160efc13683b5174d00160018073130225bc24680048013003c0d08003001201d40048025001e004c023806e80270aac00b803e8013004c004800f03420c8c001898f11b6047c24c85611332271403440098006004c01189990006004c3fb86670012003a009c3230006004c01a89c50032003c01281a1052a000c4a388c10ac2290201ac0350026003c01282950006008414b8904806b004c001800f00121f7c14880210f9d004e001800f006e26b4009894f1376000c2a684e10d1618042078202802700d4009403780061534403800f004a253c010891d036a00dc2ab8b1c806f000c4a78d2919d607444dd851f015a2b42010c39103ce0c84027804504fa15a4123808b00410096007841901c9004e00189ad03f623b2007c003001e004c03980510fdd00660018807004a204a009c43b00260e4c3448c7f083205ec00c836f1a5a00dc62d809d0b2e02c413c82bb011100660018013001e1fdc01c8289127d004e001800f0032004c63489a28027000c0094051800601d2009c01300ea00fe00188128063000c4df40138006004c4cc402d8006268a00cc00f002e00640078031004600b2018c17b00260dbc08382a105060c7414e84c1014234b2016c003129e0a244034019801e006400b40258006021c3ff401980060e3400c80130046266200cc371020e0a8418e81f88027000c0094017802e000c03a87c300621ffa00bc003131e00c446d4013851e1fda007c003002626142448551001e2f2c4b780390ac20bec221805b1265004e009800f17960a3c0018395055627143ff85610596204a009c003001e0aac5e58c7f087626b408a89c506f60a7c2b082db0c02) (ReplayFast.packedGroup 4 0xa54026402188761c6c007806b007a157c02e82cb010d002601480018002002c0588009004201dc0264021801200a4005800101620a3c04780248013000401480b100120a3c01540098052002c031804c800300a40058009000202d4018805f00ca01c2000c009001e00040148027004202840548110804f0a5c007800100a60de401b4009801e0004014800b009a011404d807a800b00240034001834202bc16980a300a202c400080b9001e0014147804d010205dc1698419179631fc514808b022a153414f837b0ac20b6c01386030966316451b402b800a01ca00ec01d0bae1a5c5e68051015100760288183028a00741a1402980a2004e025802900aa012c0148013063600ac48b807d007e10ec0078093012e157c61180a2802710ec0078093002601240364013807200a41b7804b0542015c651843b0066016401a8139007611ec00940358876024c01481c7006900ee014804b00720dbc21d803b0025015e0158029007e1154076804b071a10ec007809305ae025c348855f0b96140c6664055814e00e2025c03f0876024c04e8375001e088a014c069087600e4049800b0056015c01f401d803a016c03380f7010d007605680ab008d0016155843b0052012c03c801d122e0012025c0290556012c02a40058876006c18582ab0009)) (q (ReplayFast.packedGroup 3 0x1d400d89df0105006e0328088801f003c11a860f177a277c003823900810046007806b00de017c00889df018d004622581190b620042001c029003e124400e801b0006027c06a80668007007400f80290036000c2488917085601d408b80608037124403789170035007600f8013003a008200dc06b0036017c15c80c6803f10ec009804d004a009c03d801f011a004c02880470876013406c86130b4e00aa013c43b0d12004c02680d7004b0a3c012401f806200941c8843b009a004c0288047004e013c611855f003e076c5fa403188760134147801280130024009402b9846277c2af807f13a20112013c0130876) (q (ReplayFast.packedGroup 2 0x26014843b122e0004004800f0016007c008801700190046052805f005a0284111400f814a027c0358087005e088a004c0a90aae02440a2813c800300246a48029000200640104009887600040108029007a010c196845f00fa02a468840018052004c21d80008007002400181a10052000c00f8011001e) (ReplayFast.packedGroup 1 0x10012001c21d800b000a007c0018029001a005c008400d805202dc045400b8012002c22f80290029002e03e80230191))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19454 : (runProg 6 (evenMask 217) (s19454,get4 s19454 0) p19454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h64 h80 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s19454 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4850 u72 72) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z990 24),(R Z6098 u64 64),(R u24 Z990 24),(R u24 Z990 24)⟩,(R (R (R u103 Z2029 103) u111 111) u119 119),Z3572⟩,⟨⟨Z160,Z5102,Z160,Z160⟩,⟨(R (R Z1198 u88 88) u119 119),(R (R Z6716 u16 16) u80 80),(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,(R u45 Z2331 45),Z3861⟩,⟨⟨Z488,(R Z5318 u102 102),Z488,Z488⟩,⟨(R u60 Z1420 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u49 Z2591 49),(R Z4219 u102 102)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5554 u102 102) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),Z7490,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R u60 Z3078 60) u64 64),(R (R Z4596 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4925,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1009,Z6210,Z1009,Z1009⟩,Z2209,Z3641⟩,⟨⟨(R u65 Z226 65),Z5193,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),Z6815,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z3992 u72 72)⟩,⟨⟨Z536,(R (R Z5377 u100 100) u112 112),Z536,Z536⟩,⟨Z1447,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1447,Z1447⟩,(R Z2757 u56 56),Z4327⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5632 u106 106),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1658 u80 80) u88 88),Z7748,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z3326,(R Z4740 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4967,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2242,Z3733⟩,⟨⟨Z300,(R Z5217 u112 112),Z300,Z300⟩,⟨Z1348,(R (R Z6937 u16 16) u80 80),Z1348,Z1348⟩,(R u113 Z2515 113),(R Z4096 u106 106)⟩,⟨⟨Z560,Z5443,Z560,Z560⟩,⟨(R u93 Z1486 93),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2928 113),Z4423⟩,⟨⟨Z920,(R Z5738 u112 112),Z920,Z920⟩,(R (R Z1761 u100 100) u102 102),Z3417,(R Z4778 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5014 u100 100) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),(R Z6434 u119 119),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R (R (R Z2292 u100 100) u106 106) u124 124),Z3800⟩,⟨⟨(R u24 Z365 24),Z5252,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1396,(R (R Z7076 u16 16) u80 80),Z1396,Z1396⟩,(R u113 Z2552 113),(R Z4162 u106 106)⟩,⟨⟨Z599,(R Z5514 u106 106),Z599,Z599⟩,⟨(R u29 Z1508 29),(R (R Z7472 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u60 Z3009 60),(R Z4495 u112 112)⟩,⟨⟨Z958,(R Z6014 u119 119),Z958,Z958⟩,Z1833,Z3488,(R Z4813 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z996 24),Z6114,(R u24 Z996 24),(R u24 Z996 24)⟩,(R Z2133 u106 106),Z3589⟩,⟨⟨Z166,(R Z5110 u112 112),Z166,Z166⟩,⟨(R u24 Z1204 24),Z6746,(R u24 Z1204 24),(R u24 Z1204 24)⟩,(R u62 (R u45 Z2335 45) 62),Z3868⟩,⟨⟨Z499,(R Z5333 u106 106),Z499,Z499⟩,⟨Z1425,(R (R Z7300 u16 16) u80 80),Z1425,Z1425⟩,(R u113 Z2616 113),Z4231⟩,⟨⟨Z696,Z5587,Z696,Z696⟩,⟨(R u93 Z1590 93),(R Z7500 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z4604 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4932 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z6238,Z1023,Z1023⟩,Z2217,Z3651⟩,⟨⟨Z261,Z5197,Z261,Z261⟩,⟨(R u93 Z1293 93),(R Z6847 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2495 49),(R Z4008 u72 72)⟩,⟨⟨Z543,Z5418,Z543,Z543⟩,⟨Z1456,(R (R (R Z7419 u16 16) u80 80) u119 119),Z1456,Z1456⟩,(R (R (R Z2808 u39 39) u56 56) u63 63),(R Z4334 u102 102)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5654 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7767 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3337,(R Z4745 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4974 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2249,Z3758⟩,⟨⟨(R Z323 u39 39),(R Z5226 u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1356,(R (R (R Z6942 u16 16) u80 80) u119 119),Z1356,Z1356⟩,(R u113 Z2519 113),Z4123⟩,⟨⟨Z568,(R Z5455 u102 102),Z568,Z568⟩,⟨(R u93 Z1491 93),(R (R Z7450 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2946,(R Z4442 u106 106)⟩,⟨⟨Z924,(R (R Z5802 u102 102) u112 112),Z924,Z924⟩,(R Z1788 u39 39),Z3433,(R Z4787 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5037 u106 106) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,Z6534,Z1148,Z1148⟩,(R u45 Z2299 45),Z3816⟩,⟨⟨(R u65 Z447 65),(R Z5261 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R (R Z7080 u16 16) u80 80),Z1407,Z1407⟩,(R u113 Z2556 113),(R Z4171 u112 112)⟩,⟨⟨Z606,(R Z5522 u100 100),Z606,Z606⟩,⟨(R u93 Z1528 93),(R (R Z7476 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u127 Z3043 127),(R Z4519 u102 102)⟩,⟨⟨Z968,(R (R Z6042 u16 16) u80 80),Z968,Z968⟩,(R u109 (R u103 Z1911 103) 109),Z3495,(R (R Z4817 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4883 u72 72) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1000 24),Z6146,(R u24 Z1000 24),(R u24 Z1000 24)⟩,Z2156,Z3615⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R Z5129 u102 102),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u24 Z1212 24),(R (R Z6784 u16 16) u80 80),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u62 (R u45 Z2339 45) 62),Z3876⟩,⟨⟨(R Z509 u106 106),(R Z5342 u100 100),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1430,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1430,Z1430⟩,(R Z2651 u56 56),Z4270⟩,⟨⟨(R Z721 u80 80),(R Z5598 u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7582,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u127 (R (R Z3259 u119 119) u125 125) 127),(R (R Z4655 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4952,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,(R (R Z6294 u16 16) u80 80),Z1031,Z1031⟩,Z2225,Z3675⟩,⟨⟨Z268,Z5208,Z268,Z268⟩,⟨Z1322,Z6863,Z1322,Z1322⟩,(R u113 Z2507 113),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z547,Z5425,Z547,Z547⟩,⟨(R u29 Z1468 29),(R (R Z7434 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R (R Z2812 u39 39) u56 56) u63 63),(R Z4352 u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5693 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7826 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3352,(R (R Z4763 u72 72) u112 112)⟩⟩,⟨⟨⟨Z88,Z4985,Z88,Z88⟩,⟨(R u24 Z1108 24),Z6366,(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2255,Z3762⟩,⟨⟨Z343,Z5235,Z343,Z343⟩,⟨Z1360,Z7028,Z1360,Z1360⟩,(R u49 Z2525 49),Z4134⟩,⟨⟨Z579,(R (R Z5464 u100 100) u102 102),Z579,Z579⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7455 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u62 Z2965 62),(R Z4450 u112 112)⟩,⟨⟨Z930,(R (R Z5970 u16 16) u80 80),Z930,Z930⟩,(R Z1815 u100 100),Z3452,(R Z4799 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5062,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1155 24),(R Z6554 u119 119),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 Z2314 109),Z3821⟩,⟨⟨Z471,(R (R Z5278 u102 102) u106 106),Z471,Z471⟩,⟨Z1411,(R Z7167 u119 119),Z1411,Z1411⟩,Z2575,Z4202⟩,⟨⟨(R Z613 u80 80),(R Z5532 u100 100),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z7481 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u60 Z3056 60),Z4531⟩,⟨⟨Z979,Z6062,Z979,Z979⟩,(R Z1945 u40 40),Z3501,(R Z4827 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4916 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,Z6182,Z1005,Z1005⟩,Z2189,Z3620⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R Z5143 u112 112),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R (R u24 Z1223 24) u56 56),(R (R Z6791 u16 16) u80 80),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,(R u45 Z2395 45),Z3881⟩,⟨⟨Z519,(R Z5364 u102 102),Z519,Z519⟩,⟨Z1440,(R (R Z7405 u16 16) u80 80),Z1440,Z1440⟩,(R u113 Z2714 113),Z4318⟩,⟨⟨(R Z748 u16 16),(R Z5603 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1645,Z7715,Z1645,Z1645⟩,(R u127 (R u120 Z3299 120) 127),(R Z4736 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4957 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1038 u88 88),(R (R Z6314 u16 16) u80 80),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R Z2237 u111 111),Z3715⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5212 u100 100),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1330,(R (R Z6932 u16 16) u80 80),Z1330,Z1330⟩,(R u113 Z2511 113),Z4062⟩,⟨⟨Z555,(R Z5434 u102 102),Z555,Z555⟩,⟨(R u29 Z1475 29),(R (R Z7439 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u120 (R u104 Z2883 104) 120),(R Z4384 u100 100)⟩,⟨⟨Z905,(R Z5719 u102 102),Z905,Z905⟩,Z1736,Z3373,(R Z4771 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5003 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,Z6394,Z1140,Z1140⟩,(R u60 Z2261 60),Z3793⟩,⟨⟨(R Z347 u72 72),Z5241,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1382,(R (R Z7071 u16 16) u80 80),Z1382,Z1382⟩,(R u49 Z2530 49),Z4142⟩,⟨⟨(R Z588 u16 16),(R (R Z5489 u106 106) u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7468 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R (R Z2996 u106 106) u124 124),Z4471⟩,⟨⟨Z934,Z5990,Z934,Z934⟩,Z1826,Z3460,(R (R Z4804 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5088,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1186,Z6630,Z1186,Z1186⟩,(R u109 Z2324 109),Z3830⟩,⟨⟨Z480,(R Z5298 u112 112),Z480,Z480⟩,⟨Z1416,(R (R Z7196 u16 16) u80 80),Z1416,Z1416⟩,(R u49 Z2586 49),Z4210⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5537 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),(R (R (R (R Z7485 u16 16) u64 64) u80 80) u119 119),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u60 Z3068 60),(R (R Z4556 u100 100) u102 102)⟩,⟨⟨Z985,Z6082,Z985,Z985⟩,(R Z1950 u40 40),Z3546,(R Z4838 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4852 u72 72) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z993,Z6102,Z993,Z993⟩,(R u45 Z2084 45),Z3574⟩,⟨⟨Z162,Z5104,Z162,Z162⟩,⟨(R (R Z1199 u88 88) u119 119),Z6732,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,(R u62 (R u45 Z2332 45) 62),Z3863⟩,⟨⟨Z491,(R Z5320 u106 106),Z491,Z491⟩,⟨Z1421,(R Z7291 u64 64),Z1421,Z1421⟩,(R u113 Z2603 113),(R Z4220 u102 102)⟩,⟨⟨Z671,(R Z5566 u106 106),Z671,Z671⟩,⟨(R u93 Z1581 93),Z7495,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z4599 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4926,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1017,(R Z6218 u119 119),Z1017,Z1017⟩,Z2210,Z3642⟩,⟨⟨(R u65 Z232 65),Z5194,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z6839,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z3994 u72 72)⟩,⟨⟨Z539,(R (R Z5385 u102 102) u112 112),Z539,Z539⟩,⟨Z1450,(R (R Z7412 u16 16) u80 80),Z1450,Z1450⟩,(R u120 Z2764 120),Z4328⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5633 u106 106) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7751,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3328,(R (R Z4741 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4968,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z6334 u16 16) u80 80) u119 119),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u60 Z2245 60),Z3735⟩,⟨⟨Z305,Z5222,Z305,Z305⟩,⟨Z1349,(R (R Z6939 u16 16) u80 80),Z1349,Z1349⟩,(R u113 Z2516 113),(R Z4103 u112 112)⟩,⟨⟨Z562,(R Z5445 u102 102),Z562,Z562⟩,⟨(R u93 Z1487 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2933 113),Z4426⟩,⟨⟨Z921,(R (R Z5768 u100 100) u106 106),Z921,Z921⟩,(R (R Z1762 u100 100) u106 106),Z3418,(R (R Z4779 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5015 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1145 u88 88),Z6494,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),Z3810⟩,⟨⟨(R u1 Z408 1),(R Z5253 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1401,(R (R Z7077 u16 16) u80 80),Z1401,Z1401⟩,(R u113 Z2553 113),(R Z4163 u106 106)⟩,⟨⟨Z600,Z5515,Z600,Z600⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u127 Z3037 127),(R Z4496 u112 112)⟩,⟨⟨Z959,Z6030,Z959,Z959⟩,Z1834,Z3489,(R Z4814 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4863 u72 72) u100 100) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z997,Z6118,Z997,Z997⟩,Z2150,Z3591⟩,⟨⟨Z167,Z5116,Z167,Z167⟩,⟨(R u24 Z1206 24),(R (R Z6780 u16 16) u80 80),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u45 Z2336 45),Z3873⟩,⟨⟨Z502,Z5334,Z502,Z502⟩,⟨(R u60 Z1426 60),(R (R Z7301 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2617 113),(R Z4235 u112 112)⟩,⟨⟨Z715,(R Z5588 u100 100),Z715,Z715⟩,⟨(R u93 Z1591 93),Z7516,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u62 (R Z3183 u61 61) 62),(R Z4650 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4938,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1024,Z6254,Z1024,Z1024⟩,Z2218,Z3656⟩,⟨⟨Z262,(R Z5198 u100 100),Z262,Z262⟩,⟨Z1307,Z6849,Z1307,Z1307⟩,(R u49 Z2497 49),(R (R Z4012 u72 72) u100 100)⟩,⟨⟨Z544,Z5420,Z544,Z544⟩,⟨(R Z1461 u124 124),(R (R Z7420 u16 16) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R (R Z2809 u56 56) u63 63),(R Z4336 u102 102)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5657,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7776,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3339,(R (R Z4746 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4979,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1091,Z6350,Z1091,Z1091⟩,(R u60 Z2252 60),Z3759⟩,⟨⟨Z340,(R Z5228 u106 106),Z340,Z340⟩,⟨Z1357,(R (R Z6943 u16 16) u80 80),Z1357,Z1357⟩,(R u113 Z2521 113),Z4126⟩,⟨⟨Z569,(R Z5457 u106 106),Z569,Z569⟩,⟨(R u93 Z1493 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u62 (R u60 Z2958 60) 62),(R Z4443 u106 106)⟩,⟨⟨Z926,(R (R Z5838 u106 106) u112 112),Z926,Z926⟩,Z1789,Z3434,(R Z4788 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5042 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1149 24),Z6542,(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R u45 Z2302 45),Z3817⟩,⟨⟨Z455,Z5262,Z455,Z455⟩,⟨Z1408,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1408,Z1408⟩,(R u113 Z2557 113),(R Z4172 u112 112)⟩,⟨⟨Z607,(R Z5523 u102 102),Z607,Z607⟩,⟨(R u93 Z1529 93),(R (R Z7477 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u127 Z3044 127),(R Z4520 u102 102)⟩,⟨⟨Z969,Z6046,Z969,Z969⟩,(R u109 (R u103 Z1912 103) 109),Z3496,(R (R Z4819 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4884 u72 72) u106 106) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1001 24),(R Z6154 u119 119),(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z2157,Z3616⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z5133 u112 112),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u24 Z1213 24),(R (R Z6786 u16 16) u80 80),(R u24 Z1213 24),(R u24 Z1213 24)⟩,(R (R (R (R Z2381 u102 102) u106 106) u112 112) u126 126),Z3877⟩,⟨⟨(R Z510 u106 106),(R Z5347 u112 112),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1431 60),(R (R Z7398 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u120 Z2667 120),(R Z4296 u112 112)⟩,⟨⟨(R Z745 u16 16),(R Z5599 u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z7617 u64 64),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z4656 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4953,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1035,(R (R Z6298 u16 16) u80 80),Z1035,Z1035⟩,Z2229,Z3677⟩,⟨⟨Z281,Z5209,Z281,Z281⟩,⟨Z1323,Z6866,Z1323,Z1323⟩,(R u113 Z2508 113),Z4050⟩,⟨⟨Z548,(R Z5426 u112 112),Z548,Z548⟩,⟨(R u29 Z1469 29),(R (R Z7435 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u120 Z2877 120),Z4370⟩,⟨⟨Z883,(R (R Z5710 u100 100) u106 106),Z883,Z883⟩,⟨Z1712,(R (R Z7829 u64 64) u119 119),Z1712,Z1712⟩,Z3353,(R Z4768 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4986 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1111 24),Z6378,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u60 Z2256 60),Z3763⟩,⟨⟨(R u103 Z344 103),Z5236,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1368,(R (R Z7053 u16 16) u80 80),Z1368,Z1368⟩,(R u49 Z2526 49),Z4136⟩,⟨⟨Z580,(R (R Z5468 u100 100) u112 112),Z580,Z580⟩,⟨(R u29 Z1501 29),(R (R Z7458 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z4451 u112 112)⟩,⟨⟨Z931,Z5974,Z931,Z931⟩,Z1820,Z3454,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5067,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1158 24),Z6562,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u109 Z2315 109),Z3823⟩,⟨⟨Z472,(R Z5279 u102 102),Z472,Z472⟩,⟨Z1412,(R (R Z7191 u16 16) u80 80),Z1412,Z1412⟩,(R u49 Z2576 49),Z4203⟩,⟨⟨(R Z616 u80 80),(R Z5533 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1553,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1553,Z1553⟩,(R u60 Z3062 60),(R Z4534 u112 112)⟩,⟨⟨Z980,Z6066,Z980,Z980⟩,(R Z1946 u40 40),Z3505,(R (R Z4831 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4922,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1006 24),Z6190,(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z2197,Z3633⟩,⟨⟨Z194,(R (R Z5160 u102 102) u112 112),Z194,Z194⟩,⟨(R (R u24 Z1224 24) u56 56),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,(R (R Z2456 u40 40) u64 64),(R Z3978 u72 72)⟩,⟨⟨Z522,(R Z5366 u106 106),Z522,Z522⟩,⟨Z1441,(R (R Z7406 u16 16) u80 80),Z1441,Z1441⟩,(R (R Z2731 u119 119) u125 125),Z4319⟩,⟨⟨(R Z771 u80 80),(R (R Z5610 u100 100) u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z7734,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z3317,(R Z4737 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4960,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1040 u88 88),(R (R Z6321 u16 16) u80 80),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R Z2238 u111 111),Z3716⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z5213 u102 102),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1335,(R (R Z6933 u16 16) u80 80),Z1335,Z1335⟩,(R u113 Z2512 113),Z4071⟩,⟨⟨Z556,(R Z5436 u106 106),Z556,Z556⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z7440 u16 16) u80 80) u119 119),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u120 (R (R Z2888 u88 88) u119 119) 120),(R Z4386 u102 102)⟩,⟨⟨Z906,(R (R Z5720 u102 102) u112 112),Z906,Z906⟩,Z1737,Z3382,(R Z4772 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5005 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1141,Z6410,Z1141,Z1141⟩,(R u60 Z2262 60),Z3794⟩,⟨⟨Z354,(R Z5242 u112 112),Z354,Z354⟩,⟨Z1383,(R (R Z7072 u16 16) u80 80),Z1383,Z1383⟩,(R u49 Z2532 49),Z4143⟩,⟨⟨(R Z590 u16 16),(R Z5494 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1505 29),(R (R Z7469 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2997 u106 106) u126 126),(R Z4486 u106 106)⟩,⟨⟨Z936,Z5994,Z936,Z936⟩,Z1827,Z3462,(R (R Z4806 u72 72) u106 106)⟩⟩,⟨⟨⟨Z141,(R Z5093 u102 102),Z141,Z141⟩,⟨(R Z1195 u88 88),Z6654,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2326 109),Z3854⟩,⟨⟨Z481,Z5313,Z481,Z481⟩,⟨(R u60 Z1417 60),(R (R Z7197 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u49 Z2587 49),Z4211⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5545 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),(R (R Z7486 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u60 Z3072 60),(R (R Z4564 u100 100) u106 106)⟩,⟨⟨Z986,(R Z6086 u119 119),Z986,Z986⟩,(R u104 (R u103 Z2004 103) 104),Z3547,(R (R Z4840 u72 72) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4853 u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z994 24),Z6106,(R u24 Z994 24),(R u24 Z994 24)⟩,(R u109 Z2122 109),Z3575⟩,⟨⟨Z164,(R Z5108 u106 106),Z164,Z164⟩,⟨(R u24 Z1202 24),(R (R Z6733 u16 16) u80 80),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u45 Z2333 45),Z3864⟩,⟨⟨Z496,(R Z5322 u112 112),Z496,Z496⟩,⟨(R u60 Z1422 60),(R (R Z7296 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u113 Z2605 113),(R Z4226 u106 106)⟩,⟨⟨(R Z694 u16 16),(R (R Z5567 u106 106) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1582 93),(R Z7497 u119 119),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z4602 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4930 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,Z6226,Z1018,Z1018⟩,Z2211,Z3644⟩,⟨⟨Z244,Z5195,Z244,Z244⟩,⟨(R u93 Z1287 93),Z6841,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z3998 u72 72)⟩,⟨⟨Z541,(R (R Z5398 u106 106) u112 112),Z541,Z541⟩,⟨Z1451,(R (R Z7416 u16 16) u80 80),Z1451,Z1451⟩,(R u120 Z2773 120),(R Z4332 u100 100)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5638 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7753 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3331,(R (R Z4742 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4970 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),(R (R Z6337 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2246,Z3739⟩,⟨⟨Z308,Z5223,Z308,Z308⟩,⟨Z1354,(R (R Z6940 u16 16) u80 80),Z1354,Z1354⟩,(R u113 Z2517 113),(R Z4104 u112 112)⟩,⟨⟨Z565,Z5448,Z565,Z565⟩,⟨(R u93 Z1489 93),(R (R Z7446 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2934 113),Z4427⟩,⟨⟨Z922,(R (R (R Z5769 u100 100) u106 106) u112 112),Z922,Z922⟩,Z1765,Z3422,(R Z4784 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5016 u100 100) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1146,(R Z6518 u119 119),Z1146,Z1146⟩,(R u45 Z2297 45),Z3811⟩,⟨⟨(R u65 Z434 65),(R Z5258 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R (R (R Z7078 u16 16) u80 80) u119 119),Z1404,Z1404⟩,(R u113 Z2554 113),Z4166⟩,⟨⟨Z601,(R Z5516 u112 112),Z601,Z601⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7474 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u127 Z3038 127),(R Z4516 u100 100)⟩,⟨⟨Z960,Z6034,Z960,Z960⟩,Z1838,Z3491,(R Z4815 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4869 u72 72) u102 102) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,Z6130,Z998,Z998⟩,Z2151,Z3613⟩,⟨⟨Z175,Z5121,Z175,Z175⟩,⟨(R u24 Z1207 24),(R (R Z6782 u16 16) u80 80),(R u24 Z1207 24),(R u24 Z1207 24)⟩,(R u62 (R u45 Z2337 45) 62),Z3874⟩,⟨⟨Z506,(R Z5335 u112 112),Z506,Z506⟩,⟨(R u60 Z1428 60),(R (R Z7304 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,Z2628,Z4254⟩,⟨⟨(R Z718 u80 80),(R Z5591 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z7551 u64 64),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u127 Z3244 127),(R Z4651 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4942 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1025,Z6270,Z1025,Z1025⟩,Z2223,Z3672⟩,⟨⟨Z263,Z5202,Z263,Z263⟩,⟨Z1310,Z6850,Z1310,Z1310⟩,(R u49 Z2505 49),(R (R Z4014 u72 72) u102 102)⟩,⟨⟨Z545,(R Z5422 u102 102),Z545,Z545⟩,⟨(R Z1462 u124 124),(R (R Z7421 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R (R Z2810 u39 39) u56 56),(R Z4343 u106 106)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5658 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7781 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3341,(R Z4754 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4980,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,Z6358,Z1095,Z1095⟩,Z2253,Z3760⟩,⟨⟨(R u103 Z341 103),Z5229,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1358,(R (R Z6944 u16 16) u80 80),Z1358,Z1358⟩,(R u49 Z2523 49),Z4130⟩,⟨⟨Z573,Z5458,Z573,Z573⟩,⟨(R u93 Z1494 93),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u62 (R u60 Z2959 60) 62),Z4446⟩,⟨⟨Z927,Z5954,Z927,Z927⟩,(R Z1791 u39 39),Z3437,(R (R Z4792 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5058,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1152 24),Z6546,(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R u45 Z2303 45),Z3818⟩,⟨⟨Z459,(R Z5263 u112 112),Z459,Z459⟩,⟨Z1409,Z7104,Z1409,Z1409⟩,(R u113 Z2558 113),Z4194⟩,⟨⟨Z611,(R Z5525 u106 106),Z611,Z611⟩,⟨(R u93 Z1531 93),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z3049 u124 124),(R Z4526 u106 106)⟩,⟨⟨Z970,Z6050,Z970,Z970⟩,Z1930,Z3498,(R Z4820 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4889 u72 72) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1002 24),Z6170,(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z2159,Z3618⟩,⟨⟨(R Z191 u100 100),(R Z5139 u102 102),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u24 Z1215 24),(R (R Z6787 u16 16) u80 80),(R u24 Z1215 24),(R u24 Z1215 24)⟩,(R u45 Z2383 45),Z3878⟩,⟨⟨Z512,(R Z5354 u102 102),Z512,Z512⟩,⟨(R u60 Z1432 60),(R (R Z7401 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R (R Z2678 u100 100) u124 124),Z4314⟩,⟨⟨(R Z746 u16 16),(R Z5601 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1606,(R Z7631 u64 64),Z1606,Z1606⟩,(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127),(R Z4675 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4954,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1036 u88 88),(R (R Z6309 u16 16) u80 80),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2231,Z3708⟩,⟨⟨Z290,Z5210,Z290,Z290⟩,⟨Z1327,(R Z6868 u64 64),Z1327,Z1327⟩,(R u113 Z2509 113),Z4055⟩,⟨⟨Z550,Z5431,Z550,Z550⟩,⟨(R u29 Z1471 29),(R (R Z7437 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u120 (R u104 Z2878 104) 120),Z4378⟩,⟨⟨Z894,(R (R Z5712 u100 100) u112 112),Z894,Z894⟩,Z1723,Z3357,(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4991,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,Z6382,Z1114,Z1114⟩,(R u60 Z2258 60),Z3764⟩,⟨⟨(R u103 Z345 103),(R Z5238 u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1370,(R (R Z7068 u16 16) u80 80),Z1370,Z1370⟩,(R u49 Z2528 49),Z4138⟩,⟨⟨Z581,(R Z5475 u102 102),Z581,Z581⟩,⟨(R u29 Z1502 29),(R (R Z7459 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2994 u124 124) u126 126),(R Z4452 u112 112)⟩,⟨⟨Z932,Z5978,Z932,Z932⟩,Z1821,Z3456,(R Z4801 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5068 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1161,Z6582,Z1161,Z1161⟩,(R u109 Z2317 109),Z3824⟩,⟨⟨Z475,(R Z5292 u106 106),Z475,Z475⟩,⟨Z1413,(R (R Z7192 u16 16) u80 80),Z1413,Z1413⟩,(R u49 Z2578 49),Z4204⟩,⟨⟨(R Z617 u80 80),(R Z5535 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1554 29),(R (R (R Z7483 u16 16) u80 80) u119 119),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u60 Z3066 60),(R Z4535 u112 112)⟩,⟨⟨Z983,Z6074,Z983,Z983⟩,(R Z1947 u40 40),Z3506,(R Z4832 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4923,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1007 24),Z6194,(R u24 Z1007 24),(R u24 Z1007 24)⟩,Z2198,Z3637⟩,⟨⟨(R u1 Z195 1),(R (R Z5173 u106 106) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,Z6803,Z1254,Z1254⟩,(R (R Z2457 u16 16) u40 40),(R Z3986 u72 72)⟩,⟨⟨Z524,(R Z5368 u112 112),Z524,Z524⟩,⟨Z1442,(R (R Z7408 u16 16) u80 80),Z1442,Z1442⟩,Z2734,Z4322⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z5618 u102 102) u106 106),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1656 u80 80) u88 88),Z7735,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z3318,(R Z4738 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4961 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1041 u88 88),(R (R Z6322 u16 16) u80 80),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R Z2240 u111 111),Z3718⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z5215 u106 106),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1344,(R (R Z6935 u16 16) u80 80),Z1344,Z1344⟩,(R u113 Z2513 113),Z4078⟩,⟨⟨Z557,Z5437,Z557,Z557⟩,⟨(R u93 Z1484 93),(R (R Z7441 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2893,(R Z4388 u102 102)⟩,⟨⟨Z907,(R Z5732 u106 106),Z907,Z907⟩,(R (R (R Z1759 u100 100) u102 102) u106 106),Z3384,(R Z4773 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5006,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),Z6426,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),Z3795⟩,⟨⟨(R u24 Z356 24),Z5247,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1394,(R (R Z7073 u16 16) u80 80),Z1394,Z1394⟩,(R u113 Z2550 113),Z4146⟩,⟨⟨(R Z591 u16 16),Z5510,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1506 29),(R (R (R Z7470 u16 16) u80 80) u119 119),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z4487 u106 106)⟩,⟨⟨Z941,Z6006,Z941,Z941⟩,Z1828,Z3463,(R Z4807 u72 72)⟩⟩,⟨⟨⟨Z158,Z5096,Z158,Z158⟩,⟨(R (R Z1196 u88 88) u119 119),(R Z6658 u119 119),(R (R Z1196 u88 88) u119 119),(R (R Z1196 u88 88) u119 119)⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3858⟩,⟨⟨Z483,Z5316,Z483,Z483⟩,⟨Z1418,(R (R Z7199 u16 16) u80 80),Z1418,Z1418⟩,(R u49 Z2588 49),Z4212⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5546 u100 100) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R u60 Z3075 60) u64 64),(R (R Z4572 u100 100) u112 112)⟩,⟨⟨Z988,Z6090,Z988,Z988⟩,(R u104 (R u103 Z2007 103) 104),Z3550,(R Z4843 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4854 u72 72) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z995 24),(R (R Z6110 u16 16) u80 80),(R u24 Z995 24),(R u24 Z995 24)⟩,(R u109 Z2128 109),Z3579⟩,⟨⟨Z165,Z5109,Z165,Z165⟩,⟨(R u24 Z1203 24),Z6737,(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u45 Z2334 45),Z3866⟩,⟨⟨Z497,Z5329,Z497,Z497⟩,⟨(R u60 Z1423 60),(R (R Z7298 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2615 113),(R Z4227 u106 106)⟩,⟨⟨(R Z695 u16 16),(R Z5572 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7498,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z4603 u102 102) u112 112)⟩⟩,⟨⟨⟨Z35,Z4931,Z35,Z35⟩,⟨Z1019,(R (R Z6234 u16 16) u80 80),Z1019,Z1019⟩,Z2212,Z3649⟩,⟨⟨Z247,Z5196,Z247,Z247⟩,⟨(R u93 Z1292 93),Z6842,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2493 49),(R Z4006 u72 72)⟩,⟨⟨Z542,(R Z5403 u112 112),Z542,Z542⟩,⟨Z1453,(R (R Z7417 u16 16) u80 80),Z1453,Z1453⟩,(R (R Z2785 u102 102) u126 126),(R Z4333 u102 102)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5653 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7763 u119 119),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3333,(R (R Z4744 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4973,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u60 Z2248 60),Z3756⟩,⟨⟨Z321,Z5224,Z321,Z321⟩,⟨Z1355,(R (R Z6941 u16 16) u80 80),Z1355,Z1355⟩,(R u113 Z2518 113),Z4122⟩,⟨⟨Z567,(R Z5449 u112 112),Z567,Z567⟩,⟨(R u93 Z1490 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2942 u125 125),Z4428⟩,⟨⟨Z923,(R (R (R Z5797 u102 102) u106 106) u112 112),Z923,Z923⟩,(R Z1787 u39 39),Z3432,(R Z4785 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5024 u102 102) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u88 88),Z6533,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u45 Z2298 45),Z3813⟩,⟨⟨(R u65 Z446 65),(R Z5259 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R (R Z7079 u16 16) u80 80),Z1406,Z1406⟩,(R u113 Z2555 113),(R Z4170 u112 112)⟩,⟨⟨Z605,Z5521,Z605,Z605⟩,⟨(R u93 Z1527 93),(R (R (R Z7475 u16 16) u80 80) u119 119),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u127 Z3042 127),(R Z4518 u102 102)⟩,⟨⟨Z967,Z6038,Z967,Z967⟩,(R Z1843 u40 40),Z3493,(R (R Z4816 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4871 u72 72) u102 102) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,Z6142,Z999,Z999⟩,Z2152,Z3614⟩,⟨⟨Z181,(R Z5122 u112 112),Z181,Z181⟩,⟨(R u24 Z1209 24),(R (R Z6783 u16 16) u80 80),(R u24 Z1209 24),(R u24 Z1209 24)⟩,(R u45 Z2338 45),Z3875⟩,⟨⟨(R Z507 u106 106),Z5341,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u60 Z1429 60),(R (R Z7305 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u60 Z2648 60),Z4262⟩,⟨⟨(R Z720 u80 80),(R Z5593 u112 112),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1593 93),(R Z7565 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127),(R (R Z4654 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4947 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,(R Z6278 u119 119),Z1029,Z1029⟩,Z2224,Z3674⟩,⟨⟨Z267,(R Z5203 u112 112),Z267,Z267⟩,⟨Z1321,(R Z6855 u64 64),Z1321,Z1321⟩,(R u113 Z2506 113),(R (R Z4031 u72 72) u112 112)⟩,⟨⟨Z546,(R Z5424 u106 106),Z546,Z546⟩,⟨(R Z1464 u124 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R (R (R Z2811 u39 39) u56 56) u63 63),Z4347⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5675 u102 102) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7822 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3351,(R Z4757 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4982 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1107 24),Z6362,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u60 Z2254 60),Z3761⟩,⟨⟨(R u103 Z342 103),(R Z5230 u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1359,Z6956,Z1359,Z1359⟩,(R u49 Z2524 49),Z4132⟩,⟨⟨Z575,(R Z5459 u112 112),Z575,Z575⟩,⟨(R u93 Z1496 93),(R (R Z7454 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u60 Z2962 60),Z4447⟩,⟨⟨Z929,Z5962,Z929,Z929⟩,(R u103 Z1809 103),Z3451,(R (R Z4794 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5061,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1154 24),Z6550,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R (R u45 Z2312 45) u61 61),Z3820⟩,⟨⟨Z465,(R (R Z5270 u100 100) u106 106),Z465,Z465⟩,⟨Z1410,Z7134,Z1410,Z1410⟩,Z2574,Z4196⟩,⟨⟨(R Z612 u80 80),(R Z5527 u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1532 93),(R (R Z7480 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u60 Z3055 60),(R Z4527 u106 106)⟩,⟨⟨Z971,Z6058,Z971,Z971⟩,Z1943,Z3500,(R (R Z4821 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4908,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,Z6178,Z1004,Z1004⟩,Z2162,Z3619⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z5142,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R u24 Z1218 24),(R (R Z6790 u16 16) u80 80),(R u24 Z1218 24),(R u24 Z1218 24)⟩,(R u45 Z2386 45),Z3879⟩,⟨⟨Z518,(R Z5358 u112 112),Z518,Z518⟩,⟨(R u60 Z1433 60),(R (R Z7404 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u49 Z2682 49),Z4316⟩,⟨⟨(R Z747 u16 16),Z5602,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z7694,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127),(R Z4734 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4955,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1037 u88 88),(R (R Z6310 u16 16) u80 80),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2235,Z3710⟩,⟨⟨(R Z294 u72 72),Z5211,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1329,(R (R Z6886 u16 16) u80 80),Z1329,Z1329⟩,(R u113 Z2510 113),Z4060⟩,⟨⟨Z551,Z5432,Z551,Z551⟩,⟨(R u29 Z1473 29),(R (R Z7438 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u120 (R u104 Z2880 104) 120),Z4380⟩,⟨⟨Z904,(R (R Z5718 u102 102) u106 106),Z904,Z904⟩,Z1735,Z3359,(R Z4770 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4997 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1127,(R Z6386 u119 119),Z1127,Z1127⟩,(R u60 Z2259 60),Z3765⟩,⟨⟨(R u103 Z346 103),(R Z5240 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1380,(R (R Z7069 u16 16) u80 80),Z1380,Z1380⟩,(R u49 Z2529 49),Z4139⟩,⟨⟨Z585,(R (R Z5476 u102 102) u112 112),Z585,Z585⟩,⟨(R u29 Z1503 29),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126),Z4470⟩,⟨⟨Z933,Z5986,Z933,Z933⟩,Z1822,Z3458,(R Z4802 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5074,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R Z6586 u119 119),Z1167,Z1167⟩,(R u109 Z2322 109),Z3825⟩,⟨⟨Z478,(R (R Z5293 u106 106) u112 112),Z478,Z478⟩,⟨Z1414,(R (R Z7195 u16 16) u80 80),Z1414,Z1414⟩,(R u49 Z2579 49),Z4207⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5536,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R (R (R Z7484 u16 16) u80 80) u119 119),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u60 Z3067 60),(R Z4536 u112 112)⟩,⟨⟨Z984,Z6078,Z984,Z984⟩,(R Z1948 u40 40),Z3545,(R (R Z4833 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4924,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1008 24),Z6206,(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2199,Z3639⟩,⟨⟨(R u65 Z221 65),(R Z5178 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R Z6805 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R Z2458 u16 16) u64 64),(R Z3990 u72 72)⟩,⟨⟨Z531,(R Z5376 u100 100),Z531,Z531⟩,⟨Z1445,(R (R Z7409 u16 16) u80 80),Z1445,Z1445⟩,(R u62 Z2754 62),Z4326⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z5619 u102 102),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7740 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z3323,(R Z4739 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4966,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,(R (R Z6326 u16 16) u80 80),Z1042,Z1042⟩,(R Z2241 u111 111),Z3719⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z5216,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1347,(R (R Z6936 u16 16) u80 80),Z1347,Z1347⟩,(R u113 Z2514 113),(R Z4095 u106 106)⟩,⟨⟨Z559,(R Z5438 u112 112),Z559,Z559⟩,⟨(R u93 Z1485 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2921 113),Z4422⟩,⟨⟨Z908,(R (R Z5733 u106 106) u112 112),Z908,Z908⟩,(R (R (R Z1760 u100 100) u102 102) u106 106),Z3385,(R (R Z4777 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5007 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1143 u88 88),Z6430,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R (R (R Z2291 u106 106) u112 112) u124 124),Z3799⟩,⟨⟨(R u24 Z359 24),(R Z5249 u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1395,(R (R Z7075 u16 16) u80 80),Z1395,Z1395⟩,(R u113 Z2551 113),Z4147⟩,⟨⟨Z593,(R Z5512 u102 102),Z593,Z593⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7471 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,Z2999,(R Z4494 u112 112)⟩,⟨⟨Z957,Z6010,Z957,Z957⟩,Z1832,Z3467,(R (R Z4808 u72 72) u112 112)⟩⟩,⟨⟨⟨Z159,(R Z5097 u112 112),Z159,Z159⟩,⟨(R (R Z1197 u88 88) u119 119),(R Z6674 u119 119),(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,(R u45 Z2330 45),Z3860⟩,⟨⟨Z486,(R Z5317 u100 100),Z486,Z486⟩,⟨Z1419,(R (R Z7200 u16 16) u80 80),Z1419,Z1419⟩,(R u49 Z2589 49),(R Z4216 u100 100)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5552 u102 102) u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R u60 Z3077 60) u64 64),(R (R Z4595 u102 102) u106 106)⟩,⟨⟨Z989,Z6094,Z989,Z989⟩,(R u104 (R u103 Z2010 103) 104),Z3566,(R (R Z4844 u72 72) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19454 ok19454)
