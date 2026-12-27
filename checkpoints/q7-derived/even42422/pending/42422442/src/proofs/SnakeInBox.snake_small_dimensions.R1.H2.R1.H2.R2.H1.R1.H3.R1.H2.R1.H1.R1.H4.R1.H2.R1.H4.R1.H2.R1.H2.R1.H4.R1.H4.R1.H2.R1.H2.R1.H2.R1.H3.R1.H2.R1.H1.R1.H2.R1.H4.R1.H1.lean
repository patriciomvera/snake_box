import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s40170 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 127554489745446) (lf 57349)) (node (lf 7896026205551489900678) (lf 109963377926198) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 34638441930791) (lf 117658348077086) (lf 34638441930791) (lf 34638441930791)) (node (lf 778267) (lf 1153059503383511062) (lf 778267) (lf 778267))) (node (node (lf 13356032135) (lf 3457325) (lf 891802890870915108) (lf 13356032135)) (node (lf 55528894341157) (lf 8264843985735028801552) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 8855401021365870575662) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 1130537658029604902) (lf 1990851) (lf 1990851))) (node (node (lf 17043571204103) (lf 3539297) (lf 17043571204103) (lf 17043571204103)) (node (lf 26941055082509) (lf 6420241640352802766872) (lf 26941055082509) (lf 26941055082509)) (node (lf 118210990497927) (lf 131955757547606) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 1071971070926241872) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944596496403) (lf 109964250251288) (lf 15944596496403) (lf 15944596496403)) (node (lf 11879702701) (lf 7822203199355556839452) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 1130494775464869902) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107210014928) (lf 127552879132686) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 1597575) (lf 3227913) (lf 13288128568) (lf 1597575)) (node (lf 84122707067016) (lf 12885450816) (lf 84122707067016) (lf 84122707067016)) (node (lf 1107989974220161174) (lf 8264952087519248678956) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843421) (lf 13959913552) (lf 1843421) (lf 1843421))) (node (node (lf 84122371432581) (lf 3391803) (lf 9003074047650059616292) (lf 84122371432581)) (node (lf 125906229436549) (lf 900814493138124816) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 8265096207105371308084) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 1130534360165761072) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745239183) (lf 3342703) (lf 11745239183) (lf 11745239183)) (node (lf 130303739076749) (lf 95667712540696) (lf 130303739076749) (lf 130303739076749)) (node (lf 936859236700815496) (lf 137997836550152) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 9076428662987640897544) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 774708756708950046) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460881) (lf 105563585773596) (lf 12953460881) (lf 12953460881)) (node (lf 8929188018558074372242) (lf 1130537656418992142) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662549) (lf 9932570644) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 4630683653) (lf 3178773) (lf 129755660517446) (lf 4630683653)) (node (lf 85837127663780156267462668) (lf 14228676692) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 417835) (lf 13423181868) (lf 417835) (lf 417835)) (node (lf 1826975) (lf 792723704772952100) (lf 1826975) (lf 1826975))) (node (node (lf 11476770955) (lf 3293509) (lf 8781695110963702595632) (lf 11476770955)) (node (lf 11208532105) (lf 8855247882485865283600) (lf 11208532105) (lf 11208532105)) (node (lf 140750441922736) (lf 8855392018564662329398) (lf 140750441922736) (lf 140750441922736)) (node (lf 7449927719) (lf 135250333057080) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175837705) (lf 3408255) (lf 26939175837705) (lf 26939175837705)) (node (lf 91276186993368266130636814) (lf 105563317338136) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 129757137731780) (lf 698139315498287116) (lf 129757137731780) (lf 129757137731780)) (node (lf 62129856946257) (lf 82472767504396) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230220957683957892) (lf 810742501865848876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16308920467) (lf 900814494077648926) (lf 16308920467) (lf 16308920467)) (node (lf 9003002017000365523092) (lf 1130512368053829652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 114359276273686) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 140753327095916) (lf 4764803079)) (node (lf 855771350710796430) (lf 6420151563962208682000) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056347) (lf 8264961095818015064110) (lf 2056347) (lf 2056347)) (node (lf 942183) (lf 792724804284579878) (lf 942183) (lf 942183))) (node (node (lf 10537246859) (lf 3359063) (lf 10537246859) (lf 10537246859)) (node (lf 3154485291) (lf 8855391997673941401616) (lf 3154485291) (lf 3154485291)) (node (lf 13490495621) (lf 8855401031261475225664) (lf 13490495621) (lf 13490495621)) (node (lf 1621357445551800420) (lf 936857584546742342) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 936828446616682632) (lf 954870333050617872) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8781505959783715651726) (lf 900806797361922076) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130856783577230) (lf 1044920335097200652) (lf 130856783577230) (lf 130856783577230)) (node (lf 132507192107217) (lf 7231862344203410636812) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100615985504407) (lf 1080959579020197934) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322573477) (lf 900819991635869726) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568553951430) (lf 85222217941014) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8657952863) (lf 96768029491236) (lf 8657952863) (lf 8657952863))))) (node (node (node (node (lf 548871) (lf 3227907) (lf 135251071254566) (lf 548871)) (node (lf 1677910037) (lf 12215148598) (lf 1677910037) (lf 1677910037)) (node (lf 30239992635415) (lf 6715398563727063498796) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056413) (lf 16845684774) (lf 2056413) (lf 2056413))) (node (node (lf 9739988966106397196292) (lf 3457327) (lf 1098968476816965668) (lf 9739988966106397196292)) (node (lf 10773348923200854310916) (lf 6420178585559972954128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 532543) (lf 131953073193006) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 138000520904752) (lf 7315726437) (lf 7315726437))) (node (node (lf 25840603750407) (lf 3178857) (lf 25840603750407) (lf 25840603750407)) (node (lf 59926403915789) (lf 900814493674995736) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 1130481580922486792) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1126030764565946538) (lf 1130533264412213352) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 46731190542357) (lf 963877532842246168) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460911) (lf 7084360458003596869660) (lf 12953460911) (lf 12953460911)) (node (lf 16174948497) (lf 882790748645785614) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464106941382832) (lf 135249460641806) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1335443) (lf 3195149) (lf 15972810808) (lf 1335443)) (node (lf 237595) (lf 131954818703472) (lf 237595) (lf 237595)) (node (lf 35737953558581) (lf 8264961094718503436332) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810589) (lf 16846258284) (lf 1810589) (lf 1810589))) (node (node (lf 110511187370117) (lf 3522875) (lf 1044931877552980016) (lf 110511187370117)) (node (lf 10847144912193109418018) (lf 94567664025616) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11806208975238779568176) (lf 117659824472116) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676901) (lf 1130538758212337712) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911367) (lf 3277173) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709976289488486540) (lf 8264952076524132401176) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044949476249731208) (lf 1130512367248523272) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449927727) (lf 90169080578056) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108525703317) (lf 864777994370547742) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855301943827497320592) (lf 13423050780) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7852433429) (lf 16845537300) (lf 7852433429) (lf 7852433429)) (node (lf 16443416757) (lf 134150351650836) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074084997) (lf 3326231) (lf 127557308317776) (lf 11074084997)) (node (lf 990878240020267148) (lf 14362001475) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548459) (lf 8265105209906579554348) (lf 1548459) (lf 1548459)) (node (lf 141302345474257) (lf 882795697320525860) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 24740957888523) (lf 3227975) (lf 1153049056546455608) (lf 24740957888523)) (node (lf 15637733513) (lf 7896026197850478526480) (lf 15637733513) (lf 15637733513)) (node (lf 614467) (lf 117659958689846) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 936856485035114564) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035244958226898321416) (lf 3539327) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 91277957943850287122137102) (lf 1080973871933161496) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 129757137633420) (lf 16845471756) (lf 129757137633420) (lf 129757137633420)) (node (lf 62129856913457) (lf 96766418878476) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 30238650343447) (lf 1080958479508570156) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638579221) (lf 94568603549726) (lf 31339638579221) (lf 31339638579221)) (node (lf 7986667603) (lf 1130533258775068692) (lf 7986667603) (lf 7986667603)) (node (lf 16577896681) (lf 7231862349700968775702) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2617434119) (lf 3260709) (lf 140753863966836) (lf 2617434119)) (node (lf 8191210140077751713934) (lf 7822104113566684741648) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 7896071250339426730030) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 882796796832153638) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731940485) (lf 3277145) (lf 9731940485) (lf 9731940485)) (node (lf 90068884478223274941366282) (lf 123154966773776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15369543813) (lf 131954281152576) (lf 15369543813) (lf 15369543813)) (node (lf 197919610052710) (lf 1130533262130511942) (lf 197919610052710) (lf 197919610052710))) (node (node (lf 936845489248239752) (lf 1080943082922860560) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737416622125) (lf 86871887822876) (lf 35737416622125) (lf 35737416622125)) (node (lf 184725470322704) (lf 1071941932861472780) (lf 184725470322704) (lf 184725470322704)) (node (lf 141303419363537) (lf 8781388846397831544844) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 118209782161559) (lf 13087653934) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702859460757) (lf 900825489194090526) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553853078) (lf 891797948437413910) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1720445433782452286) (lf 114360215797796) (lf 1720445433782452286) (lf 1720445433782452286))))) (node (node (node (node (lf 1106053) (lf 3326211) (lf 108863462883376) (lf 1106053)) (node (lf 31337759285257) (lf 109964048228416) (lf 31337759285257) (lf 31337759285257)) (node (lf 93694038668630720082395158) (lf 7895990184446622285868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826971) (lf 458779) (lf 1826971) (lf 1826971))) (node (node (lf 1188963496839159814) (lf 3391797) (lf 9002893903664964468772) (lf 1188963496839159814)) (node (lf 11611185285) (lf 900806796556615696) (lf 11611185285) (lf 11611185285)) (node (lf 4228243487) (lf 8265006135112823734324) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 1130512369932877872) (lf 7852630117) (lf 7852630117))) (node (node (lf 87420906365067) (lf 3309929) (lf 87420906365067) (lf 87420906365067)) (node (lf 90673421238059478307651596) (lf 94568200896536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035271) (lf 10402988040) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175177963) (lf 1130538761970434152) (lf 16175177963) (lf 16175177963))) (node (node (lf 46732801187861) (lf 783715955829489692) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607919) (lf 98966515908636) (lf 132504104607919) (lf 132504104607919)) (node (lf 1728595) (lf 936833944174329870) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 7231862345302922264590) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 872488965) (lf 3211535) (lf 108864805060676) (lf 872488965)) (node (lf 1302683) (lf 1638595) (lf 1302683) (lf 1302683)) (node (lf 1405154423445291032) (lf 7822284272944942678060) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510338079) (lf 16846323828) (lf 6510338079) (lf 6510338079))) (node (node (lf 13490069641) (lf 3440961) (lf 1107982273275691056) (lf 13490069641)) (node (lf 11745419399) (lf 7822203192758487072784) (lf 11745419399) (lf 11745419399)) (node (lf 11806492703664705568816) (lf 7822284278442500816950) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9003074085041038983332) (lf 108862053597240) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6420178585566483398790) (lf 3309943) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026184060971) (lf 8264961083723387158552) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027366541) (lf 1130533257969762312) (lf 14027366541) (lf 14027366541)) (node (lf 16175194343) (lf 129751499767816) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516339626117) (lf 1008895937332641822) (lf 99516339626117) (lf 99516339626117)) (node (lf 7717953587) (lf 117658213859356) (lf 7717953587) (lf 7717953587)) (node (lf 117112149942421) (lf 1130494775867523092) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896983) (lf 738671706507608084) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 140751448047696) (lf 13221601413)) (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 123156845821996) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942032) (lf 1044925283906158628) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 80999653353768227677749252) (lf 3195211) (lf 8781695128555888640080) (lf 80999653353768227677749252)) (node (lf 15637815433) (lf 900825488254566416) (lf 15637815433) (lf 15637815433)) (node (lf 1728707) (lf 954873085050912832) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 1130533261996294212) (lf 16577847527) (lf 16577847527))) (node (node (lf 79724190736521) (lf 774708755769425936) (lf 79724190736521) (lf 79724190736521)) (node (lf 131404458762415) (lf 8265105198911463276568) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730767) (lf 792718755963994124) (lf 16040730767) (lf 16040730767)) (node (lf 62129722695729) (lf 114358605185036) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47830836371475) (lf 13087637548) (lf 47830836371475) (lf 47830836371475)) (node (lf 64325255864357) (lf 8855220868584682405918) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 1130538756333289492) (lf 65426781003799) (lf 65426781003799)) (node (lf 140753999134952) (lf 8781388851895389683734) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 7305658340891777351716) (lf 10134560903)) (node (lf 352291) (lf 5829873768000938803216) (lf 352291) (lf 352291)) (node (lf 4094009373) (lf 954873083842953262) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 936839992360697894) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049477) (lf 3391835) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452171) (lf 7084252369413516525592) (lf 11745452171) (lf 11745452171)) (node (lf 1468220762288046086) (lf 15034024032) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1908967) (lf 1130537660177088582) (lf 1908967) (lf 1908967))) (node (node (lf 82814444134824463330082835) (lf 9664225296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62126769446959) (lf 7084324429206577840156) (lf 62126769446959) (lf 62126769446959)) (node (lf 1974481) (lf 1153006726154289164) (lf 1974481) (lf 1974481)) (node (lf 132507057856721) (lf 82472901722126) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 100615985488007) (lf 109963243708468) (lf 100615985488007) (lf 100615985488007)) (node (lf 1098981675319574676) (lf 105563719991326) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510272537) (lf 1044920335768289302) (lf 6510272537) (lf 6510272537)) (node (lf 8657969217) (lf 134151425392676) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 134152230699056) (lf 1597573)) (node (lf 84122774184073) (lf 1008911876090257472) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968418967) (lf 7084360466799689891884) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 16845930564) (lf 1810525) (lf 1810525))) (node (node (lf 110510650499207) (lf 3178809) (lf 8707755005684329529380) (lf 110510650499207)) (node (lf 15369281669) (lf 6420241635954756255760) (lf 15369281669) (lf 15369281669)) (node (lf 12953575599) (lf 963880283500363828) (lf 12953575599) (lf 12953575599)) (node (lf 7852564517) (lf 1130531061630828592) (lf 7852564517) (lf 7852564517))) (node (node (lf 96216999387271) (lf 3211631) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318390243469) (lf 7822203197156533583896) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455598217) (lf 747682759421771784) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057823917) (lf 1130537662861443182) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 86321931657363) (lf 1080971123422527516) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174686381) (lf 900825489059872796) (lf 16174686381) (lf 16174686381)) (node (lf 14295916691) (lf 1130533258372415502) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 6051207677487115059220) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409392645) (lf 3375377) (lf 135253084520516) (lf 1409392645)) (node (lf 10478020865789331144716) (lf 1080980471888609364) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499763) (lf 105564659515436) (lf 499763) (lf 499763)) (node (lf 1843423) (lf 17181139072) (lf 1843423) (lf 1843423))) (node (node (lf 1006739467) (lf 3547567) (lf 8707800048277673082928) (lf 1006739467)) (node (lf 100617059360903) (lf 6715425569931664982032) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115624304816) (lf 105565330604086) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047274567) (lf 138004279394360) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361898509) (lf 3219847) (lf 44531361898509) (lf 44531361898509)) (node (lf 25841409253391) (lf 7822284261949826400280) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906611397) (lf 1130537656016338952) (lf 15906611397) (lf 15906611397)) (node (lf 16040911023) (lf 1152996279987929096) (lf 16040911023) (lf 16040911023))) (node (node (lf 6641530511650192507012) (lf 10603749406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 6420241643651337650206) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364932) (lf 137998641856532) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13798700558169410289718) (lf 91269531746326) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1105927) (lf 3408159) (lf 135255500439656) (lf 1105927)) (node (lf 10551960982613777399822) (lf 16107724912) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 98967723868206) (lf 1466523) (lf 1466523)) (node (lf 876645) (lf 1130537657895387172) (lf 876645) (lf 876645))) (node (node (lf 86321394720907) (lf 3211601) (lf 86321394720907) (lf 86321394720907)) (node (lf 127554490237064) (lf 105562780467216) (lf 127554490237064) (lf 127554490237064)) (node (lf 1459221259480481796) (lf 8265096213702441074752) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781927) (lf 1130537660042870852) (lf 16577781927) (lf 16577781927))) (node (node (lf 114908697059465) (lf 864770297789153296) (lf 114908697059465) (lf 114908697059465)) (node (lf 131403384938639) (lf 123155503644696) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845455) (lf 1130511268005314572) (lf 16040845455) (lf 16040845455)) (node (lf 70926083956785) (lf 135249326424076) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 87421443301523) (lf 109962840096803) (lf 87421443301523) (lf 87421443301523)) (node (lf 93091568025198314593337380) (lf 7822230222052832739358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 747682760361295894) (lf 118211661586583) (lf 118211661586583)) (node (lf 17181868264) (lf 7305658333195195957270) (lf 17181868264) (lf 17181868264)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 9076545771971115532324) (lf 11208351879)) (node (lf 1400995) (lf 6715317483540607893520) (lf 1400995) (lf 1400995)) (node (lf 12685058221) (lf 8265096203806836424750) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 1130533259983028262) (lf 1892515) (lf 1892515))) (node (node (lf 6346382602072256233604) (lf 3375457) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 85772107743256) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430052551) (lf 8855446078252865290324) (lf 14430052551) (lf 14430052551)) (node (lf 16175145161) (lf 1153030366660919366) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013723795) (lf 711652308504789016) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672337) (lf 8264916049926136627228) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027399313) (lf 16845488142) (lf 14027399313) (lf 14027399313)) (node (lf 132507057660081) (lf 9529917454) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6715326495144419672198) (lf 12080930868) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 8855392005370522796062) (lf 1499191) (lf 1499191)) (node (lf 189122443116568) (lf 1130534358420930582) (lf 189122443116568) (lf 189122443116568)) (node (lf 17248952513) (lf 11140530214) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 129753513033766) (lf 155653)) (node (lf 7896026205551422750854) (lf 109964250497078) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772698647) (lf 8855446048566051340318) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765570287955020955674) (lf 11007123492) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 7305658333200028598407) (lf 3506477) (lf 1044925280483213348) (lf 7305658333200028598407)) (node (lf 55528357404677) (lf 8855139796094808195088) (lf 55528357404677) (lf 55528357404677)) (node (lf 4362592311) (lf 117659421818926) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 1107976778201088038) (lf 1990819) (lf 1990819))) (node (node (lf 25839664226311) (lf 3162467) (lf 25839664226311) (lf 25839664226311)) (node (lf 59926672416805) (lf 6641602569237720039448) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503909063) (lf 131956428636256) (lf 15503909063) (lf 15503909063)) (node (lf 7449960523) (lf 1130534362313244752) (lf 7449960523) (lf 7449960523))) (node (node (lf 29139004465171) (lf 954846689523949592) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783085) (lf 7895990175650529263644) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027399313) (lf 792718756098211854) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464107210014896) (lf 129751902421006) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1204363) (lf 3260681) (lf 13959299128) (lf 1204363)) (node (lf 10268885128) (lf 13087801408) (lf 10268885128) (lf 10268885128)) (node (lf 1107986125593821334) (lf 8855247897879028072492) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101304989) (lf 15570526312) (lf 15101304989) (lf 15101304989))) (node (node (lf 9731907717) (lf 3440955) (lf 9076861023945032040484) (lf 9731907717)) (node (lf 8412526040113556504708) (lf 7822194185559232315408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 864796144030826654) (lf 8855392017465150701620) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638241445) (lf 1098975076504469552) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 3375473) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936768500368374268044) (lf 900818891721572376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560226109437932765320) (lf 882790748243132424) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584211051) (lf 78074452492296) (lf 7584211051) (lf 7584211051))) (node (node (lf 117110136283283) (lf 783715955963707422) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174817457) (lf 954873082634993692) (lf 16174817457) (lf 16174817457)) (node (lf 1744981) (lf 1107970730014720014) (lf 1744981) (lf 1744981)) (node (lf 16443662517) (lf 107762072190996) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4630814725) (lf 3277077) (lf 130855172161606) (lf 4630814725)) (node (lf 103914386137229) (lf 1080981571400237142) (lf 103914386137229) (lf 103914386137229)) (node (lf 11584834534455200006170) (lf 8265096202707324796972) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843297) (lf 1130500274499485732) (lf 1843297) (lf 1843297))) (node (node (lf 11476787339) (lf 3342661) (lf 8781713125362212110384) (lf 11476787339)) (node (lf 15637733541) (lf 98965710602256) (lf 15637733541) (lf 15637733541)) (node (lf 140750441906352) (lf 116560447045686) (lf 140750441906352) (lf 140750441906352)) (node (lf 7986798663) (lf 138005219033144) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361882121) (lf 3441023) (lf 44531361882121) (lf 44531361882121)) (node (lf 91277957943850287122169894) (lf 954873082366558232) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 120960239304844) (lf 1130484879725854732) (lf 120960239304844) (lf 120960239304844)) (node (lf 62129856946225) (lf 6051207673089068548108) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230220957885309060) (lf 864785690951942188) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8929043885775664726162) (lf 7822194193255813709854) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653250196) (lf 936833944576983060) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577650871) (lf 135249997512726) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1543626759) (lf 3178789) (lf 135255903092846) (lf 1543626759)) (node (lf 999886538786652302) (lf 6641512492847125954576) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9224227824150015983770) (lf 100067235512366) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843843) (lf 1130500274633703462) (lf 843843) (lf 843843))) (node (node (lf 11610988683) (lf 3424599) (lf 11610988683) (lf 11610988683)) (node (lf 3020251147) (lf 116557896908816) (lf 3020251147) (lf 3020251147)) (node (lf 125907571875973) (lf 117660629778496) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621357445551800420) (lf 1130517868967493702) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 7674638247921714299016) (lf 963849490866397200) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8781505959783715618958) (lf 7822131141761518780444) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130856783495310) (lf 1130531059214909452) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507192107185) (lf 7305649320498383061004) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118208171548823) (lf 11677319203) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322573461) (lf 8264961087021922041886) (lf 134702322573461) (lf 134702322573461)) (node (lf 999917328870719638) (lf 137998776074262) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1720445434319454302) (lf 11006312484) (lf 1720445434319454302) (lf 1720445434319454302))))) (node (node (node (node (lf 155659) (lf 3260675) (lf 140748629475366) (lf 155659)) (node (lf 31337759301641) (lf 12214362166) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424633258023) (lf 7084333445201925619756) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810587) (lf 11811553307) (lf 1810587) (lf 1810587))) (node (node (lf 9739988966106397196292) (lf 3506479) (lf 1107975676205924388) (lf 9739988966106397196292)) (node (lf 10773348927598900822020) (lf 6641539514444890226704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309039) (lf 900819993112264756) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 882802294390292528) (lf 7852597349) (lf 7852597349))) (node (node (lf 81604190059559036492267526) (lf 3211625) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 90671650296583557193433100) (lf 7822194189957278826520) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912455614661) (lf 698139315229851656) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 1071984265065775208) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 1080971123154092056) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702673) (lf 900818891990007836) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353737) (lf 1130511268139532302) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818463007429755056) (lf 140747018862606) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1597587) (lf 3244301) (lf 16375513144) (lf 1597587)) (node (lf 253979) (lf 1638435) (lf 253979) (lf 253979)) (node (lf 31339772813337) (lf 8855256905078282829868) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 15973179502) (lf 1826911) (lf 1826911))) (node (node (lf 13490004101) (lf 3350935) (lf 1062946276330897456) (lf 13490004101)) (node (lf 10847144907794593103878) (lf 6715398548333900709904) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 96718788228421268288241712) (lf 8855446060660679245876) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 1153059505128341552) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480967) (lf 3162487) (lf 10671480967) (lf 10671480967)) (node (lf 8707709974640019669132) (lf 98966247473176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1486246156182241290) (lf 936833943771676680) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 13503521126143666995246) (lf 96766150443016) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516071190661) (lf 109962102816798) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 7896161312436369653788) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 738675560972320788) (lf 64327135043605) (lf 64327135043605)) (node (lf 134705544077493) (lf 135249863294996) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 129756331606096) (lf 13221568645)) (node (lf 990895282651873428) (lf 14362894422) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548443) (lf 8855401020266358947884) (lf 1548443) (lf 1548443)) (node (lf 1153045214564942032) (lf 1130511269615927332) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 24740152582149) (lf 3260743) (lf 9445669822222513602628) (lf 24740152582149)) (node (lf 11879620745) (lf 8264961079325340647440) (lf 11879620745) (lf 11879620745)) (node (lf 680003) (lf 8855446061760190873654) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 1130517868833275972) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389090457605750796) (lf 684626310546522128) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 97318524510375) (lf 13423018008) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966988999) (lf 738675560435449868) (lf 14966988999) (lf 14966988999)) (node (lf 70926084202545) (lf 9395699724) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 47830836387863) (lf 11543085091) (lf 47830836387863) (lf 47830836387863)) (node (lf 29140480991253) (lf 7084333437505344225310) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986667591) (lf 1071941933398343700) (lf 7986667591) (lf 7986667591)) (node (lf 17249001705) (lf 7305649325995941199894) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4764917767) (lf 3309861) (lf 140753998184566) (lf 4764917767)) (node (lf 1335331) (lf 7895891089861657165840) (lf 1335331) (lf 1335331)) (node (lf 4362575901) (lf 8265006131814288850990) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 1130511269750145062) (lf 1892581) (lf 1892581))) (node (node (lf 95118293082253) (lf 3293529) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745468587) (lf 131951059927056) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 1080980472224153684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 197919610052708) (lf 1071965573368102982) (lf 197919610052708) (lf 197919610052708))) (node (node (lf 1204243) (lf 1080971122617221136) (lf 1204243) (lf 1204243)) (node (lf 26941189365777) (lf 6420241642551826022428) (lf 26941189365777) (lf 26941189365777)) (node (lf 1513271053890756624) (lf 1130537656284774412) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 141303419363505) (lf 9002749775282748817420) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 100615985488019) (lf 819754099167117364) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702322458773) (lf 7822284265248361283614) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 1130512368188047382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720439936224313406) (lf 127554355527716) (lf 1720439936224313406) (lf 1720439936224313406))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 114361021104176) (lf 1138821)) (node (lf 1677893641) (lf 109964250579008) (lf 1677893641) (lf 1677893641)) (node (lf 93696104730989123407855654) (lf 8264925065921484406828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056403) (lf 1269816) (lf 2056403) (lf 2056403))) (node (node (lf 1188963496839159812) (lf 3424565) (lf 9076680879959936892964) (lf 1188963496839159812)) (node (lf 15369347237) (lf 7822131135164449013776) (lf 15369347237) (lf 15369347237)) (node (lf 516143) (lf 8855301945472603127860) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 936845489918836784) (lf 7315693637) (lf 7315693637))) (node (node (lf 96216999387275) (lf 3342697) (lf 96216999387275) (lf 96216999387275)) (node (lf 90673421238059478307602444) (lf 6715398552731947221016) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614601) (lf 16845438984) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057873069) (lf 1130534364192292972) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801122309) (lf 810737553593761820) (lf 46732801122309) (lf 46732801122309)) (node (lf 132503030849681) (lf 7822239228152575868956) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839167571) (lf 1044920335231418382) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 7305649321597894688782) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1409359877) (lf 3244303) (lf 114362363281476) (lf 1409359877)) (node (lf 1269907) (lf 963886874261880899) (lf 1269907) (lf 1269907)) (node (lf 1405158271937331224) (lf 7896071249239915102252) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 778327) (lf 16509747227) (lf 778327) (lf 778327))) (node (node (lf 13490135177) (lf 3473729) (lf 1153018270220484656) (lf 13490135177)) (node (lf 15503581351) (lf 8264925050528321617936) (lf 15503581351) (lf 15503581351)) (node (lf 11806492703664571351088) (lf 7896071254737473241142) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1892455) (lf 138001997414456) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3342711) (lf 1187857) (lf 1187857)) (node (lf 26941189316623) (lf 8855256894083166552088) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906611409) (lf 1071941932593037320) (lf 15906611409) (lf 15906611409)) (node (lf 132507192058031) (lf 135249057988616) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670533) (lf 1008913529518686238) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691405331) (lf 8855446047466539712540) (lf 3691405331) (lf 3691405331)) (node (lf 134705007206597) (lf 792718756500865044) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896951) (lf 7305649324896429572116) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 129757942218856) (lf 11074183301)) (node (lf 10551816850382935736334) (lf 15033983072) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564827) (lf 131952938975276) (lf 1564827) (lf 1564827)) (node (lf 140752589668560) (lf 1062939682415673380) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 9887580933094851559428) (lf 3244363) (lf 9445777915210640457808) (lf 9887580933094851559428)) (node (lf 96768164659336) (lf 7822284257551779889168) (lf 96768164659336) (lf 96768164659336)) (node (lf 1613893) (lf 1080973874617516096) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1071964473856475204) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316511015053) (lf 783715955024183312) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221903) (lf 8855401009271242670104) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845511) (lf 85221546852364) (lf 16040845511) (lf 16040845511)) (node (lf 62129722499121) (lf 127552744914956) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 47832447049751) (lf 810743601377476654) (lf 47832447049751) (lf 47832447049751)) (node (lf 64325255864341) (lf 95668115193886) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 16845553686) (lf 65426780905495) (lf 65426780905495)) (node (lf 17181884660) (lf 9002749780780306956310) (lf 17181884660) (lf 17181884660)))) (node (node (node (lf 11208302727) (lf 3227943) (lf 8560036937906308562980) (lf 11208302727)) (node (lf 417827) (lf 6346382602065745772560) (lf 417827) (lf 417827)) (node (lf 12953559221) (lf 1080973873409556526) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 1130517866820010022) (lf 1925351) (lf 1925351))) (node (node (lf 10537246853) (lf 3490139) (lf 10537246853) (lf 10537246853)) (node (lf 15772016811) (lf 900805697581842456) (lf 15772016811) (lf 15772016811)) (node (lf 1468229558381068294) (lf 16107765872) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16175145189) (lf 1107994370387132486) (lf 16175145189) (lf 16175145189))) (node (node (lf 10134659219) (lf 13087408144) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688721) (lf 900814493943431196) (lf 62125695688721) (lf 62125695688721)) (node (lf 1712273) (lf 698140415144149006) (lf 1712273) (lf 1712273)) (node (lf 132507057856689) (lf 90169483231246) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118208171532423) (lf 109964250480692) (lf 118208171532423) (lf 118208171532423)) (node (lf 1098977826827436180) (lf 954873082769211422) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510256153) (lf 1130531059885998102) (lf 6510256153) (lf 6510256153)) (node (lf 8657838145) (lf 135250937036836) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 135251742343216) (lf 1138823)) (node (lf 84122707067016) (lf 1080969471201927232) (lf 84122707067016) (lf 84122707067016)) (node (lf 135801968320663) (lf 900818893063749676) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 13288128539) (lf 6510321749) (lf 6510321749))) (node (node (lf 10268778631) (lf 3211577) (lf 9002902910864219226148) (lf 10268778631)) (node (lf 99517413499013) (lf 6641602564839673528336) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 1080973873812209716) (lf 12953575583) (lf 12953575583)) (node (lf 6778560549) (lf 1062946279485440048) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956871) (lf 3244399) (lf 9731956871) (lf 9731956871)) (node (lf 130304007577765) (lf 7895990173451506008088) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 1130494775062216712) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177901) (lf 1130538762373087342) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516071190675) (lf 10940022812) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766673) (lf 7822284264148849655836) (lf 106114751766673) (lf 106114751766673)) (node (lf 16309215443) (lf 1071941932995690510) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 90169885884436) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483134469) (lf 3408145) (lf 140750642741316) (lf 2483134469)) (node (lf 10478164980977407000588) (lf 14227767331) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499755) (lf 954873083708735532) (lf 499755) (lf 499755)) (node (lf 15101321375) (lf 17181925504) (lf 15101321375) (lf 15101321375))) (node (node (lf 2885804043) (lf 3178821) (lf 8781587024572645507120) (lf 2885804043)) (node (lf 127005875364007) (lf 7084360451406527102992) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151792) (lf 954873084379824182) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274535) (lf 138004547862584) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854089) (lf 3416479) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026049810471) (lf 7896071238244798824472) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832672909) (lf 1130538755527983112) (lf 14832672909) (lf 14832672909)) (node (lf 1080995317913796782) (lf 78074720927756) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7822122132367603810436) (lf 13087522846) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16308936883) (lf 6641602572536254922782) (lf 16308936883) (lf 16308936883)) (node (lf 990909030104334484) (lf 882790749048438804) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880279) (lf 96767089967126) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 140753058660456) (lf 1006706695)) (node (lf 10551960982613777367054) (lf 5756068777307456864272) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 2056371) (lf 7084369475098456277038) (lf 2056371) (lf 2056371)) (node (lf 942181) (lf 1107975678689460260) (lf 942181) (lf 942181))) (node (node (lf 95117487743115) (lf 3244369) (lf 95117487743115) (lf 95117487743115)) (node (lf 127555161342088) (lf 963880281084444688) (lf 127555161342088) (lf 127555161342088)) (node (lf 11953940565910645915652) (lf 8855392024062220468288) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 1107993270875504708) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697043081) (lf 878307490117713936) (lf 114908697043081) (lf 114908697043081)) (node (lf 7010555477762724118670) (lf 131951596797976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130856783577286) (lf 891797947766325260) (lf 130856783577286) (lf 130856783577286)) (node (lf 111225898279995991998988336) (lf 140746884644876) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 100615582834835) (lf 109962841055278) (lf 100615582834835) (lf 100615582834835)) (node (lf 93091568025198314593337364) (lf 7896017198347805163550) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164759) (lf 1130494776001740822) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 9445525681745670045718) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355835527) (lf 3195179) (lf 9445480653445977653284) (lf 13355835527)) (node (lf 1466531) (lf 7084252365015470014480) (lf 1466531) (lf 1466531)) (node (lf 12685058205) (lf 8855392014166615818286) (lf 12685058205) (lf 12685058205)) (node (lf 1990891) (lf 1071947981182058534) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 26941055131661) (lf 900806797093486616) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503794375) (lf 123159530176596) (lf 15503794375) (lf 15503794375)) (node (lf 1974505) (lf 1153059506604736582) (lf 1974505) (lf 1974505))) (node (node (lf 14161207443) (lf 878288798956634136) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446929) (lf 8855211860285916020764) (lf 62126769446929) (lf 62126769446929)) (node (lf 16175079633) (lf 738675560569667598) (lf 16175079633) (lf 16175079633)) (node (lf 141303419314385) (lf 107761669537806) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7895918115861830975622) (lf 12080144436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772796967) (lf 116558836432926) (lf 31339772796967) (lf 31339772796967)) (node (lf 778333) (lf 1130537656955863062) (lf 778333) (lf 778333)) (node (lf 17248821441) (lf 107763280150566) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 130853024677926) (lf 90119)) (node (lf 1253401) (lf 954863182198366262) (lf 1253401) (lf 1253401)) (node (lf 65424767508519) (lf 123155906297886) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827037) (lf 16845668388) (lf 1827037) (lf 1827037))) (node (node (lf 1122313) (lf 3359023) (lf 1062939679261130788) (lf 1122313)) (node (lf 10773132750418740527108) (lf 85771570872336) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362592303) (lf 8855446057362144362542) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 1130538757541249062) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603766799) (lf 3195235) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926672416781) (lf 6715389545532692463640) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430036103) (lf 698134917183275016) (lf 14430036103) (lf 14430036103)) (node (lf 16040960235) (lf 1130537660848177232) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509587) (lf 954870333587488792) (lf 46731190509587) (lf 46731190509587)) (node (lf 97318524526737) (lf 8264925057125391384604) (lf 97318524526737) (lf 97318524526737)) (node (lf 16175079633) (lf 1130500273023090702) (lf 16175079633) (lf 16175079633)) (node (lf 8892402629997261095088) (lf 130851414065166) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1335435) (lf 3293449) (lf 15570108472) (lf 1335435)) (node (lf 10268868744) (lf 116561655914580) (lf 10268868744) (lf 10268868744)) (node (lf 1107989974220062870) (lf 98967589650476) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810645) (lf 16846225512) (lf 1810645) (lf 1810645))) (node (node (lf 110510650499205) (lf 3473723) (lf 9445795905419894161444) (lf 110510650499205)) (node (lf 1368103) (lf 8264916043329066860560) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 116560312827956) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1130537658700693552) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 3482023) (lf 10671480971) (lf 10671480971)) (node (lf 8707709976289488486564) (lf 7822230218754297856024) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044945627757707400) (lf 1130511267736879112) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 6124994647185017716744) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321931657349) (lf 810737553727979550) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686353) (lf 963880281889751068) (lf 16174686353) (lf 16174686353)) (node (lf 7852433477) (lf 1130538755930636302) (lf 7852433477) (lf 7852433477)) (node (lf 16443547861) (lf 114359142055956) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 9463472261) (lf 3162391) (lf 135253218738246) (lf 9463472261)) (node (lf 121506572181645) (lf 14362001443) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564861) (lf 8855392013067104190508) (lf 1564861) (lf 1564861)) (node (lf 8657838161) (lf 90170355810340) (lf 8657838161) (lf 8657838161))) (node (node (lf 765696608578928779) (lf 3162439) (lf 9445804919216218685488) (lf 765696608578928779)) (node (lf 11879637129) (lf 900819990696345616) (lf 11879637129) (lf 11879637129)) (node (lf 565315) (lf 8265105215404137693238) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 891820488761327684) (lf 7986798631) (lf 7986798631))) (node (node (lf 44533509398541) (lf 3473791) (lf 44533509398541) (lf 44533509398541)) (node (lf 91277957880799342247591950) (lf 963880281621315608) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 129756332327052) (lf 698140415009931276) (lf 129756332327052) (lf 129756332327052)) (node (lf 70926084202601) (lf 90169349013516) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1237015) (lf 109962706837548) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 7895981169550786134046) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1130517865612050452) (lf 1761367) (lf 1761367)) (node (lf 1112522164304265398) (lf 6125057705276382412822) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 140753461313646) (lf 2617368583)) (node (lf 999903581552459926) (lf 6715299469142098378768) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1548349) (lf 900825490267832366) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 91269867438118) (lf 942187) (lf 942187))) (node (node (lf 86321394720901) (lf 3178841) (lf 86321394720901) (lf 86321394720901)) (node (lf 7181017131) (lf 117657408552976) (lf 7181017131) (lf 7181017131)) (node (lf 15369674949) (lf 8855446067257749012544) (lf 15369674949) (lf 15369674949)) (node (lf 1621357445551800420) (lf 1044943975603830854) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 936845489248256140) (lf 963877532305375248) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8781505959233624260750) (lf 7895918118056491204636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 1062934733606715404) (lf 1712209) (lf 1712209)) (node (lf 141303419363561) (lf 8560027917512914272268) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615582834823) (lf 11678277678) (lf 100615582834823) (lf 100615582834823)) (node (lf 103915996881045) (lf 8855256897381701435422) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951382) (lf 882790749182656534) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1720445434319454270) (lf 107763145932836) (lf 1720445434319454270) (lf 1720445434319454270))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 11811618864) (lf 548883)) (node (lf 1677910025) (lf 13087719478) (lf 1677910025) (lf 1677910025)) (node (lf 65424633258007) (lf 900815594528817196) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827027) (lf 11812429872) (lf 1827027) (lf 1827027))) (node (node (lf 1188959098322862084) (lf 3178801) (lf 1153011673150717988) (lf 1188959098322862084)) (node (lf 88255274414894044026257412) (lf 6715326490739862650896) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 8264961099116549947444) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 1130511270421233712) (lf 7047258181) (lf 7047258181))) (node (node (lf 9961376916589078724614) (lf 3228009) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 90673421238059478307651620) (lf 8264916047727113371672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595147973) (lf 1130484879457419272) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429734148749317144620) (lf 1130534363923857512) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 29139004465157) (lf 10201096216) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174686383) (lf 7822230220953321111580) (lf 16174686383) (lf 16174686383)) (node (lf 132505178546321) (lf 891797947900542990) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986913395) (lf 6125057700878335901710) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 16509747256) (lf 7158066364012550996100)) (node (lf 221203) (lf 1638563) (lf 221203) (lf 221203)) (node (lf 35737953558553) (lf 100067101294636) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338135) (lf 16846274670) (lf 6510338135) (lf 6510338135))) (node (node (lf 10268844169) (lf 3375425) (lf 1071953475719856176) (lf 10268844169)) (node (lf 10847144912192639614982) (lf 7084333429808762830864) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11806492703664705601592) (lf 123157382692916) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547813) (lf 107762541953080) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222791) (lf 3252619) (lf 11745222791) (lf 11745222791)) (node (lf 8707709976289488437388) (lf 7084369463003828371480) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832771269) (lf 1044920334828765192) (lf 14832771269) (lf 14832771269)) (node (lf 16175194347) (lf 9127264264) (lf 16175194347) (lf 16175194347))) (node (node (lf 117108257235077) (lf 954849988058832926) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691421747) (lf 8855392004271011168284) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 1130493676355878932) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1103514964915290292) (lf 140747421515796) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 130855843250256) (lf 10000375941)) (node (lf 990895282651873420) (lf 15033172003) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056381) (lf 117659287601196) (lf 2056381) (lf 2056381)) (node (lf 123709958095056) (lf 891802896575283236) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 24740957921293) (lf 3293511) (lf 9445669823322025230406) (lf 24740957921293)) (node (lf 15637815461) (lf 8855256889685120040976) (lf 15637815461) (lf 15637815461)) (node (lf 1614019) (lf 123157516910646) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1044942876092203076) (lf 15638257863) (lf 15638257863))) (node (node (lf 10035389090457605750792) (lf 684626312694005776) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318524477583) (lf 8855392002071987912728) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730823) (lf 747682759690207244) (lf 16040730823) (lf 16040730823)) (node (lf 62129856716849) (lf 107761535320076) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832447000599) (lf 11544059948) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987412517) (lf 7822203200455068467230) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839052823) (lf 1130534358286712852) (lf 5839052823) (lf 5839052823)) (node (lf 17248985321) (lf 8560027923010472411158) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 747687701855387684) (lf 4765048839)) (node (lf 303139) (lf 8855121781696298680336) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 8855301942174068244526) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 891803996086911014) (lf 1925349) (lf 1925349))) (node (node (lf 10537279629) (lf 3342681) (lf 10537279629) (lf 10537279629)) (node (lf 11611234443) (lf 6420169582758764707864) (lf 11611234443) (lf 11611234443)) (node (lf 1630279) (lf 14228717652) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 1130534361642156102) (lf 16175145191) (lf 16175145191))) (node (node (lf 1543675923) (lf 9663963152) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688749) (lf 6641602571436743295004) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712329) (lf 1107970729880502284) (lf 1712329) (lf 1712329)) (node (lf 132507191877809) (lf 9076536751577721241612) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118208171532435) (lf 864790095440904244) (lf 118208171532435) (lf 118208171532435)) (node (lf 846776247694688404) (lf 8265006123018195828766) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510272597) (lf 936833944711200790) (lf 6510272597) (lf 6510272597)) (node (lf 2105473) (lf 129753378816036) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 129754184122416) (lf 1204357)) (node (lf 3825410069) (lf 954868679756505152) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 8855220876281263800364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 2056248) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432583) (lf 3359031) (lf 9445615761434799013924) (lf 84122371432583)) (node (lf 12148056197) (lf 7895918111459421437968) (lf 12148056197) (lf 12148056197)) (node (lf 516127) (lf 105565196386356) (lf 516127) (lf 516127)) (node (lf 7315693605) (lf 1130517867491098672) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731956875) (lf 3244397) (lf 9731956875) (lf 9731956875)) (node (lf 130304007577771) (lf 7084333434206809341976) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 738675560167014408) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726061) (lf 1130537662727225452) (lf 15906726061) (lf 15906726061))) (node (node (lf 83418980732527781374738436) (lf 864780749122306076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460909) (lf 8264961085922410414108) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 1130531059349127182) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 1152999578522812430) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483101701) (lf 3293455) (lf 127556503011396) (lf 2483101701)) (node (lf 1269899) (lf 963886881576763476) (lf 1269899) (lf 1269899)) (node (lf 1405158271937314840) (lf 8265006130714777223212) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6376054815) (lf 16510050422) (lf 6376054815) (lf 6376054815))) (node (node (lf 7379382255801213173892) (lf 3506497) (lf 9445624775231123537968) (lf 7379382255801213173892)) (node (lf 12282290311) (lf 8855220860888101011472) (lf 12282290311) (lf 12282290311)) (node (lf 141300197744817) (lf 8265006136212335362102) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449944167) (lf 114359611818040) (lf 7449944167) (lf 7449944167))) (node (node (lf 9346855575561) (lf 3449251) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026184060967) (lf 100065759117336) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832771213) (lf 1130534357481406472) (lf 14832771213) (lf 14832771213)) (node (lf 16175194287) (lf 140746616209416) (lf 16175194287) (lf 16175194287))) (node (node (lf 117110136348821) (lf 1080971123556745246) (lf 117110136348821) (lf 117110136348821)) (node (lf 7717969971) (lf 123155772080156) (lf 7717969971) (lf 7717969971)) (node (lf 121510330671253) (lf 1130500273425743892) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798647) (lf 8560027921910960783380) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 130857453863016) (lf 13221666949)) (node (lf 10551960965571011592206) (lf 16107462768) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056383) (lf 7822230230848925761582) (lf 2056383) (lf 2056383)) (node (lf 140752589652176) (lf 1071946881670430756) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9887652990688889487364) (lf 3342667) (lf 8781713142954398154832) (lf 9887652990688889487364)) (node (lf 127555161342116) (lf 8265006115321614434320) (lf 127555161342116) (lf 127555161342116)) (node (lf 1459221260487139394) (lf 13423345728) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059469) (lf 878297594512916496) (lf 114908697059469) (lf 114908697059469)) (node (lf 96218744414351) (lf 117657945423896) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966907023) (lf 137998104985612) (lf 14966907023) (lf 14966907023)) (node (lf 70926084153425) (lf 129751768203276) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 84023517546404981246148614) (lf 864786796906020910) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 64324987297813) (lf 6715425577628246376478) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038389123694614) (lf 738675561106538518) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16510779624) (lf 9076536757075279380502) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 13355786375) (lf 3260711) (lf 8707610890496253411364) (lf 13355786375)) (node (lf 1351843) (lf 6420169578360718196752) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 13423198254) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 1044926383417786406) (lf 1990887) (lf 1990887))) (node (node (lf 11610988677) (lf 3539291) (lf 11610988677) (lf 11610988677)) (node (lf 8633859947400709554314) (lf 8264843990133075312664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504384708614) (lf 8855401042256591503444) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145189) (lf 1130538759688732742) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013707411) (lf 734172511369134104) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 7822194192156302082076) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206729) (lf 1130485979371716622) (lf 15101206729) (lf 15101206729)) (node (lf 141303419347153) (lf 91268994875406) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 118209782210711) (lf 954862082686738484) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 1080973872335814686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054145634328) (lf 1130533258909286422) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 70926084087873) (lf 140748495257636) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 140749300564016) (lf 1204359)) (node (lf 84122707067016) (lf 12885426211) (lf 84122707067016) (lf 84122707067016)) (node (lf 855784546461073558) (lf 7822230229749414133804) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321693) (lf 13288824902) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370119) (lf 3277113) (lf 9076689887159191650340) (lf 110511187370119)) (node (lf 125906229502117) (lf 6715389541134645952528) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 13423247412) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 1130533260654116912) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938927759) (lf 3260783) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915728511117) (lf 8264925054926368129048) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035209) (lf 792718755695558664) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676909) (lf 1130538762775740532) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235091) (lf 10469531676) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607917) (lf 7896071240443822080028) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 1130534357884059662) (lf 14430134419) (lf 14430134419)) (node (lf 1675403390463279156) (lf 91269397528596) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 114362497499206) (lf 4630618117)) (node (lf 10478164998020038606868) (lf 14228414548) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516147) (lf 963880282963492908) (lf 516147) (lf 516147)) (node (lf 1827031) (lf 747687708499165220) (lf 1827031) (lf 1827031))) (node (node (lf 5033517067) (lf 3195205) (lf 9445669811227397324848) (lf 5033517067)) (node (lf 8486322024707295297670) (lf 900818891184701456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441922748) (lf 1080973873946427446) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986864231) (lf 138004682096696) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361898505) (lf 3359103) (lf 44531361898505) (lf 44531361898505)) (node (lf 34637770711055) (lf 8265006119719660945432) (lf 34637770711055) (lf 34637770711055)) (node (lf 15906414733) (lf 1153006725885853704) (lf 15906414733) (lf 15906414733)) (node (lf 1974385) (lf 81373255860236) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957885309074) (lf 783720904101576748) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282388627) (lf 6715389548831227346974) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 1130511268542185492) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880247) (lf 10066788374) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1543577607) (lf 3473695) (lf 130857722298476) (lf 1543577607)) (node (lf 86441664369572064459407374) (lf 5829855753602429288464) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1400987) (lf 900819992709611566) (lf 1400987) (lf 1400987)) (node (lf 827427) (lf 1130538757407031332) (lf 827427) (lf 827427))) (node (node (lf 9731940491) (lf 3293521) (lf 9731940491) (lf 9731940491)) (node (lf 127555161325704) (lf 1080973871396290576) (lf 127555161325704) (lf 127555161325704)) (node (lf 14295834821) (lf 116561118134336) (lf 14295834821) (lf 14295834821)) (node (lf 9076870068535266164902) (lf 1130538759554515012) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114910844559497) (lf 109962102702096) (lf 114910844559497) (lf 114910844559497)) (node (lf 8781505959783715651750) (lf 6420178592157042720796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122059750949006) (lf 1130512367516958732) (lf 122059750949006) (lf 122059750949006)) (node (lf 132507192107241) (lf 6125057699778824273932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118207768879251) (lf 109962840268846) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025196665124454420) (lf 8855247890182446678046) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068487) (lf 792718756635082774) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 7674737329858134196246) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11208417415) (lf 3375405) (lf 792723698129174564) (lf 11208417415)) (node (lf 1351717) (lf 900805697044971536) (lf 1351717) (lf 1351717)) (node (lf 12684992669) (lf 116559910174766) (lf 12684992669) (lf 12684992669)) (node (lf 1925315) (lf 1130534359494672422) (lf 1925315) (lf 1925315))) (node (node (lf 17043571204107) (lf 3490145) (lf 17043571204107) (lf 17043571204107)) (node (lf 24741897609229) (lf 8264852997332330070040) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512007) (lf 131955623329876) (lf 13490512007) (lf 13490512007)) (node (lf 16175145161) (lf 1130531063778312272) (lf 16175145161) (lf 16175145161))) (node (node (lf 7748434236364146507923) (lf 774708756306296856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914795126800) (lf 94568469331996) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101206673) (lf 1130493675953225742) (lf 15101206673) (lf 15101206673)) (node (lf 141303419314353) (lf 108861181181966) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7896026205551489900690) (lf 13087703092) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772796951) (lf 8265105202209998159902) (lf 31339772796951) (lf 31339772796951)) (node (lf 761939) (lf 1107970730551590934) (lf 761939) (lf 761939)) (node (lf 141303419248833) (lf 108862791794726) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 286727) (lf 3219847) (lf 134151559610406) (lf 286727)) (node (lf 13745439023113) (lf 1080963973643788342) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424767508503) (lf 131951999451166) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810643) (lf 11141341222) (lf 1810643) (lf 1810643))) (node (node (lf 13745036271623) (lf 3408175) (lf 1071946878650089508) (lf 13745036271623)) (node (lf 10773348927599370608674) (lf 6346391609265000529936) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592287) (lf 123156980039726) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 1153012774474874918) (lf 1876069) (lf 1876069))) (node (node (lf 25840603750411) (lf 3309923) (lf 25840603750411) (lf 25840603750411)) (node (lf 59927477723173) (lf 7084324427007554584600) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503777927) (lf 698136016694919176) (lf 15503777927) (lf 15503777927)) (node (lf 15906726059) (lf 1130538760359821392) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004497941) (lf 963853888912908312) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849709) (lf 95667980976156) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101206673) (lf 137998239203342) (lf 15101206673) (lf 15101206673)) (node (lf 9445818464107209818288) (lf 134149948997646) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1597579) (lf 3326217) (lf 15838576696) (lf 1597579)) (node (lf 1269787) (lf 117661167542358) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 7822239236948668891180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 15838961772) (lf 14832803997) (lf 14832803997))) (node (node (lf 10268778629) (lf 3506491) (lf 1153012772662345766) (lf 10268778629)) (node (lf 10846928735012479320070) (lf 8855211853688846254096) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 70922862534705) (lf 8855401024664405458996) (lf 70922862534705) (lf 70922862534705)) (node (lf 15906676933) (lf 1107982275759226928) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222795) (lf 3195253) (lf 11745222795) (lf 11745222795)) (node (lf 8707655931444491223180) (lf 7896017195049270280216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476249747592) (lf 891797947497889800) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449960495) (lf 7305586267904576503816) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516339658901) (lf 864780749256523806) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607889) (lf 1080973872201596956) (lf 132504104607889) (lf 132504104607889)) (node (lf 5704818709) (lf 10403086356) (lf 5704818709) (lf 5704818709)) (node (lf 16443547829) (lf 127553281785876) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000343173) (lf 3277079) (lf 140750776959046) (lf 10000343173)) (node (lf 846763051944411276) (lf 14362632278) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548467) (lf 116559775957036) (lf 1548467) (lf 1548467)) (node (lf 12987084341976450695248) (lf 137999715598372) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 1155085) (lf 3211591) (lf 1153030364848504888) (lf 1155085)) (node (lf 15637815463) (lf 7822239221555506102288) (lf 15637815463) (lf 15637815463)) (node (lf 581699) (lf 8855401025763917086774) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1130512371275055172) (lf 6912794663) (lf 6912794663))) (node (node (lf 44533509398537) (lf 3506559) (lf 44533509398537) (lf 44533509398537)) (node (lf 91277957943850287122169870) (lf 1008916277895102488) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 129757137731724) (lf 10403020812) (lf 129757137731724) (lf 129757137731724)) (node (lf 62129856913489) (lf 91268860657676) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 17044108140551) (lf 109964250415148) (lf 17044108140551) (lf 17044108140551)) (node (lf 31339638579237) (lf 8855211861385427648542) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839151175) (lf 1044920335634071572) (lf 5839151175) (lf 5839151175)) (node (lf 17249001717) (lf 738672806019235862) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 4764852231) (lf 3227941) (lf 135256305746036) (lf 4764852231)) (node (lf 999903581552459918) (lf 900803498021683216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575925) (lf 7822284274044454305838) (lf 4362575925) (lf 4362575925)) (node (lf 942147) (lf 137999849816102) (lf 942147) (lf 942147))) (node (node (lf 95117487743109) (lf 3211609) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154468875) (lf 8855446040869469945872) (lf 3154468875) (lf 3154468875)) (node (lf 14295801989) (lf 123158187999296) (lf 14295801989) (lf 14295801989)) (node (lf 197919140266084) (lf 1130531063107223622) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 936845489248256136) (lf 1080953530431176720) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1450033) (lf 8264852999531353325596) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 1130533258238197772) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 8707601870102859120652) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118207768879239) (lf 11677491246) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702859460773) (lf 100066161770526) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108003719927611542) (lf 1130511268676403222) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1720445434319323198) (lf 108862657576996) (lf 1720445434319323198) (lf 1720445434319323198))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 107763951239216) (lf 77978150488493595035746308)) (node (lf 3825410071) (lf 109964049014848) (lf 3825410071) (lf 3825410071)) (node (lf 65424633159703) (lf 7822203208151649861676) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 16845766704) (lf 2056415) (lf 2056415))) (node (node (lf 1188963496369373188) (lf 3244337) (lf 7305793448880598712356) (lf 1188963496369373188)) (node (lf 12148121765) (lf 7084261372214724771856) (lf 12148121765) (lf 12148121765)) (node (lf 516151) (lf 7822284277342989189172) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 891809493645049904) (lf 7047258149) (lf 7047258149))) (node (node (lf 9961448974183116652550) (lf 3260777) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 90673421184014633310388236) (lf 8855211858086892765208) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 110514274869385) (lf 1130485978969063432) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429734148749317144620) (lf 1130537662458789992) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 46731190509573) (lf 13087473688) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751783057) (lf 8264952078723155656732) (lf 106114751783057) (lf 106114751783057)) (node (lf 132506252353681) (lf 1130512367651176462) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577896691) (lf 738668407972724750) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1089541) (lf 3162383) (lf 17180917816) (lf 1089541)) (node (lf 1286299) (lf 1638467) (lf 1286299) (lf 1286299)) (node (lf 35737953542169) (lf 900825490133614636) (lf 35737953542169) (lf 35737953542169)) (node (lf 794719) (lf 16375832692) (lf 794719) (lf 794719))) (node (node (lf 110511187435657) (lf 3408193) (lf 1098975073886732336) (lf 110511187435657)) (node (lf 12282355879) (lf 900815592649768976) (lf 12282355879) (lf 12282355879)) (node (lf 11806492703664705601584) (lf 131953475846196) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15369543845) (lf 138001863180344) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745353871) (lf 3277175) (lf 11745353871) (lf 11745353871)) (node (lf 1433647) (lf 7896026202248525037592) (lf 1433647) (lf 1433647)) (node (lf 15906513093) (lf 1130531058946473992) (lf 15906513093) (lf 15906513093)) (node (lf 132507192090799) (lf 114358336749576) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136316053) (lf 963859941058854942) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187603) (lf 116558702215196) (lf 3557187603) (lf 3557187603)) (node (lf 134704470319301) (lf 747682760227078164) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 6125057704176870785044) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 135253889826896) (lf 11074117765)) (node (lf 8117414155484147122316) (lf 15033720928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564851) (lf 8855446056262632734764) (lf 1564851) (lf 1564851)) (node (lf 140752589668572) (lf 1130512369127571492) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 24740957888517) (lf 3342663) (lf 8707908152260916215888) (lf 24740957888517)) (node (lf 15637717129) (lf 100065222246416) (lf 15637717129) (lf 15637717129)) (node (lf 1630403) (lf 131953610063926) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1130531062973005892) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389090457605734408) (lf 878285499884830736) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 131403519221927) (lf 116558433779736) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027382927) (lf 1130494775330652172) (lf 14027382927) (lf 14027382927)) (node (lf 62129722695761) (lf 108861046964236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 30238650327059) (lf 11543273516) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339638464533) (lf 8264925058224903012382) (lf 31339638464533) (lf 31339638464533)) (node (lf 7986667543) (lf 1130537656821645332) (lf 7986667543) (lf 7986667543)) (node (lf 140753999134952) (lf 8707601875600417259542) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 7231871364596804927524) (lf 9597689991)) (node (lf 319523) (lf 83572547584016) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 105564793733166) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 1130512369261789222) (lf 1876163) (lf 1876163))) (node (node (lf 11611021453) (lf 3359067) (lf 11611021453) (lf 11611021453)) (node (lf 15772000427) (lf 6715317487938654404632) (lf 15772000427) (lf 15772000427)) (node (lf 1468229559387742274) (lf 14362935382) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 132506789404873) (lf 1098987171132375110) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3422724115) (lf 10939924496) (lf 3422724115) (lf 3422724115)) (node (lf 35737416622097) (lf 6715389547731715719196) (lf 35737416622097) (lf 35737416622097)) (node (lf 1843409) (lf 1130538755796418572) (lf 1843409) (lf 1843409)) (node (lf 141303419347177) (lf 1152998479011184652) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118209782145171) (lf 109963242799139) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098981675319574692) (lf 8855301933377975222302) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839167513) (lf 1130517865746268182) (lf 5839167513) (lf 5839167513)) (node (lf 8657969249) (lf 130852890460196) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 130853695766576) (lf 1335429)) (node (lf 3825410057) (lf 963875879145463872) (lf 3825410057) (lf 3825410057)) (node (lf 93696104730988573316399126) (lf 95669054717996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126021967398977690) (lf 13154607172) (lf 1126021967398977690) (lf 1126021967398977690))) (node (node (lf 9731907719) (lf 3424567) (lf 8560181053094384680996) (lf 9731907719)) (node (lf 15369412773) (lf 86871082516496) (lf 15369412773) (lf 15369412773)) (node (lf 12953575607) (lf 954873084245606452) (lf 12953575607) (lf 12953575607)) (node (lf 7852564549) (lf 1044931880975925296) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365063) (lf 3162479) (lf 87420906365063) (lf 87420906365063)) (node (lf 130303739125925) (lf 900815593186639896) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035269) (lf 1130493675550572552) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175177957) (lf 1099009161364930670) (lf 16175177957) (lf 16175177957))) (node (node (lf 83418980840614172431630340) (lf 954870333855924252) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879686289) (lf 100066027552796) (lf 11879686289) (lf 11879686289)) (node (lf 16309199059) (lf 1062934733740933134) (lf 16309199059) (lf 16309199059)) (node (lf 16309182643) (lf 82473304375316) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4630585349) (lf 3326223) (lf 129755526299716) (lf 4630585349)) (node (lf 1286173) (lf 1008922877850550356) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 8855301941074556616748) (lf 516157) (lf 516157)) (node (lf 778271) (lf 16846340214) (lf 778271) (lf 778271))) (node (node (lf 1138699) (lf 3522881) (lf 8560226095687728234544) (lf 1138699)) (node (lf 15503646887) (lf 95667175669776) (lf 15503646887) (lf 15503646887)) (node (lf 141300197728433) (lf 8855301946572114755638) (lf 141300197728433) (lf 141300197728433)) (node (lf 7986815079) (lf 138002668585016) (lf 7986815079) (lf 7986815079))) (node (node (lf 26939175854093) (lf 3187075) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026184060943) (lf 900825488791437336) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906513037) (lf 1098963530357309448) (lf 15906513037) (lf 15906513037)) (node (lf 16040943791) (lf 7305658325498614562824) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136283269) (lf 10940039198) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 131951865233436) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 85222083723284) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 90170020102166) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 134155988795496) (lf 13221798021)) (node (lf 10551960982613777399830) (lf 16107044931) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 8264952088618760306734) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 1098968479434702884) (lf 843877) (lf 843877))) (node (node (lf 9887652997285959254020) (lf 3178833) (lf 8781713156148537688168) (lf 9887652997285959254020)) (node (lf 1044931881714614408) (lf 8855301925681393827856) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1459212463387459588) (lf 7896161332227578953792) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16577781959) (lf 1098986071620747332) (lf 16577781959) (lf 16577781959))) (node (node (lf 97316511015049) (lf 819734301515366416) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015105872015) (lf 8855446045267516456984) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040648847) (lf 882790748511567884) (lf 16040648847) (lf 16040648847)) (node (lf 62129454063665) (lf 134149814779916) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517546408279848181766) (lf 864786790463569966) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93089501971846011145191444) (lf 900818892124225566) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116164807) (lf 1130493676490096662) (lf 135804116164807) (lf 135804116164807)) (node (lf 17181884648) (lf 9445471638550141501462) (lf 17181884648) (lf 17181884648)))) (node (node (node (lf 10134610055) (lf 3309863) (lf 9002758795676143108132) (lf 10134610055)) (node (lf 1368227) (lf 6641530507245635469328) (lf 1368227) (lf 1368227)) (node (lf 12953559197) (lf 7896161322331974303790) (lf 12953559197) (lf 12953559197)) (node (lf 1892547) (lf 1130531060959739942) (lf 1892547) (lf 1892547))) (node (node (lf 11611119757) (lf 3318163) (lf 11611119757) (lf 11611119757)) (node (lf 1417261) (lf 8855139800492854706200) (lf 1417261) (lf 1417261)) (node (lf 12027736550504384708614) (lf 117661971955796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908965) (lf 1153030364848504859) (lf 1908965) (lf 1908965))) (node (node (lf 14161191059) (lf 734173610880778264) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 7895981168451274506268) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948553) (lf 10403037198) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347121) (lf 96766553096206) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 118209782145159) (lf 963869282075574307) (lf 118209782145159) (lf 118209782145159)) (node (lf 1098981675319459988) (lf 13423067166) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 189121772027928) (lf 1071941933532561430) (lf 189121772027928) (lf 189121772027928)) (node (lf 17248952545) (lf 96768163708966) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 13153894456) (lf 1335431)) (node (lf 10268885140) (lf 12886237248) (lf 10268885140) (lf 10268885140)) (node (lf 1107989974220161190) (lf 7896017206044386557996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241820701) (lf 16845946950) (lf 6241820701) (lf 6241820701))) (node (node (lf 13490004103) (lf 3359035) (lf 9445624768634053771300) (lf 13490004103)) (node (lf 125905692565637) (lf 7084324422609508073488) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292319) (lf 7896161325630509187124) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 1071953478740197424) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671497359) (lf 3285391) (lf 10671497359) (lf 10671497359)) (node (lf 130304812884133) (lf 8855220865286147522584) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249747652) (lf 85221278416904) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1080994218402152620) (lf 76974940848136) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516339626131) (lf 13087506460) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030833297) (lf 8265006121918684200988) (lf 132503030833297) (lf 132503030833297)) (node (lf 16309182611) (lf 1098963530759962638) (lf 16309182611) (lf 16309182611)) (node (lf 13724904574675183108148) (lf 96766955749396) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 2483200005) (lf 3490067) (lf 127556637229126) (lf 2483200005)) (node (lf 10478164998020038606860) (lf 14227767363) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516139) (lf 1080973873275338796) (lf 516139) (lf 516139)) (node (lf 14967038111) (lf 1130494776941264932) (lf 14967038111) (lf 14967038111))) (node (node (lf 9597722763) (lf 3227973) (lf 8707908134668730171440) (lf 9597722763)) (node (lf 11879637157) (lf 7822230214356251344912) (lf 11879637157) (lf 11879637157)) (node (lf 1153027620231151792) (lf 13423263798) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449927751) (lf 138005084799032) (lf 7449927751) (lf 7449927751))) (node (node (lf 44533509398543) (lf 3383707) (lf 44533509398543) (lf 44533509398543)) (node (lf 61026049777679) (lf 8855301930079440338968) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906611341) (lf 698136016963354636) (lf 15906611341) (lf 15906611341)) (node (lf 62129856946281) (lf 6051198665889813790732) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230218758660702340) (lf 878297596391964716) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16308953267) (lf 7084324430306089467934) (lf 16308953267) (lf 16308953267)) (node (lf 1098995421161226388) (lf 891797948303196180) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781975) (lf 108861718052886) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 135255768875116) (lf 2617319431)) (node (lf 122606218043535) (lf 6346364587667236257808) (lf 122606218043535) (lf 122606218043535)) (node (lf 2056363) (lf 7896026214343152943150) (lf 2056363) (lf 2056363)) (node (lf 876647) (lf 1153011674963247140) (lf 876647) (lf 876647))) (node (node (lf 95118293049483) (lf 3424597) (lf 95118293049483) (lf 95118293049483)) (node (lf 1400875) (lf 13422952464) (lf 1400875) (lf 1400875)) (node (lf 15369576645) (lf 8265105220901695832128) (lf 15369576645) (lf 15369576645)) (node (lf 1908841) (lf 1153029267149291588) (lf 1908841) (lf 1908841))) (node (node (lf 792713258540826760) (lf 109964250185744) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8781442908838841073806) (lf 7084261378811794538524) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130855843971214) (lf 936833944040112140) (lf 130855843971214) (lf 130855843971214)) (node (lf 141303419363565) (lf 738667308461096972) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87421443301511) (lf 963865988708352046) (lf 87421443301511) (lf 87421443301511)) (node (lf 99517816152213) (lf 98966650126366) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 1130500273559961622) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658018415) (lf 91270471270436) (lf 8658018415) (lf 8658018415)))) (node (node (node (lf 13355901063) (lf 3391789) (lf 882795691481956388) (lf 13355901063)) (node (lf 29140078338053) (lf 7822122127965194256400) (lf 29140078338053) (lf 29140078338053)) (node (lf 864795044384964764) (lf 8265105211006091182126) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1925283) (lf 1098969578946330662) (lf 1925283) (lf 1925283))) (node (node (lf 25839664226315) (lf 3514795) (lf 25839664226315) (lf 25839664226315)) (node (lf 59926403964965) (lf 86871619387416) (lf 59926403964965) (lf 59926403964965)) (node (lf 127008023060679) (lf 123159664394326) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908937) (lf 1130533262801600592) (lf 1908937) (lf 1908937))) (node (node (lf 1220629) (lf 864774695835664408) (lf 1220629) (lf 1220629)) (node (lf 11216124835161333661712) (lf 7084333436405832597532) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16174948497) (lf 747682759824424974) (lf 16174948497) (lf 16174948497)) (node (lf 141303419117745) (lf 114358739402766) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7896026202252887867526) (lf 864791188510081078) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424767508531) (lf 8855401012569777553438) (lf 65424767508531) (lf 65424767508531)) (node (lf 761883) (lf 1130538756467507222) (lf 761883) (lf 761883)) (node (lf 141303352131776) (lf 114360350015526) (lf 141303352131776) (lf 141303352131776)))))))
set_option maxRecDepth 524288 in
private def p40170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x462a790c145028e3c828e2c08d10cb21948e1c939103d223e496888ea3831b948dfc2ab237b443448448dd91ee23728ddc4c709e646e604691b7918a24dc40e51b59d7e0f3c6e748df926a237a8d9c04b09d546c634287db0f26185a8d7c485095546b623584ac89b3131426c51ab898e13ba8d4c9371189469e3058542a34b09b414451a380de01d42ae519b8fb6466a8d0c4c50d1a13628cfc82b10cd0c5618a8462a33b18e4326519b8f22185a8ccc3cf0d1e00fc14551978d1a1b9a8cac43110de24dc44c518b85d6030c098515da2ba051409b8f7ea2bb3cec09f8f50a2b705cc0dd515383c618fc1345113893e444a820c62509ba150a808c22b091a072412b4fc18df216043c54fb98c8e12bc47e88ff1169099611882649ee30bac1c183608987339c3f88d0283870e443c141bd837a00540e144c1898611142604d798b3a153c2f14807903e201600788071009227632387e90a9743d447c434d870644ea043c7490d6a1ba2003c05d00be018402d8133010e050c0a08fb90a9640f47be8fbf20223ff41a6889d0d66001a406c68f0511001e163903f000e000415f8fe720421a3c406489d80b20b1c81f8277000e000415e9021057e106c7f390450d1e1adc406c6e71216243c403880d10ca2274144843305ee0c2425290410ef20ea22a5c14300ba016c2a58fc10a9e3dc22a5c14300c2016c2a58d791efe45748264d798a96016c2a7854d1f09152e7dc81410286021c099805f00b6016400380010a96404c7bf8fff069a0b1c8ac904908360afc35a90231fd21a3c373890b121e201c4068865113a0a2421982f7061212941d4904b0c931ddc3eb454b80be016c8ad854b23160b1c2a78f808a97456c7dc808700be016c8cb918b0d6a1b7c26780590db6456420d854f1af235dc7bc8f8922a614242a585c50bb2185c8ca84330fae12943bf8648a32f456c7dc808700be016c8c5834d1aee35e436d86b50dbe133c02c8f7922a614242a585c50bbe176430b8f89232a10cc252838d0fae192632487fea2a7142c8a98f7a8b6716bc2d986168e8b1ad43a286e886ab030c1aa8130a32b226444e8803101a24ac48787b90cb61b9a8bdc009000245ea8c9c3bf08c546463128546a31f1ea43ea518d899e14443668508a08745fc44d5031926e2422474c80d11d217da807c91f11393ee60a0805d00be016c02c83f92062403c7b88fb91f760d348ac503187f205040a1805f00c2016c02c8007000240f47be90111ffa0d3413b82bd0d661b5436782bf208640fc7f3868f22a61b9c818890b100e219414483090a5e4102807c14300be016c8078fff2317153c7ba500f87f205040a1805b00b245648079013069a3dfa807c05907f2456436d84cf0282017c02d918b201e142c284863d0bb2153c6bc8d770a5a185a8c5c3f900b2456402d915b069e0d341638f8522a63e028adc1410286018402d915aa313133413a80570059461e2ca8616a30b189430b5181a3021b9a48bc937122d460e6ce8d9b0c2d46068bf890a918323dc460517f927221928bec5a7168521b602983eb037d204e409886c818b08d4062517b8d1a1b9c8a184daa2f3243c8bbc91f11d145d63f78c52a2e70a4401651658a9e15341b0481b90c2191c40d890090af459442b51718e420d82807cf7b201e0d347fd5031a06245647fd516f84ee0af28b6c17303f145ae175838106c145a60978360a2cf11f41255165927e23e28b1c1b3034200b28b0c19d035a00b2125c6270495457e31285baa2bb15442ab903ca2b7404c7bb854f2021099e3208231025e099a8a6c22f2299456613b86db0579455e23a84bca2ab22fc415c92d1055454e35a91449087247c4214915925a24528a8cd030e3631428a7c9391179238649f88e091c7213447d487f927621fa40ac81511c5453631484770499452e46088f710d5452637f8528a1d318a48745147912624d442751458012000434684d90dce450e45e8939121545061bd8371155d44fe244849318c944f6382871e92470e2425c475b92461d6a49ec2eb06b9248e49e893f12452f8624a8be0a27711d425c4427884e115c1b2513981e6093289bc27904f6118a88ec2eb06512b7688e8add06ea30fa89ac44906b9445e2419116902f205c41e814aa26722bc426c93b109944c623c82eb07020a3c8978537064944be1478479064544b62348c40a25705ec1325129915e224649d889092bf257c4ae802ca24f03d414d832aa24b0dec2575123876e447a890c46b1751447e175847908c544761bb837b1541446e23d81a709654466126824908f606fa88bc3ad082944560d78224a22708c40f08264a2231aac275510f90c6443649b886ea21743ac25848b7903622da481c803120619a2884c7e9220f2514444c9251111221649f8884a20b05cc01651038462099a880c5950b7943fe14a82d8a1fb08ac1bd8487095e096487dc8ad21f324fc42b50f7928e217e47f885ea1eb24fc49e50f38972111c20f50f188e612e2877c479064943b625790eb927a24fc45650e9845e03dc23e824ca1cf1214235822906d212bc06688b5047e206640c8852a1cb08a4066823f0296438e426893b1075092e11781a9049512ce117824a896312cc21b84b0a1c308a430e846b0479437e1158631090e095a86ec0b30449436e216848309614366384845d0c2d) (ReplayFast.packedGroup 6 0x23cc30148a591e2180a295c8d50a55228e469852a914323442954443914e110a43dc8a3088520fe45284429017228422142e990f60ba20b8c83f02e1003e405800e9013202400748019002003a407c80f001d2046408800ea4ff08bc93f526b80ce49aa968c6230c7549660369258884b133c21242bd84ee0af2906c2752419478e3ed91e285131a5414451d580da47528a9c23122a50d3624c834c86ab01e41aa417d846605f23ccc7db0f310bd613c82f4848f08bc1234249845e0922127c22f049d0a8e13a82a28e131f743844509899e14221e1c27b0785168626885a084c708c41314269846209a2130c23104c14a2e36b928aa2b302048ac524188ae114420f44ef8d72131c92084eea59f076401652cd8dbe1f52196c78f0f890ab635d826f25620ab2193c32708920cb2965c7c30fa94b2635585b30bd14b1e39a8784a53f4a7c39552c58172043a961c7350f114b060209238a57f06e401180f8a57b04840b252bb8d6e4ac491b51238096147a818c6050ab913d635c84f520624842462c49d2245214e429844311fe229a43cc3c5037d21be455887889eb09bc263886f118a0ab427a83f90b8a07fa419c92d106604328dfc26f010e0cd48df51c184de0cd43a491c0a573129421a52b78d7247d295ac041232e450c91c489d8c5e2272499c7b9109324cc42452b381264ac68de86e6a3ef1a3435c91f6a55f18f42f252ad8c82156a909c629242548e6262868d24714aae13b82d8a55347f494e5299a26612a22dac4c7253116c62da85b089b7131426d52a784de0ab293cc26f0d7649e292ac26f24d60cfc92a52a58d724762951c135011947ae03e8277083647aa950c6b909e54a7e32c86e4a53b00cc109808ea537049c01652998b9a13d291fc26f247d4a5e35d9256a52b1a3435a87490dc94a4e34592109227244c41351fda3fa209a948c7510dc94a3e8e1808e8bbb05b410481d48baf17742eb528d8aaa185a945c4cf00fe177c28452898c4a16f2005c00b021d199639586650f714a1e2029195012520be49b882e923724b448d5285860a035244fc93f113e110a941c6f70d09495e1379256a48f17349235251904e22ac46784f1898e13c2923c4c70d8e491c498c40324b122f62628215117923ae1fc88e780da494492c45c38f86108a2dfc5bf0c0e170a45ec5a7008217dc47388eb127223dc45e893109b6196c3dc527780da49da928d25110f113ae26684eaa48f491c27a5281821e48ac464527f8c4e09228efc8bd127201b48ef527d892e107422384b8908b24dc422527b880e1ee232ec65d0cae49e620182aca4ef493c9238092a4eb0184929d253011d024e1378092a4e719dc938c679005949be263840f0ba64964923d247119949b629d86168baf175c30b526b8d7e13ca934c1e90445499e030924ea4cb195c8dd4933915624ca482c939120a19a2495c9371255477e46391d48d8b09bc02f80938d8a477a048c0910002024a931c4c5006e136a930c6c72375497e4268858a4bb0bcc23151c3a38622f292dc0372365496613786c70559472e137820b0806472c048525786660aaa92ac8cd248e0aaa929c82724a322ac46791d4a49f131c36185cb09e9493648886e6a497244c43c52238d76100c91191bd248949268a788c6a48f23dc43b5243919a490c3704803900622ea33dc67b0e75491634486e6a4834904373524391ee2442920d1a9121148fe19a82aaa367131434b85a509b517a6267850f2365179e2f3860d0bd148f62ca85e4a4771e3c3558684a473169c26d5111899a4442001c05d03aa000c0475237881e488a489c8ab12261b8a91ac8471195174e36185d309e948ce90880611222023c412c8f71049109636b80750a11108e211844f084946661369198a44709bc911523183fe07f400a811f016948be1378405055a46f4374522d90e648ae4968832a453005400881f8a44f00440fd522584de0aac8e4808ea4471aec03482ac908f247c42352218afa46721fbc295036e0fce1fb844707e5487e115862f092a1f9c87b8256a43b18f427c85e0a437078c31f85e48ca315ec31c8650a4333254100c46708d230920fec201003a07f290bd0691fea0f547d64f97a42e3e841078f96a42f08541048fbca42b05cc0dc458b8b161fdc32952138046038488c4881924a2202908c6b90dcd483e1708346a41b1abc15145b18b62185a905c7050e75482605f80f8a40f049401642bd893e128415e5205899a1abc151819f01c200b2901c49d08394806341802ca3ff05cc0fd466d8cd619b439d5109a2120d1a8fec8ab122547ee353913ca3f31aec03691f78dce47d64018908851309b401d8309051147ce0b981bea3e306d41f851ef817e04c285dc63d0c2d42e689b84630f2a0f0a85bd0b921761cfc85b512b846244ac30b51ed84ee47ae36c82bc9ee312647b851e98c0a156a32ac3950981194e32a86050ca522a64a48443117222a28f3c63f0bc1479620a89439286225e49a889684cf1284133424d845e093231dc63b0c99478e2cb8798924f24e449351e184f20bb401651bb80c246ea8efc4050559477624c84b8a3b7046c0b351d9903a200e40188c509e5475e00f8684a3ab1b1c279c4c709e5474e1a8873aa3a3131c03684f49253247c49451cf876e118a8e6c2770daa1a128e5c2ad2393443440e51c780de)) (q (ReplayFast.packedGroup 6 0x3f147e386bb048a3f2c8ea91a912120c7419691971f910cb6922853d1f9d0c767e591d52352242447392e51f9a3d0c09c92930ad63f4c3e38fd6848b3f347e286bb00ca37546eb80b3016202ac28786eb1f921b5c90292b5232e0fe47cc890b229e3f4497f85531e8605d60ba831d048a185a18ec7930f8909161228625037505d6011817702ea185c12280f90c4a0c740de832d07dd05ae21284c50a3e13140b584250166252c84b907311ce0fe40fe86410ab9252e7f4894b210241b435c91d52352242429e8a6b2109252e4a5907100ce1ae427991a91212491429e907492974bf44a54a6b8d121d3c372491f8a7a247a4a5cfe90a7a247c2028fe723aa46a448486e9248a4a4c3aa90a321421f1c852491f80ca0ab4953868910ee426446691d4898b109404f80b30a1e1312419d0830d763ec2262cfeb098a3f7a401d1770bf1131635d80651fca481495a83f903fe05cc7cd416b884a027c0598fe9168e247c4a5816b14d61314838880320dd1316137922b106613148474a6b9ec63d747b0894da3aa237634691a912124842419c0b900ca4bf4915908f007a3ed20b5c0b3123e027c05880ab02d608544198f631eba3cfc0b988dd11cd20ce09c80b9129a41c47d780670d7213cc8ff88c904a220ca4a6d22b1fcd252e840906d24563d7a48fd09720e648ac7b2416b82d63d8c7ae806724ee1ae48ea891f11ce3db48d48f6907f21b4448481ff252649140148f6b1ece1c14479416b82722534535894b1f66019497e922b02d605cc0ff83f9055a4a9c34588752136403c2db887908613ece83880670b961ae4279856b20f246a483d89090f8e4a4c83b416b8172019497e922b1f6600e496c83f9080a07fc84e816b101e244437486e70eaa1a2c84f87c721354b6601c92fd00ca02e409c92a710e220140b581fb04a24b62915c065017204e48ea88e711920fe491581fd04a204325a3c425013e02cc0588fe90a1e2d1a902c68d05593ed697f88bb221a2004953816b11bb0fe40ff456b8eaa19142b588dd0dd12d1e5a392911f3608547f14b47a5be48144a5894d02d605cc0bd8fe5168e3ebc79f8fb500ca02e401e92e0968f3f942d3915f14d1109621282c9084a01cc89c82c5168d4c0e0d1817ca6031a2c3734b47968e3fa297fc03d23414bee3ab86e8a4771a5c26d4425884a4ba491d4425884a3dca5a2c909221a4a9a212c425168a4bea912c68d1261109603a92d3084a48947f44fd19f9a3f147e88065067e1d1c1558873221a246c484929ea5df4bbc08752fd8d761b1c84b522d866648b297dcfe71f6e3f8c47f8fdea5f311dc25952f7893e0982912d2251fc53ec683f8fb1256a420a97ac3b902f94bce3148248a5c34b848d052f18cae1362977d22b10113f56312854290071ae4033803d10064682375cfcd1f8e3f247ea8fc50d1a019449246e98dd6195c37452ed9f96425c84090712136018c201868b05594bae2db9110a5d301d488c4e4f9c9a393c30b4427893a109a973c64104c54b9620184051fa94b8e4078876a5c3200445d52df9ee604e47a24b4580e22d1400a80a724094b768a192d4a5b746f496a52d980ca04349158873254e496435d9096a52f019494b52d78d760aaa46ec8dd12214b5634686e4a5a71b4c2844b45968a3f8a959c2fb0792202a91dc2d1059248ea923c7d90f1e1f5a5a2c071168a0b44164911924773dcc7f38fdf1fc248c60339246a22f48ec8ea50e58d161baa5a3cf731fd63f9c7f080670d721d5c9184b4580e23fa495991171fd23dcc8728feb240a3f9c03386b902e613cc7cd91a9042a24245a28b472526172c3228ff11fe61f1c7fa5117a566081410c80ad1ee63fac7f38f9b00ce1ae495a84f31fca46a488b89090c8a4a4c3748ff51fe2159c56d85cb0f8e3fca959c0710a124a2c89c86d31ee648967f58fdf1fe648947f7529182e64812943c60d0ab949be06c802ca4ab1ff4260522d821e48b41555247a3aa1b1c199923b919e21bc155523189e646a448486e8a45f1fe4260522580ca1d1c49f520583f607fc8e0c49f237f190488151398db6142288cc6cd0a11445e35c84f3119646a48bb89090bf248442d1868709d5439631c855ca1b301dc918493f8d7648ba49dc05f244924e613a9204926f08bc88c493588e24392498c6bb238124be3449290925b1aec8df49258d764aca48fc6bf24a9241e02f928691ff01b492348fd8fba436247bc05b252d23d602f92568cbb01a432e48f3899a48ea478c06d24dd174e26385d291df01b4498480d84da203211ec2290479094e115825284b308ac12c48db8c5244e2143c26d050d0a36136828c850b09b4142428b84da0a2a11fc229047d09061148240847308a411c423b845208ea26ac4c509a9135e26284d6917310a488b425d8456097212bc22b04ad09561158254854f09bc15342ab84de0aaa154c26f055113de26384f690c322e4430485591722152453c8ff114d05c647f8170915723fc47e48119156204241bc8ab106d209e4558826901f23dc40748cd91ee233241ac8f7106920b647b882c907b249441e4893926a224a452c93b1149202e49d880a91a324fc4684895927e225246ac91f125d228e49688a291a724b446d48a192722282174c93905d120a649c8828900324dc4004669920e19a2301c8f50c0523464778602914f) (q (ReplayFast.packedGroup 6 0x15729e1d28b2272107a9e0c725277f125431b87e8a77b12641c784b8a777069c12353a789324e9a33dc6750cf548863119220a7730be41eb494392861faa9dbd0f704b945c607d9170a76b222c1a353b3893212f2445c85f11154ec6157835ca75f11dc25e53ad874613029d5c0ed22994ea624c8391097d4e9e1c790f0a74b0b841b68310a6eb188c9ba53a38afe059a9d0c44105f20f629cfc57f0e6a04842b0539d8df60b729cdc0ad04494e6638c87130d094e5e24487e6a72b1fdc9c9c57b0ca54e4624b84b8a717039c9c5538f851e0fb29c6c7250fd14e2e06d802ca71304540625387872e0a3c1695385876e0fc29c1c6a709d54e060e08224a6ff1ebc0e28422a6fb250c3f3458f8fee163a9bdc0ef02d14de60d785bca6ef225c42d53758c7215ec32653738b3205f22c7c58f0ca5193e311864ea6e3026c111536f851e0fba9a9c47507064d4a9b6c5950bc54dae1ce922ea6d306bc1f8475b8e4a1d6a9b3c09b05b94d9631187fb0c9f18e432746518c4619429b1c1211ee11d6e3ad87e88ca31ff4328536191120d0a9aac7b7075a4d529afc4950fce43dc12c535d830e08f21fac3f526b7115c19253598b2a16e29abc1b50965229e4538946a6ab22a43f55353893212fa9a8c7b70fcd4d3e1d6889ea69b0e84260534b823a0d829a4c0eb04994d1e24b90f0a68b07149a1c7af08413f66157835a9e6f125c25e4f27907a2172792cfd91e4e01b40358f249e4f3f6479b80691e4d3f6602e805f00c23f629a0c05f0d8e023c8db84f6a67f1a6c84852e98a2a4ba299ed0a307a2410a99dc05b0276022299cc211211e219404853378086428c8a591b2a20b01dc8825335828e0242999c6c705554cc6848814123894cbe32b82aaa65b20940484f6d80f23db2995c68f006a207c40e917f221a203414592d708da0b8441f5329806a05048e292eca64f085c992c08f000e024241fc6bb00be4b5c95383ad09160d1c444883ea6471aec3479094a64300dc10b928fa51e46ca91cc033253a470c91c523b8b5648ea98fc13323754c7601b9232a6371aec373531981720a9c19ec10b039e201219cc68f006a1aec02d881f103a45fc886880d051623dc96b92a7075a11b419c833d262f227c43e8310a62b15342a35313806641b2988c8ad095d4c3e1e78284a5031abc940530d81124c2e432828a90f31a6c43c53098c7e440a983c04d099a16dc01680e103814c162538434a5fb403c21852eb80624baa976c68f21214bae04692e5904a41d2970c6b9006a4b7e347924ca5bb00c48dd52db806e023a96cc73d0dd14aee34786b50e921b8484852a38062016c951528180ae13aa93cc0310d6a050c3a3924d92260232924c8252499490e19f92d6927324e407c4207840e023a196c6b5065948fe34d906ca45b0154975522b8d3242428ffc6c1247d455618080d4a14b1b0447a50a387a2428a84bc6c1006204d484b50a38d320a2a850c69b09b1427e35f8031028646ea84ec3b70841410e8218430a1371b0415550998d82017c09e9097867e02348e482aaa12b1d5c372509389e6492426c508780ca421a848c03b06024692847c04121170f3c145508980d2100c9535087817204dc9165079808641e414550859f92242a841c3b7093a1082840c6050bc941fe0ee817ca0f7495c8de91968dc345fc3705079a2fe242c90850778d1e13ba83ac9110dd141ce2ca90baa0e31654957506f80861a6c83683cf1186204c145506d8b4e136a7ebc24510c53f4e56d8a6703962a427e8c4750972114419448e98b6a173447488ca9f9f1aec7e6d1990d1e46027e5c63d0ac13f268bf828a9f8f100c9024fc5834e3ed623d8fb38c5212ca7d8c0430d1e3ebe3728f9b9216453c26c4f998d76465a43cc04309b60a2c2d188788ad71aec2b54f9380be4a7245ec5cd0d86101c45e4f918d8e01b419a911689af010426b4f8f8e361e127c6d1e90a853db61ac8f6b8daa45ba7b4c02d03d604c27b3d2dd25fd1e4e24f84208e0f1e4c8d545b580d616d20b5c16b1ee50bd638382f49ecb220441f4f6380ce49ac19b92809ec30edc1f64f5f85e61a127aec60d0ac13d0e3e3875f0d613cfe35a92b4965f450c37446e192161b82486c6110ab905ae0b5890d05923faa17ac0c105e924367f48b2f0eae04fc374890d1bab234c2b44b2f965e05aa5a3d1430dc12cbe1628fe094cb1ea42dc494b8d2602e401e830501aa455426c491f8b7206fa419c62925f1135e2d384d68f2745dc46546eb80d249e2212c68d257505ae21286ff02d60b522b5d2970eae4b6a262c31d0dd105ae0b58fea82eb190c3ff416b82d610940ba8f8d1f1e01a435d9279080621dc46682ad0d1a3e4428785b51f2505d60b584251fd205d47ef432d89e61d1c9214175865a131483f868d1c8e391435d8063016602c405586e7055a4aec485890907f2422c8a7910d23524bfc15591d51ebe0cfc840908710661b5c2a98174898b1aec03180b324f2100c8868909038a083c8cb84c50846424c2e78b2e898b1b9c374868b0d1a1d5484887c721290cb605980b10a1e0cb484088f123aa422c8d48909252642243e386e90eaa4232196c6bb00c6071493c840310ee4434466890923aa4bb4107891f0dd23d8c3aa8139213e29943e3842282d705ac7b9431d921209168d491d482d710947f4816b1f9a) (ReplayFast.packedGroup 6 0x28c2a23c3591c79511648892d89acb359496a5443828e05046af541f8282351a970c06125c14b0604680611c394aee308855a9ec701b44984d27817204dc7b140059c1a08cc11a92c1000a341469191891a2a4bb495d917f1a66242c11a82332312345434786e92422349a002ce171c1a0344119822f046a46240028d4b0d1e00d4a21890b122245fc412828b283e0f14102820d042635146a080552429510e11a82332312352c34786e9010e48443ab8d691ab615346af4005800a08d411991892882209448886e90eae14bc7f4544180624c9410b8e44a83f507ca204005828200c418092ed2652219c002882b01a951060489325028e357a960d2c11c1950d603084f6a583384c3468233045e4b0437392b5121624448a7917f104a510c6828d0b007a4cfc26d91b31a2a168c69b8053264f0fac0e052c18d6a1ae4960881f12164c9ca2186e91a4f349c3ab9440a5831aec35c8233046a453c8bf92c1286a1ba44888825288634146938d191a164cfc13b8d1500a6133c0165443806e085c0489325028e507c6af53279a6635a401b9326a86b1ae435a868d0eae50d46998d27288315346955435806e1362a16c70523993bce7798ef90f8e3bbaa10c27504ee0b52939c57902d1493626684cf0a494806346868f1d16015c7204e9b8d6e1b9a729c233046a1a049004dc780c2365e10b808e8e1f08cc11a927281a3365c0688e9b1aa250b43878e8a9a3b1cfc371494b90ca0222387c04b1a3a01546d9821300ae39040178181a8820a22068ce271b2e03443058e5281a303443878d97030250d4182802f285a50fc14488671056244c2a88d06922702e409b80d48303182c7298d0481a3351c3878d97005e0504a109435288603440c085511b25060603087510d121ae492640d180c2131c0a08305005e02e4489894b1d9a015c02a8e511b8e09b4144886310ce21ac400882b104a03440c08088929705044a549138ea21a2435c89132545510e017854d1dca510c40f944500aa36fc2a88d8d2676084475854458c161522a21c689046618443058615046a453c8bf82891c9e462426c8ec4a88321ac4129324a843182c2a394210d2a424443588250e1e365c017854d26624a8c03085511b1950e61e88c24a853129c61b54218466182c11a94212852021416951c389b2470c0465421a8821c3c0a083051b2e00bc16194211af602e4a1c9442a8430504a1088210aa2234c7f487530ad1510e0178217267550e6a1c881ea8830b0c722543fa87e015c0258d14a87f348c0248e48a87b153c780543990520352a15c2111c891c3ea15870f1c0550860a0802f0c22182c30a8217267602246bd80611c9e153c2a34d65a3fa0232387d421285638ac3808d650e861a543878288a843365ca158e2b1aca5082a19c05f23fd508638087431a961a5401791a50e1f219c48a870e9ca7012c2a44d97a856365a6b2ce53284235926cbd4331b2e112c22e83290466114c30582350a8e1524266802d04ee0d7498a9437137e394ca1c8d649ca70c041828e52a86f50dc19b83331cf550de308860b0c2a35fc19a9182a62b08d41189314a867365c225845d065208cc229860b046a08c474d8d511d3e390418485470a921334016827706ba39844df833f1b064c562b981309b2f112c22e83290466182c11a8d971d363544a158e410612151c2a484cd005a09dc730931505123a3c43186c700da44341558231134215442b98d83020a2542a15c2330c1608d4a144d978466182c11a8d97285346242a44d9788a6112c22e8329285650cc1ad8d970466182c11a9439286e50a2a1dce6906663622a1ccd4d1a7e352c1998303137d50de229844b08ba0ca4a15943306b6365c18289bf286a15cc2b8895106e62722a1ac60b0a8d50ce30594318aa2151aa17d1c90119509e24384ac9b2f112c22e8329046608d4a13802d1aca09d472983010c16151c2b9855112a204dc6cb53158c164c52a16c60b09a61522a13c60b284d50ae119860b046a09dca14c02d284f13342a454258d7246eaa11c6e1101926fe1198235137e26f401654218606352aa0fc08f2676018469f854f1ab550760e58254a8370abc16d5419835e0882a0bc6fb0442014c16e54158e221c5c342541389a2133c2f154118c7e1f0c0fa85e49163225c458540f84f209dc1ad540d8c4e02fc30b844d0499502e30e935ca81307b40f9802ca80f18bc114861d114950161f593e0a8070bc41b05401893e18fc0fa8264a7ff18749f653fd893e078413053fb8c7e078c13153f98c7e078c13253f7893e07c413053f5a7ea1502471c61d27da238c32344ff8dde13fc28f53f58d5648b4275831381e6093a187c31308760c3a9f5c38d27d54fce87a90f9092a4efc12c872101f6158a9f8c5950c7a13e490e85e3243f1ebc0e2921ea7df15c42b053ed88e2033411f53eb855e0d7a9f4c11b0a0a157a9f3c0c701f605929dbc495276d4e7605683a527394f960d383f2a73f18149cf53d988d20da49ec53e3815a0e940b453e18d5a0a8a9efc6fb0fad0d8e31e85050ac50d7e1b1845106bd4f7631e81dd0bc94f6e0d4927ea77711ec9dd53d985c20c429ebc0c702c14f561578422a7a706a42dd53d1a4820d729e7c1e704454f36311911aa72703b412447fd8ffa4e4a9e5c59d02f94f261d1922ea78f126449153c58a0a)))) (q (q (ReplayFast.packedGroup 6 0xa44387829304ea394c38a86850e36383422984b914520dec50949c781a2001441a8e0d0466114c11a8d4b04ea1aa402482c1054600b463290f114260dd44e34c65846608d44af845d08a605642c48d7706b643c4703833318c9352e706883501a214bc6a38d339c06385c691c0431a4534ae2538a128dc34bb434786e09a2b00b4685c4cf0ab920d6002883504ee352a4e2c4cf0ab5252e0f4837e918338e42538e12906b0014706845d0896114c11a82311a660c8c41a89c511820d740988133129626fe6958d46929734544df48c1906a252c46049c5906a252c70688c11c0e0cd471548c18aae387241ac44b08ba34cc19180051c1a03444e28835286e2c2469e83011b564bb443588c11a164bfca1d4d0b939a342a6d5cd93066639d269ece3d066635ea41ace211c1a27140a2845308ba0d6c2258d330646034411786111b5619c433f89bd13220c040648e3d1af601942b0810f106a21dc69e8e3d252e39426d5c0051a97182c68585429a2b028c54c4d0b846608d4266804b005927164a580050466182c11a8d5b099e2714016804b0a852716710845308ba0d6c7068d4d1a7e04fc199816512a5252e30884ed0aba252c276844b08ba34cc1918e21000a3834068860b1a164aec68a8543028a08cc11a804b005a27146a58301016225426a5c145046a08c47288757016204c439a8966938b2714695c3011c05345606887050896117469983230d3a34f2685c4ed0c2235346a58ad71ac22c242ad4ad7863a4c8a4a5c60b099a150a2d5c45d08a608d411881310aae0d72142c4ed2575096e4a5930e800b16ac1428d2b04b63b840308d151c1a510c6af80051a16498473882c315ae3fa26abd2611cd134561198235289e46243a542858b5608cc3058235050a355c7778d149aaf096c2d586110ab6112c22e827d0646383406880050b56096c6858b098d3a36aa142ce0d0b56510c002825b1a160a146ad8061046608d45848d4b23121d2c6ab8d2d811a207c8a7926509b12c2603080d10d3a383422e844b04fa00d4191808d1042234c6ea8dab1ad10a162d5860b0a8634b46db84cd0896117413e83231c1a16aca218233046a0a14016816912a10a16225845d04fa0c8c70680310b56510c12d822f00aa13842738b7318762c246df81890322024443282849b6f38342d5800504b6342c068845d0896184430586151c9a0c8c727869d213e36da726c0311c1a16aca21800504b6342c11982352312393476282c31cda3ac402f808d103e2074410914f221a234c26c80930d2e3bcc78bc7590ad139362d580311c1a510c03091b900c216ac11a8233231200c47069443000a096c685808d103e453c16191d509e64bc47344dd58e9a15a2696ce0d06020bdc2d580d1000a096c685869d1a5a427c6998db79caa36ae3828d3d8eba1c7a699c2330c1608d47774d2d860208cc30582351dde3932685cd611a5a3b94a2182330c1608d45848eef1ca12c26030803115af4994998425b800a388c56b80d108ba112c34e825b0e0a1d7416183230e3d096e2d5860b04b6150a219c2171d590dfe3e1842084b7034411a8233099e2b5c13b802d0b56383422e844b0c2211648c4850d00aa0c8c2b0837f28860fb412d928b0442342c58483011fd2510472a88210e9a375212dc44b08b20fb489c86110c2a17940e2825b22b20fe40f48d0b16120c04a208dab1c8a208ca15900f162e0da42194b09845e2dcc60d8b09030e347e10b8db69a17112c22c83ed1a9635046a982111a0b0f3c591425b846203ec113822f02420abc5488a7d15422af4562846f075a125431b825b10b2202c17c82fb1a950dfe11a8233099e09dc01680552312134c0178d051a5634cca1f81450e9a0c04685844b08b2347c1f6930f079e219c611888f0ede0dfc2538d3c9ddf46242a14ad78b56182c56b85429a474cfc8a590a095af08d4119918905a51dc6018942f23fd16ae0028e230ee21174a25844b0b560c8c56b8d229cb7353473d8e6d1a4e35fa56bc275046608d426791728ee3112c22e85ab0646512c22982c306ba4c523a5c031006e355a2d5c0d11c1a14bc2d5941f2896034429785ab0ada1dc4706845d08a62b5c1ae83610586153ca278d370e962b747018d471c720c042538c2e8e971f2c3a54ad795ae34de22584530971348e308856295af4c5406887711c1a057c55acab51a322a7c1b68ad69a330da41b88aa6956b2a6455a8377155931966068c7306ee3192683ceef1e2e49ac6cf4c558d7e46ea56ecd531d623ab472280610d364cc2568cd6d1db64cfc72d474b8a9e1d2c56e8c2f19a60de4568474b826638d44b28e1c8b57512c6998d051c1a117422985ab1a320d743609315210e341a2d5ce0d2896034434e87711a0a1c7c11a82330cfe19f401685ab1a66341470682c31a2a0c043e6874a8b83467c06a45ab8b560b0c68f8d370896116468a83ef060250e22d5cd231a6e1a5c699845d0896114c30584590c2a34641ae8335262a341c0328c5500a6342c2e083f10b56347a62acd191a2a424488791fe8b5716ac1e98c548e97347c22584531a7a12ec3a59428a897034438287612896513434e871ea89f00d40188d4aa89b0014711540580a65012a25c0052896388a4b2c0612372499a4b0c9650bda2582a25c44b08ba0c8c11a823304ea0a4401694498dfe) (q (ReplayFast.packedGroup 6 0x15346e5478f8ec2089c713878f103e23268a78ee490271534749478f8426024219cc2d7252a383216bc6110c161854a1e9182844f1dc43b0881305ae0144026804f044e0ce470687570f1e155c464868d0dd220fe4858911229e45fc41284db0122347c41f942a919339246dd868f1da61ad4372890b22fe4664756478f8eae014419c804f009a133c71388c91c9236ec6c4868f00b6023440f882522fe244414586e507aa1adc35a8ed71db61e3c76948c98eae014419c91a10462230c8a788271216023404892d500b6017410286b71ae6368c20d9228907f062c145478f8e0a1e3c35291cc8673389c0a3813d1d16360c2ab8e9f0d6a1d1c96a8ea71215089e16b80110ee2089c0998147027a16ac6c142278ec20b5c0268813044e0234048805f042636ba113c76105ae013c0268051002e204c3b880c7104a2444464833900be089a19cc8251222207c8a784cf1c4e39847348dab1b5e1d5c38286d324764b5473f86b70d4a3a0c3c78684844f1a3c40f917f051620342368825122220748868227264636fc96b874705c20ce441f48c99c92390471e868d0eae1aec37242d790261dc426787611c4e08cc11a8eef0a7a366c16b8df1011a207c40e914f221a3a5c8d08e491cd209d447b802d00f623226f8c233046a016402f802d04ea38f216bc771099e3bbc042827d05ad366e713822f046a04cc0a380f91cea452c74b48138ee2133c042802f1dde0b6a3b8c7611c4e366c3b888131b1b00dc29e8e169ac3349c71348139c4e08bc11a8d8d1be23584099853701f23b9417b83211186204c7f44d619be250946b04ee5a342349a6f8c1471be2207c9604df1a29e37c48d08e169be314f47134d8d9c4e0044028804f01d236348a791a11d8a349c72481470eae4b826c6cd8d118e4a8470e4d8d846a08c4030805f00b639b46c6835902611dc67138e8f00c237c43b8808d103e3a9e8a78e978a7a46847454e759c4e0bdc190880d1c8137c60308e270ee204cc713822f046a37c407c853d05ee0c8474591a11c82230c409c813101937c60288e8b24021ae48494d9b8ec2364e71386110a6e156a6b0ce270a6e3b82693c5370a7a3b22464c53d1b111dc601b853d1d151d8600280d100b2366c3b0807900ee23243b88d271a9a39b46ec80310d7202346a8c81d1a7f46a42da4d27800a1d8403c88c91b361dc403b805901a21aec69380311a8a472c6a94d278d76001402c80d1011a207488692d71a4e0cd48dd8e8e9a4f1aec06891bb1dd51dc6002805901a23a5c6b08e750ee23c2a464c7610aa200143b080791b3603444648ee51ac239d401892609193001402c80d11a4e1ae48dd84f3006223246a88d5f11a61d5c2b44d279b36001402c80d11d1e3b843ab8ee525d6356a3b0cd9b000a01640688e270c22349c7728e8f1b1a356c05c92a3103a443441792971cda043c19783371dd61b543b04d27800a01640688d270d724b7435c8d3f23b23a9a693c00500b2034474b8d611b2600c4046881d221a349c6f8807d1cea23d636388f49a4f389c74b8d931ac200146938f0b01a2366c0428611038a020c36a9097065e1d8690587610ab94266382875f0e75425e02c8031011a207441792c49d470ac41ad4ded9af649ac72a4d9b800a02140408d9b05ad367e36091ff05560cfc6c14d9b800a01ec04080591c4e367c2a6852f1b363a7c7308d83212e35426cdcded1b36364c6bf92251b1137b6753881d104a44344888dab11ee42947854dab9cea39ec94a8e689b3f00140688ea300f601fc04080591b3e35846f88d931cea36ac84f4d9f80b2020403f807b021618446cf8560821736446f68d5f1ce23a9c01880b90666042a6cfc01f1c4e1c1435480210da61a1403d807f010201643ab90991afe35cc69f86bb0062023440e8825221a244491b86e51b461a2c3c78d9ea1330204753881d221a4a5c7034ea7a546351a751c453000a01ec22e808106b601fc00f8e271cc2360c74b8d511bba3a4c35d803121324a8c74f881f103a209438286d3229e443448892ff246e3a2c75388f31d461a2c372873d0e75396e72d8e608017002c0ea51c583d2087a8dcc15102ae00128d1c6112345467e46188270121443e2db9326a13f00c495180b90217042c40e50878666082c201933b23920a9a780d10f23493bce8ef90a09ddf08cc11a8277010200b2758c69b0086394e8e291a49c9b08bc305823501f201442a04e2184160242400c6c10e8e3d9a085c26f105e443415582a70216198c0e788009b7f1aec96f4db78e6a0d826b2c63704b1352e34486e49a6735947644c659d263c048ff8e7098bf43ec25649f3915e12a24e3c68f24f126fe44088b2930347f4497495f894e35c24adc40f18bd253e2978328906b08342e6934081a300147068d47026e05046bb806f1a2100160688e0d000a20d4297895f0a3a144c4a78d4b0582351c70b8e231c3a381c09b868d1ec635dc2a88e2a929f00144af80b10156383422e8233089608d44a7802d04ea0c8c4df8950929f20d4002895f0a26034429780b301621474706894f1a8e385c7118e1d0d1a34cc22584530582381c25c8e1300da256c21682ac92bf0344002845d0896114c4e3832305260a44147871504ea1c3c729868518ca12e4119823512be27cc5098e13015a10bc4c04c6581a2112c22e89c70646) (ReplayFast.packedGroup 6 0x1d2c29e86c90a6e10cc3b08659099e3bbc16a46599c4e08d411780f905ee1b240aa84350cb2394476685118d3614423b0ce270a6e468a219c74b1c4e08d411780f90e2a055429b8761107e10cc95d483f9c4e1d2c29b81550d9214f411a822f01f21c543b082c90466112c30884530c16116430a8231016a20fc01688bd0f9a1f2c2dc83ef0bc2107c0e08203043d22f62258453097638344608a12907f20fc2258453097638344608a0e907f389c117853d0d9208cc225861108a6182c22c861504621f343e585b907de178420f81c10406280441f8de91bb237f493b8de0907f20fc201840f1d8120fe7368e691cca3a0c45e8dae8ec30b2422e861108a601d42d5835b0e7615823a5c011008a0012364c22f046a0c8407c46979d8a39a49188d888cb308bc11a80f905ee08cc308860b0c2a08c432c802d0d2e1a342888e4f1fd21ae484a8757121225ac16b91ef048a511c2ad46978c2208c47628ec91c921ae43ab868f0dca25ac484833d048a47bc73483590ab519661188277121a47bc19785a70d1e14442fccec5067239a22d3c6110c1618547278e3d067301b419c4511808623da21ace411d16010c52d433d9d9204fc6c442d79fd204fc6bd428580861a6c8d24155845e08d438d80f88217383416b8e2702aa11741198453046a042c3a58285099e3bbc288854f06b61534a1b89db005a016403f853708a611741ad943713b2277422c80d1011a207c40e910d105e10d46cf8d4d1afe376419e841d18b910d6308860b0c2a35a473d9183263237da085c10b050b0a1470e410b8216383416b8e27099e3bbc29e85f90cb216ac09986971c2e133c7778235046600b413a85a7006e023440e910d23fe155c21a469780be381a32cc4cf05ae3bbc32c805f00b635fa32cc453099e0b5c777845d06b6383441f8235046617e4016810b02aa389c29e86591b1239a419986ff13b5196613a8e270a7a133c16b8eef1c1a00dc046881f103a453c88685a72142136469e932e8bf3042c0aa8e270a7a133c16b8eef1c1a1174229805900fe01ec41f835b0bf250dc3648037011a207c40e914f221a245c26c8c650d2e195c3e682ab1d0e39ec32c87590e551b266f28e691da63ab436091ca8d2f00dc26c86570d2e0aac73f45f98d9a1b2221ace55086a3b4a2d3ce3d1cd210d601a85a682170b5c7068285000a034421a805900423b84777807f00f6042a21ac0050042034470682d71c4e0554042845d08a617e421a86cd1dde01ec1ad8163155e50dc364c7050eba1cea21ac00500b203441428e0d02aa389c6ad84330062023441088d3086917e68d3800500b203441428e0d02aa389c2868d5b0062023441088d3086a1b2478b87611df110d66ea8eea850b383416b81551c4e08cc11784ed00c20a1401880330e96259400280d11a82357c6a982170122207441088232352234c807924f1ada1b2c2fc81c1078a37546b4876112be10d22fcc15512ca0a14018806101a2354c10b8091103a46a49278d6d0d96208c8bb910d1c4e1d2c6af800509da38342d185f70bf217343228d451ae201dc03e87611a0925967138d8d05091d2e29785370e950a1671389650a6e0a144b284ed1c1a389c0aa869d0c221c143ae871f0a6e14f417b832101de2b442ae8add1a0e051c7388ef31a4d341e0308eb11aad2b7611a823106b201e4098483f828e20fa568c0611fd239240a38d2c94c700848eb433d81720cf24b2c00509da05547138433050a389c0aa84ed000a10cc03080d1011a20748868e0d0a5e298c6828061011a20748d482c31bda207c8bf84ed15ba428c68387c912ca2b42682c4ed1cb650dc9994a6380c20344046881d221a001403c8e2b23fe381a219c45d08a61c143ae86c90e7610cc2a88ea288671844219873a94b7389c117823501f20bdc1908e410d3623de26c914b23491d863089099086704b42ae42d79c1a004400282d71b26389c0aa80110866001219cc6c7222d0b5e0428339054a0b5a2d3c08d103e453c85044338d3a1c143ae80f50e3d0ce60aa8011000a013c026805108ba112c30884530c16116430a8e07067214448c6916522b21f0c1f685e50b7607a43b085a71c923ab42198d048b4f084c8be433980220014027804d00a2169c0a383388b4f05540088005009e014401787610426024440f8823229e45fc80785a71d5a48fc72245a780220014028804d009e0ce430a860b0b7600bc47b8e490b4e48ec72b87cd08961844229860b0976192c72f84a70c8a336247bc3cf0f1e428c76b87cd260a3b7a409c69b26711e3e34d908e8ee31dc4531818914ed1dc60c8818b14b51d860088005009a369a19ccec91b863fa48378eb485af0044002804f05a5089e13a804f0059055671187611c4e089c0aa80371a4d05563b082271ac2089c3b887611c4e0ce40aa805900f614dc74982d71ce1055619c82270ee205542a68e7100be204c2a6855705af364409d942f11ed055619c868d09a6089c3b8876102aa3a4c29b8e2682ab0554a1b82d700b61e3c464c13b01191e3e40e8825221a244496b8daa85af35fc16b805f1261055607d85ab05ae04cc0aa86b50e9239c402f8d328673089c3b887610f1e383468f8e2702760ce4464890a9a3f155c2a68e93107f04ec6c8478f8ec21dc42678eef009e01343468227107e1e3c6d98dc3252a))) (q (ReplayFast.packedGroup 6 0x18041a1523f83be4b3a91dc0f7048d489606393baa4270a743d383f2902f205c42e520d8df61e02905c1d926e5481e0959206a40343ec12b51fd8df60e6414791f126ce47b28f8c6fb07320a3c16a51df8756227a8ecc4410676104a8ebc49104b1472e3d38684a23f04b494d412984660ee488f41238252048a189c1b1062546e613e83ec9da704142488ed2a3474f648c6c88110a1461e42f8889115a23028c1c4df0a8945f619587770645457623c8719053a0caa8a5c19f036200b2730c6fd1cc144e689984aea26b07846ad5117a1f612ba76fc6fd071a3b7a852c47b23e1428687d8258979f12142438bce990b0dbc1bd8c84a13f18a47644f5f88ae112422e8f5e95fb2d440e98afc998b115c22483ee8247048c01641ff84ca44ac0ff4b31966233140e58be2a1330eec3cc5097877200b284ac6251d6910261a0840904a5424e07d8148a11f06bc7414e4d833e00b2305c60b1c9a151a7afd1371ebe118a843c36f06ea304a83dc04f241141b6242906ca0f345747a4901302723dda836c48318c13f660a18f489fa70eec2314f71899a133c28f4f43820a096278bc463226e0bbc3424f0b853a0c9a77ccc5f20213bce87d84a89ddf45fc1434eeb87524072772c29b064d3b860da824e9b07189c6c14edf855e02cc16d4edb85de1c2276bc8b709593b4e31a82589d9b15b48204ec98ada151a762c47d01ee0ca2760c1c5043d3ad626e85409b4f11ec6d34eb183a618d412b43f588f20a3c1cc83f49d5b11e40da80f7049d3a9e0d785be9d4706d47414e9f852e0b7274bc0f924120bc456e4e938732283a747ce5506b93a2e1c68e550f053a1e26f86b09d0713742df4e7f8d0a39d415d841e9cf7115c1954e758f7a1f043424e71870e37642278d4c9cdb1594042814e9cd31cb439886848f270edc3c94e6187323982732c47b096539860598e5f851e0b7272dc479070e0a7417583249caf13e42f34e558e5e1ccc3424e518f963d0a724c6bb20f524e602b89389a3f126468f4e4580be421a6a5c6bb1a953906117940c9b2f017c6cb41818076060271ec46d2741389e34d90789c471ae484a4dfd8026484a6bfc7a91afd367e249938c9aaf189c6ab4d41870e350230acd9f0c2937de3458e9a9a330dbc68c4df180c213ca6f6c59d27b937a631a941c9bcb18dc9af4de188de4d726eec0312649376623c936e9bab00fc9874dcb80be490a020c04120d9370e032925682e308b40b842e984e20ba2451c4c91145228626488a08a5713242954d7b8c6e35ea6b9c48f1ae535b631c8d6c8c9718e43254dbf808642826ddc6d1213136ce03693329b5f010491d4dab88fa4d226d3c62726ad174e03585d291b708bc46d4da388ee092a6adc6411ab522f635488bc9b3f133c7774d9b810244e26c9c0572419364624a90f921ea36226c6c49b27f1362631b8d7b04ae1ebc0e285e49b0712cc12680bf22c535fe1db91f09af712543f34d77855e480a6b9c63326a135c63de87c1282935b62b785609ad311a41ba84a89ac3187c9f64d5f8c6e43e487a8257080e1f9a6adc4a1025e09a26abc1b50f5216f26a9c2eb08fa0c8c19280f101be00b415882d505a61d74037835e9a9b350434287db0776447a6a2c0eb277535061598733127934f607693da91ef0e7c37d88f69a6707d497b464b8c4215bc3254601a1ea1fa43f286010816227a0a6c2591e4e0532696c47b0495349e31a81cb04ad24d61bc89349a3f0e4489a84ba9a2b18c43f78647113a23e439090f91ee203ec12c4be1891e2f82683c6411a0b047c8814c658a961f9a56ec49d1fb12b46302860d155f1ea49bc4a5b83c2127c20e4a13851e0c924eec47913b9283e23c828f13bb4d6c9b749d980f247b24afc95f0ac125ae02a85b12705259e314824c92cb15c42a3495fa3de01ec2ad49558df61e0a47bc0eb08fa0a3c89782dd08ae025c05183ed033e4782460c48306d20b84254844307f60d0245ec04f06420a8a41fc5390c2d1d86352942c8eab00dc34692330d721a349088037121624248a791a909b617bca1a474b857a0992387c0350d1e48ca364d14f22fe21e234bd2e90c7a1a842f486598c4a461a30ac6a10a1a020427591190c23189483945f980e205cc10c81fe8b5745fc1444227846608d411345a780da0cb2288c4dd0a5110d692582aa88671d54374433d8ada157216bc4030559055603b82028217042c688815505ae01bc8dc42d782aa1d2c71382330c2208d404b80050a6e02c468a8e0d1aee114c13b940f13b60ccc70341558e96389c11982350c2a001429b853d02aa09dc01684cf059219620aac74b046a08bc30a800501f20bdc713853d0d9208c40aa91ef0b560cbc2d385110bf1055630a80050e96389c364853d086a08d411780f905ee14dc22e823308a60d6c16b81551a7a254c4aa802c82ab10cc713874b0c2a001429b86c90a7a08d411780f905ee10d416b815504661a5c28884cf0a2a3b34764802d0eae259a16bc33d0a220b5a30ac09f0867184430a8433000a034403a80710bc61c3c7478ddd0b9a2b6a387c433000a0344229807308ba01bc1ad8aaf00ea184430a80710bc608c4387809b1fa51c3e6ec83331ae510ce3a58e270c22185429b86c90a7a10cc387807500e601bc03885e302d61a5e11a822f01f20bdc71386c9086a144434b44339c4e) (q (ReplayFast.packedGroup 6 0x3b828fec637202146e607b91a38c52151a849d2870bc51026204837b2126340a1d9c3b724ae23143ed83b2a12710241b3909305d64d12849c40906de321a204c4790912424c26191a3076e0a3c1f783ed02fe2ed423584af0f5222bc67d884d0811468e07f909309861ffc5ac8ccd085a40ba8c3c1c91f7545a67a18c04a12711e484983b7149e294c92b828f073237648f882b70f464e6434282ef0649424e07f8b59199a10b41cc900c9ce30ee40b983ec9cdb0d9415f83609b131c949da4c438e6a45a25bcc7af1af5284e22783b9240e440a470c721267d220e94c82388813187c11e43f5a3b21f9207fcfc501fd0ece1db88c5093a1f7473f4253834e11ec91d40ff89122ed423583f518a20dd407f83b304a6130c25788ad226a43e487a8c050c6e35ec12b87af038a4f52129c3b3076e03fc12982af1aee0e3437d821905b50ff631e8d9a84a703fc1d9849d076e0fd46288375176a11ac24483fd1096214487c8881081211241578d77071a296c1ad81c5180a03ec1294409893a0edc0668a53149e220c1f883ed05be1e9c3d1827d1caa39fc187870b0e110ff624e83b718a2294c52793ed1ac2186467d87a90b7e0fc42de84e50892165c157838d1d1d0ece07f83f518a20dd45da846b091233341d984c3095e22b445790f921ea21346b98d6119fe33ec967863d0b2a362460243b3976a3144066837508d6294c527848908120ff41c686fb26de111422483b310a2213441e88af095e1fb43ec87a307ce395416e8361010a424a1d9d36f0df60e345298a4f27da358430c8cfb0f5216f48c785950b2e0eca204cbb518a203341ba846b14a6293c9ab8851109a20f445784af0fda0e3437d87d90f4e1e8c1f58e5505ba39b43c443fd98a203341ba846b14a6293c44182df071a1bec9b783fd10a2213441e8881115e12bc3f684090f46395474587890e161594187814f04fa021416e440987e60fc413e83bb061e1c2c74543fda6de1bec1c68a53149e4fb46b0861919f61ea41f885bd0faa113c1dd859507671f1472a82b306b903fe5da83f518a203341ba846b0912321c17080ff076e0ecc425887d18863584185935f19f50ece87c88851e864aec60240ff89122ed41fa8c8726ce130c628837508d608a466686fb01fe0ecc60284091e8604148c340ff98a20b845da80cd06ea11ac244888301fe468c9ab43b389122ed49b387ed088a0ecc1fe8cfb0fc31ea40d783f287fb31441708bb5019a0dd4235822914a229342448d61109621444268819110a238444f8881115e23041da93d906162de407d869507f60ff41ff9153068633fc3f087290e4e164c48285d5118e49aa1d9c3e70fb1040e6b08cfa81ff12245da93670fda314417080cd06ea11ac1148a51149a284c5bc888326ae212c4288819110a227c41e888111820ecc1da83fb27b20c2c07f810306861a5439087290e4e19a43c0880f0aca00d40a74883819a08a4441830b04fa0fb41f983ab0f52227c67d884b1ac1220e114887d1106227c40c83ab1ac20fc43d48cfa9427033411488ad115e227c426887f0756310c8dc830a87eb0fd45098e710ffe130c9624e71855e47c2509c3f5176a11ac2448ccd23fa284c68184c306f612bc45690f51ae633fc9678c051abe40ba509c3f5070e294c5278a130e161c4c08591f1056639c2509c2eb08f2284a8fec3f505d61ffc1c393449ce31c649cc87a31ce10fd623c8bb508d6294c5278489190e0fd41db925724f230147a18859109a4d5c9c7506d8f5e1c843f543f5990e0dbc5da846b0912333483691fd07ea30147a190f9115a12bc261871b27ba4d728fec46b26ae213445791fc87eb33348368c8706de2ed4235848907ea47f625784c323fa4f7a1facccd190e2ed42358a53149e122445688af21ea21341fa8d030986367c3928d730bf61f9467f823f0f5e078c0638ded0442029c04d9207005a478406243f588d622bc426871b27ba08fc30f8cfb0f520fd29eec0c727b939ee23c8e7b07d9503609a8f38a7bb0a3c9d0c399064d41b6643836f176a11ac24487ed0ffe12bc45688af21f243d44268f431ae64d5c6028cff2426078c38d822107ea1ea43e38cfb2436179c30f86070bd241b42a4538d8df2149a9bcc1d9240d468e38591a2a30f461c42e536f8f4e0a5c1f9536798a20b84066836f08d612bc87388af0c3e213443f8cfb18860c2c9afc7a925c14d762358859109a08fc30f871b19f61ea4749535b8e360c9a9abc17f035e08f430f8cfaa6a31e8c3ea42f385e61c229a4c4f90a41310e0bf81af047a08e430f80cd188541b6063823e881341b46668bb5190e3144602846b05c210229a2c4790e36284a204c10508112de62548d6908d62de299fc0fb27dd4ce6037807704394cce157841ea6631bfc3ec4ed79dae2522997c4f90abd4c9e0538224a64b1cd42b88788a64735ec98cd0f704ad4c566bd934504ad4b76320873525b94c3e3038548a60b029c09152f7909a0dd496f52f1835e0ee490552e184fa0fca96fc8af095d4b7609793eea5af09ec84b5171a77e45c46b252cf83c6356a962ce391c762312960c6050a8d4aee24f8a5b03c20a941a092a381f6098294dc619223549e6118849f03c2108473a92658fba0bbc231525788f20a743d383ee881308ac87c88850812227a921c63d27dd3d0e31b8f428c03) (ReplayFast.packedGroup 6 0x236c6fe8e4c83ff321c0ff8a190fda45a4a1f87ff093611ec25c8367287a0b843208265220603ec0928a4f14a6340c2498725068e22244a2891519fe236ca044e4d9c9a3992a1fd169143207fc23d822f149e294c32087f919ce03fc6d386290ae2236c6fe8e65287e067c903802d00fe157295dc49f257542963d490a4836b1ea431381b4a87f067c9038262a2d328643f6916927b3321c621c49318863012205c40b068145a650c87ed08124f6443e943f179e314423484af115a43e48b48c86a87f4f6467353158c6e125498a4f279e4e314298ad0f921ea4c529ecc7f9143146363b5895ea10f0fb435683f0943346348438133081221f48df8a189427190450951bf8df61f62843c409231a21f40998a1903fe421c23d8a4f14a618a446d84b3033e5172843c409231a21f40998c05143210248c68c87092607fc628810508f63d0c84380c712cd421e170887d10b2217443f883d1112052c1a385650e4246fc906487da10e21f463551bf8e164f64673518da75a07fc23d941d081236266288c87180a340c1b582e1092604146c441b5836a44026c4cd891e853c9e1b58c86986b04146f248c19e4e052243ec36f06d630d2188d18d062107fe0ff8bb48c030a9420f43b58926221430041ff881204cc8df84a5210e28644608409287646fc8438c87094a03fc242846b08123144170887d21f2294c5278229078a04cc7a1889f180a0eac1188641287e11142269103267e099407d8125076a4fb408182390c3218440bf857103fe0fcc8958f692312013c2a152e18ae246428dfd1bf19cd07e603b81f890fb11c4425887d04724b84185543f88e20fbc1f8827d02fe50fa1fac48b21ea22541fa889ea8c3068c1f8545f85c20c2aa1fd43f04714b860bf92e0a8b3014490454438df21f628adc2e108e208a4405885922d123064608bb49a1747bc0089208918304cca21840918a2321c1b588c11a1628661d489038ffe130c80e48c1819a11c411483c5076a1ea408143b589260b841b5884b10a2213440c8885113e20f444088af068e0d04139814906220c2c394872700be1a5401a828b10c6443495383b5118228644814d0b81f6510ca2f8c87020a30143209103088a113c97387a91a1609d400b915b07d9342e07d8c87020a301432085711a165162a2fc0ff19cd51769039458a8b7124c3928346a8a7126c881544d8c4a1502a21cbb5237f10246439453288650f417080cd1a06124c39291bf068e22149d251bfa37e5132a2cc64128ae4fba8dfc49b237d515e3d387a31cd1515632093eea8a750dca26544fa89e33faa28c63f03ea09a2a27cd33199950de24d9436a89b321c2048493287a0dac9e48bb52876301468181051aca43e49d2544b8c82444a8dfc0fb237d511e40c8946a74b11c441c884b10fa052c6b093ed274a159467d86190e163ad46784807900e023aa21c37306d6313aa20c6fb0f1550fe8c6830aa87b1024628538d8aee4e32a1dcc51019a2ed2a1cc6130c1216eaa1bc473097b1fe425e542fa26612b2a12c61f284950ae0ef92e6a853187c2359425831208f283ec479053641f2a0fc019005606eaa0ec49b09791b5636a873aa6471ebc0e29322a81f037c062540da40e4b9a9eec4fb0abd4ed637687d6a71f1c6c4aa53798b361eec9b3c7a321314d7e9cc87090d094d763f684c0a633125431b9319277d4d5e11083eb0fa9354e24a8d52a68f0edc20e53458c824cfe13280772205405e23c81b101e2091a7fbcff71eee0cfc80b526ba40e09828c5d18b23de0ca287bc4f9218d39c673881f8a193011405a50c78c7a156a756c6271d593dbea068f6ea163004c09850af8c6a12546b981d32631396e2488e5a87bf0f7c23150ad8c8209949bc9102a11b1bfc16c507d808a0c8a83bc7af0fd5354e175835b127a03ec3908d531ac936de07d8db69ed70a744ee4c439cb6340a494c49b0971102620487ed188510262048ce7072a4d1c4948c050812339c666848d18861fe46818e5b190e376624c839521e1353687b8d9e9887102432a8ce6925310246738395093643c232fc0731ed51026252865f098612944948c87090a197c6818a53149e03fc5ac8409045e11e4621842d199a0edc6ec92570f46353424f8c051cb71c947a18d53a1ee4efa6a6d2650d0a39d415b841e9887129432f8d0306f612c445688851252321c242828f14a6293c20484791a9a0edc1f681b1033e310c0428cf10dfe0b6415282b523c200b406f80c501f61c941a44d4d894a197c681837b096222b487a8929051e3334621808519e21bfc16c91590ffe35cc84690c920ee431a621c4a50cbe340c1bd828f05ee0f1462190b31e72423416882c52192429c34786bb23020a1a621c4a50cbe1ffa494c4a50cbe340c1bd80ff16b210241178381201a294c527842d0766333248ac6331b3d197e204822f08f2197c1758387149e294c3ce828f064a1c4c6a6844f1aa6067c1f64869870e0bac386479d8e32396a386c4a11885197e39e840908f20bdc07f83c516b2293c5298c8706de0a3c1cc86fb23e20b74039865f085a49ac666465fa0fa42a4347828710ce21a48bf89151252242c371865f0cc21acc35b86b50e1a1e748b790b1215a42ac85787bd0ec14aee3e181f5084149e60e48414a4d70edc15b8dd907da1e8c0d8819f273247841924ee18c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x43f425780fb115a43e487a82571af64efc0e287af0e42109a951c72106c9456e16882249ecb33942178b569e4f15c43c04e97892e12ea6dbc6cd0d09347e2b2870b2419293687a8d9e902b0f3c1e48f650615175623694be8297124c2478c608207052ca1d8bb518a217540818ce7102a321ca1d8c5119ce0dd41c68f4901fe32b409986fb149a3334214900c949b0abc16d80451d2d2056602837501fe2054656410398a22ed4a1d8a4d09320e8c60287f902060dfc6db84492751040e5298a4f10b2213408186fb1a3d293662880ff195a30146438f27102b124417084711e86456c42c884d10fe08e42fec3cb061517560a58c050baa20542fe4887a1f63ac240acce7090e31446818379176a11c426187ff0c6e12bc71c8e3b21fa22b445780fb21f243d442682571af64efc08181c50f5e1c843088cff03a6333415784268bfb04cc6288d0306f23014a1d8c87075204147a48d0b1eed17560a58c05176a50ec6288d032546321c1c4849908e220ec66685d5215e519c67f884b020608e42ca817f290e33c22eacc512546321c41d8ccd01fe32b41d684950c6e0e2424c84710452294452687ed09761124225844d110e216442d884d1016225c40a810327da08e417185fd030606343088cff03a61edc2ea841720db01b49718db2910f125431b8a53149e0dfc758825701f633fc0e283610e421ce439b88870f5e1eec3f5868512821bdc42687d90f4a040a443c63d0fae179437b859b28e520ee24a863707121264157883b110e217c3f689470976111c224841f20da0d72951c379020a52c49d250f387464d7268fc7d90f421e9472a8e8b1a3e0acca0a48b98dfe0b6a443c49d055e0e2441d885f128e35ec9df87af0e424f4241dc389092a18dc1bf825701f607141a4c34915b91c36312879b22010d2622b8d7682970d24a1d8bb518a222e46738471045203fc6568489029633341d6842921e622b444f82df05c2321c1c6870c8297339c24f848906ea11c41148a53149e03fc65686fb254612bc6b487ed085e2d640f0814b190e0e346bb82af2836115c1de930506b5052e07f8cad05c2052c43f94bb1015052e17081e1093e20ec443826101f60d1c0a583410e421594152878114b61c2c98b52a3893e11c407f8cad115e22cc426883d047205fc0c38b5903c2088404292a3029122e66288349176a50ec45c53b983c24f5245ccd0319ce0dd423880ff195a130c2449169115a22bc87a884d27da08e42fd81871b3e2d6464391351172333295fc04d257d4d561de8d76a1e7120c6b447e39096213c44f889327710d265da943b01fe0d2466690f30ff2340c3f18267190d1f8e656846f04521f8c62850f3a98243cca5a8c86a1e7314407f8cad08de08a43f1c2e10fc6363467f848b0e4a18cc9aa47e3891631441708cad075a11bc1148b59030e214c11c434981fe32b45da846f18a250eca6187ed0ff2340c1bc8349190e0e2415790f329721ebc3e587c316b20b5416d8cff030e09f404286330472212c42890f5107a22043f1814f0e820c3aa61cc51296a321c793834929834eb468154bf9096214444f888129750d2617080ff195a11bc114849b0e4a0d2442593a5047203ec0c393fd16b10d2624990f5110a227c1a183ab054a4aec1a4841ea1e70abc1c4849b21e54f8602493e0a97b107c1528342a97711041e3830aa973078493e54b7891e1edc8f28d72a96b0e2426048118306063440854b385720d6a8f1c3bf0f42478a1a5c34b248152c687c837ea2e343e487a931508ae45c221fc4230b860d263d78cff0c661faa1a2c349087e0d12838c1e920e152be38d92e09173130c6b992cf19fd22c645888b8a95b1a7c3d654ab8e6a2552458c8b1095152a63d287d8a94f11bc30f81910479529624184aca2e312548b854a3808e06e2758c48d1d6152860ec83c2a93f1b2c3e2549d909e224c1eb537783a618d420a937704ad44a6254912907b1526e449885aa28f451c1ed54998f4a1a12a4ac04f009a0fb2747c13d1e553596234830c9abf0fc402983ee8f83009c00c80f88ddf18dc24a8256881312546af437f892a35920ffc6ef09f6148a07fc1ff04ce07fca4a849d076e526467380ff16b23014243840918a20dd45298a4f06fe22b48b482af083e1f043de84c3071a1bec70782d5052e3d7c747437f8c6e339c24390f91a4e095c1bf8cfea92b526467380ff16b23014243840918a20dd42348ccd085a5254254549983fe248e24c847312450dfe0e2837ea92f12b4a4ad0fb23f9524e39a93eea9230bc407080c4a91f120c254548d8f5e395a849c63d21252ff60e681c917f9522e39080fb06bd52262ca948789ba457aa42c4c30ffe42ca150c1b105420fcaa41ced70fd1520617880c4a8ff09e413b835ca8c7447ca314411a6ee1042a3ec6a90e3d51ee159835ea8f31edc3f55477a88e1fa2a3ac3b70f4e1e8c73f525d8fba4972a39c7370e721a12a1fd43f241151c62ca946f8c4a51b626e85b8a8cf43d4a33946b8e424efaa33c48d045643e487a8d65081a03eca33889ea8d343d49df546785be0d82a32c1f103d600b2a31c35f28060ae4016545d8c4a4402206c48f0c6e35ec20682569fa71f6c7e9543f809a013c1f9531787564c5a189c62908f60c4aa1ec59d0c2d45a623484ae9c9b0a9420e4a199b4e11ec11786291f8a) (ReplayFast.packedGroup 6 0x215c12c54d790be0962a6acc5f04b1534e2348aa8a9a3047c9fd54cf803a00440e0425d8c6a074c12e54998f4252628c8c0ef0ae64642a66c49f1a0d1f8e11481910fc6529aa65c4911a4d53260de8f9ea98f4584112549d83225274a5354c5892a0724a624d058c82126c68254c3a9861302a62c41123f9530e1d0810315d153061d68ec49663079415c842295fb2bf4598485b891a216aa5dc08f10ca4692531c79714c61a12858c06f216202d2920c2af24822b72a5cc6a905453e5603e916e97fb364c15186a90a810556a42815483f352140fc4afd97fa2bf220cc0f1034a091a0bcc41902f13dbe7b78f949163120c45854979e923cac09a8f76a90b008c00e813094c7298c0138130a907155c2a8851ea8f31aac3d647958546014c112417982f21e541e1542b875a4dde2469376a7c31a943d650fd8c52069487e535583b64d5240ac7a926d1175611485d5102a090291dc47d24750b9e24782e6829b04140a64f4389263d0a9ecc63f247945c624e917092070eb448143db88ce0f6a988c8ad22d1040e0819310a7a318f46c850fd81e6092221fc46708d23082081c0ff195a040c21f8d0306f60abc23390fd2647099c602443f887e4c46081932326214d3e62b842918c14c8e07f88ed91da32b2988c4a5098640ba93cd1e50f5910fe08180ff195a12942618c850912119c25788ad27b2127c21f8c86a28f1eec8a351e58f76166c2f047cf8f361f3a8d8c7bb0f7e4e628a3c7bf282942a6903942b0059362636b91b08207040c9d68ce690b7216c44b8d889d8b0b84236880a9c9b1c6c7624d89875a10ac93c4103820639346c48ce69fb7127415784950c6e35dc991841e9ecb44f438294ba9b131954081847727663622300c85910ba202c44483ab0c020d02726cce7188711dca0e44138522104a5b3c4291de52d462748544916310a44584af585260b524d9c6fb05b5240e2379147294d1e5e012801f02611e0e22083ab1c9a0d02386c0850439105621584148beb122c9a7441381ea0c8a1ecc7970b3a0f0a0a5c7ed26a5040e081814b18863d943c180ff120632b45da81031366104c13e83d919ce23b4244846f095a22b445790f9112233341d683d702fe301431b93d087b303fc65680ff1fb60f645b38b9f172a2bd424a8467292d0f6607f8fdb08de333424783ad19ce12b445688af21ea213444890a91ae617d41ec817f030e1c345a84413820626cc1c086fb01fe0b541528cad176a1cf467388ed091211bc08182f7201a40947f184ad0d1e22b44578895109a33341d684130f6a1b8c485917f101a42440c6823899571254a4b49b387021beca1082af093a44a460182d51a821cbc4d982930d0a39d45f6c3bf083d240e3c1838101fe1ffc481902f19562fb46018ccd0852339a601c381055e12746a94bed97da0dec6014cab99220dec655478389861bec39a87ed07021c6c3c151798c0a1582894c381055e127449e50c58912520a2cfc59f0f3142ae24782e70f6e07348f24943891e250c20b50a991220eb47ed83d69ecb099c0a54c4382960d3408145f5a94e33ea1fac6ff0a210b9e31994788297321c07f8cad05ce052c0818bcf08ce0dbc1fa83990df630140828f430e363ddc87c81d7115a1fb425743f5894a130c62142e78296040c6438ce705ce0e549178c4285cf0e549ae41d78f1615443c1414b990e075c0a594b926220b9c3ff8bb50df6040c1cc87ed06de03fc23584af115a22bc7b28cad06de040c426871b294e081487a846b04521cf46668d73075a10a41fa90a921561adc34485f522f21b8a853c3ad085244a279cc84d294d0b9e98881d7029652e408193e105ce0e6437d90c491db10a466642e786de052c07f8bb5195a130c23584af115e224442688ad040a529c66682e708525212173d0f508d608a466683ad085235cc1fa889f0f5e09c417385f50fae1f4c47682d1058e1e6c79c90a707b6017c5288810a7c30dbc08180ff29820e646568467176a33345ac8fdb075a061c25488af109a22449f054c1898603fc7ed902ea62352e467350c58e3615c43c54345a266529a0ebd3112972075c1a28c868fcb10bca178de0868b1ffc24983450fda03fc86281e129822ed46568ce708de12bc45688af21ea21343f487e5294e18ac31987af19f648f467f54c18df6040c39092358ae23e3a862c0ff1ecb3f6c80641d7a62252e408181d7190e1bec7b281e1093e294c52792350f1643143c152358e261c6473a87d6a18b154413050b58f861f5a7b2cf6501fe3f6e6568b59085e339a7b2d00d068b0dbc67341d7893e0fe4a5c8f6503c2321ca5c8f65040a130c12894c11fb6340c39290c504c203ec2ab90b500d6239c1a28889128a2454278923503ad5306642837319c93d9626180ff120640bc6428f6506e631aa988cc8701fe32b4a5c849302060e642618bb506ce127c2378ce7087e4c427b2cf651955455e24d9156a97b11041d594bca28f06448a354bf852203d419354bb8cd61ceaa5cc10329630e5489dc49b227551460e694b6a8770ef4210443f8926221487a8d0328760dcc392945103ea03ec21f82a5068950ee681891519fd4f8611c83d7018e09f49ad53d19d82095a836c4c720d94a8e87c90f506fe4efc07d92a2a74b1b1c49d531787a23fa2982c04504414b8e16a93e105b543f624486370fe2)) (q (ReplayFast.packedGroup 6 0x49c406080c31cbe11e43bd876f12ba3d741aa84cf0d9a1bcc3e587cd213143fe307856092bb1dec3b2855e836f18f42f140c18ae203043b5875f2a2606dc11281ab044644540618e8f21fe2574926903126cd4f7631e855ca6cf150474f84eaa49b133c94594570fa943fe0db822527ea03043b5872d2a26149c926852909f213f4a7984df21fe4aac73a40c18186157ca8981b7044a088c9fa80c125161f541f592431b360b62060c2230abe01fc2678f5d22f208940d381ab27ba14a427c94f32a2e1ddc26f854701f2009406087090d0a39d49b355178f0a4aaca8ad4151ae24d9aa89c0c30eca157c36681b7044601fc37c8f2eaa2318342b1550f80fe1422008c01b002203e242bc8570c8d543636d8684a92f31f42f68c82a8db33742f68ce2a7cb3004791c5ed17f52b6e318884b109a43e447d8259027e191a0dbc0c3036e1d7c3b287690ed63a3c56f852909be4aac9f241b78ae23c8c37d918f1b4e1ea4061855f22f23d7436b85bd036e51b47e5850915b6006c07c8f50a8db3c8c3d480c31eba45e4a364f238ae2543278fd4971e3e3c8c0a08f3aaa1b030c2af91792a1a1bec56f8e8f0eee3f2c2a08d9b25020b62a86c0c30abe13e4a82550ba15e32fa797cfcb0a112b6e53385f115b53a3e7478f2f1e46051c7bf55098f4e542284cd09926bd542614e86b0a6bf1a14177935eaa0f11ac7dc55038cd614229f2d3e505b54fd606193f50ebe19043ba8560a7eb030c32093f50ed64fbaa30c47104794fd62b893f4979751843178bcb128d31966328646a9f318bc7dc53f58df653b416d8e9f27ca190406192c727ea15729f2c5770a4e49343c292c728ae1cb48e693e522b151863179396a87f113c22283eea7eb45646998d9a9bfb05dc0dd40c381861dac6fe92718eca397a1aac27506a937f606187690ebe37f46d39270a7cb1ef43ea4dfd81861dac3b487650ebe4f946fe82dca7cb155c3b487650a4d49c6312944d09ce4824a184a958b9613ba4e2c4891139030e4e280c30ede1ddc72f40c381861ea474989c494bb183c2ad49c58ae22a541c680c30f52271454a812d1b4e50fc07d8fd9000a18942a18547099a1dbc3f69115231e1ebc52e91470c221154a3f51cb84ee472a54ac0c30f52369ca1f8a950eee4b8254ac0c30f5227146d3943f0fda3f6431285430a8e13343b7879701f644548c787af228e29766f28a5d0be22a528eec47323b9284e30e8a84941f18745d449c5818619043d49271142627143bf8775141d284e23c93e507de0fcc13d81b714254f9623c812b024a09d414d920725ae5182938c0c3025604bc32092710efe1dec16d94f9231d49c606187a91b4e50fc0958125025e190411889c50c4a41044b2855b0ede1ddc938845520f61904132812b076e50049e1855a9dc311ec77053038b324c0a061c0c30732030c9b7c6fb1cbd335e8a584b28efb11ac11f435584f20c92061c0c319ae0d543bb877d0efe37f49b78225044606ac904854512ca48b48f4937da5161f529b7c47b0c524fd49f25351834e089287fc7d507d60b7283dd15905b5399637d878499af030c2b883550eee1df487f838d19ad37f694094ff20f6151266bc60b290a53d466b807923de04c42a28dfd09d606ec9b74cd785b2335c73250ff8c8204bc09589c50ab64aac50c8e6522b250046cd4e65a1fe0b64904874ba50215121aac0c30ae21d2c37d87850e161c5c388810b29da0b6c16e807906aa0a5494091cb23d2156c7c6860f23de48241ab847b07be39928e5c4cf0db6366c9bc86848e9715c4320855b0df653b416d82dd0db60a543a5507f8b3a41fa5b8d1cb16e20dbc5b551cb86ea0dac5bf4f698db6505266bd28129fd030e37e85770186149a59dc61b19b9105e247937d082d030ea81838d0eee1bf427c84fb00f615542679505044a088c0d580c322b253cc16c812504ea48fa061c2232226030c3cb835523d61c243ea87a32395030e87f82d904ea0a5c06187090d0a39d49a840c388a2030c7b44b3996762ce42f88cd6967717cc2f68b3aaa0b54145a785f119ed54162f985ed16a9540e37e85770a4e1bf416e829729da15dc3c2870b0216155427d95028e9715542678079025e481c3a581eb22b1540e26785290a721c44a0a8d8926a1538e24b849922b13f66a718fd8aa0311ec96b83f107de09d48a554ff8c521502a7ec3a502cd4aae13a92aaa9f706bc86e54f98db247ac3a554ed84ea53b24a9c631103609524a8d4f912a60da44a854f986ea0dbc4de54f781d200b2981c3b9260549c631286110a864a3428484e70b3249c283fc3b920fd3cbe747813b027e3cbaa7ac013002204c278bc4791e2d53ce11282230336080aa78c61d0c362ebaa77c84d047d53b613b82d29e3f04ec09b8f1ea9d711ac2348b7ca9d33de481181391e953d46a7494eb1ea204d479754eb827204f478f485790ae095aa74cf7f1e76050c7914e8f9eee3a3c80954e7890e4282a72c06905ad4d1e0d5819b240d3da613a82bf1ed24d1a547ca87151d538ea718f5102823cbaa71c145028e3c7a7ecd0131fb23caaa70c1e30bc5537e03b8079268d537623d822f212f44dc84b8462a3730cdc1999004979722ac3234a8f977e2f2c1b58a8e95131c6c2b891b892cf03b44b34a8795122ee41b78a8695130da41ba8a88a9b718c424394d98c8e) (q (ReplayFast.packedGroup 6 0x3c3c2dc85a50e861e1463d44d580d223bc20191ff1dce0a9c96c8f0c867354548d4910d05960b04167845508b6361419c890b229e247c20e8d8b0d764a5c26a8069211247fc6c38ebd0b6a155c75944d58fb6183c3098de31aea36046ff84d51bd6178c03687c523fe1b446fc44d58fba1184307860904ea133c36b8d8925f61aa43568de71bea13546fd4d81880a49dc1548deb066a155c6fc491f859e0b0416595151b0a0ce4485914f1b021acc35d891f29f9360616782c1059654546c2910d0fb636046c59297254e0fe46d08ddf1dab1b5c731c5df0f89377e8d4910d23fe4a9c1fc87db1bbe1f1436891d51dd9377e2e284f71c3d3686a8a910d23fe36846c38ebd0aae09147594da1aa2a44348ff91a90126369478d855723aa3bd26c5c2c11c11247e16084cf00921f743ed86090c2609d497d86851cd61ab414b8e811b5e36c410c8173123d360616782c1059654546c283391216453c88687dd0fb61184307860904ea00046c08ddf099e1b5c2ef928b1b124bec3e286ad07f2362c73591b31d01362e94b82a9066a398c6c591b31b41398ea418e2c9bbf0b046ce4d81858236046cece1f00da38226c0c2c11b02382470a84051c6d360622d84550582107c16782cb2a2a3614886845f1bbe0d6c7318d81252e0cd46ce86d325f645146c54d819b020cdc73e86d325f645147354e63855231746c08513016239cc09f8aaa9bbf0b04a8a910d1bbe0aa47044ddf8582382416782c1059654546c2833508b6115420f86131bbe143c90e85570bf23b5495a8dcc9bbf0b3c160832f08b6115420f84cf00921f743ed82750faa1ab434284cf0a06436405690ad02a93616886845508b6398c74486bb0dd6377ca8b890b229e546420f8ea9080a024c92c82a900ca3a446c280492a363a34357850f0bd2155c7508725231e32f491a82a2aa37000402492b522f646cc6da85a31d4a0fac10c91f2aa333a24a8b890b229e46a43ee84610c1e182413a91d51d22133c36b8d8925f61aa43568e8d1d3a1354752551784ea545aa8ac2cb05820b3c13a89092a2a3a647318e892a2f545c75486bb26023a943ee8f991d1a1ba492288f31d3a1b442978ea10e8e3a52a8bc6bb0dd21b9c922868d1d3a3a3497d852f1d2a49dc3a38e910da63a82a8ac90905960b0416783391c494bee3ee87db04ea1334357868489ab1a442d284d4a5b30ccc2ab8d94a1cb133c73b8eb90fba117c3ed84610c1e1154304845b04ea1abc2878d890d0a3c4420f86d3080a0d74786833518b90ce63ee87db04ea0ce426790e50d5e1a1435986d3125e1ba404387571e073c4c2978f02a1cb133c3ee87db04ea439434286b30da6465c0438ed4a1cb1aa43568f070d7639e4740875121c93c1e49793011e290ce622f845525f63c1c96c832f06b60ce47378e6b0d1a388c2a88e7286730ce47cc8ec6a5b34b647598e671d5e1a347118eb70aa248c46c354fd8d721aec73752d98fba53f436892d90e7553f6a7e95151f323b72a8ac40526361a344738ec6a9fb39bca0b8e6a9e0f1f743ed8275099a1abc34286b30da23c1c4978e790dd214bc3ab8e729e0f53f449786e90eae3c1c93b8ee90a5e3b8a783d05f0a5e3c1aa7ecec31d361a24374875729f94bee97d80871dd94bee35c8087125e3c4ca0b8ed50a5e4bec78154fd9d7614bc75b54ef86064692a5dc065066610d2a40c7f3272d515e3fc93a8a82f1a34908540b88ee091a9f9c5cb0d861ee221ac6bb0869249e23a839d097d244e05694fc887712141b884af08760d1a44dc7251139226624386311f71198618194ba8cbb100c21888990cc2443432e466191362264493910d0cc120ae6e18913105621ca8cad19524b14f4e0768544a7871c6c8c851d1806a02323cfc6c723a119863cf866121110a36021828ca27344e4870536f8fde33c22a5c6310fde191c2a58d7a98cb18bc63253698c4a16e294fc7f9288549c61d694508aeb15d48ce520b86ee45a28e5c3b726d146b61ca8475272112ae1bb84aaa13308c430848a985c222a46cf4f6b88de08f2797cf2f0abd3a8e31393d29d3f1ea47514dc7806a371a732c46b24e10976246825c9aff0674905473788f635fa2cfc46f28151176093948087830f042cf42f38e6e0bca225c45d02161c2c225832889eb01b427a4d15892a345262dc63727e52cde35a929e94bb029ca0b49af80fe4f0a4bbc9af0be225da34fccd10be62cda2acc48f18b50f9e235909885eb11c4a7788588183030417a839f26dd0f8634f8f6a85eb0bd43b5876525560b6c74f82dd052a0f847b685590aae030408a811b0eca1d7c2bf852707ce1344266944d144a1f0c2f043e7876e1cb4a2b8e751cd2167c01643e1a35a0bd606083a5018215fc0b482f51cca1dbc38887170a7a14a48e582da85eb03042bf81690abe046c090811f14ba47a43fc938d2a2e1c2c3b782f50a7a042c2ad860d0c7a299416e82db04ee0f843ea86d92a2a47b21f0c27707c20f9c23184a3056e54565129514aa2f03042bf8e649ed3133c13b8f68aa2748b41f654f38c3a267aa23c471047d4fd6426877ca747511c8705367a8ee08fa8d6c76b235949c62388c38a49b33bc2f68ceca35b4e8c0604a25944e17b45125099a85e08fa83fc19b20fd349e2438d2692bb121c8d643559b36157a061c10523ad030606083990182) (ReplayFast.packedGroup 6 0x350a262c42506721b7c16d8e151a360ce497d92771a761b4469a8a03098910c602b910e884b4bec35986af099a0ce436f82db1c2a1f74230860f08aa182422d8275084a346c694826f1b121b4c20f8d3b1a6a10145018431259a174c3a28a071a621a243808d1d121624143d88503198d174e97d86b306720e643bb8d93280a34c41e28d0d1a3a085497e890e8863183c3578275099a18243ee84611b121f5a212c3390dbe0b6c70a84250862174c7378ee900be1d143bc853d1dc635740a192ea8ba710c470a83390dbe0b6c21286af099a1f74230860f0c1209d46c485d30c921d122e9ce791a5e417a218ce1506721b7c16d84250006174c97d86d30c1e1abc13a84cd0c121f742308d8900fe1a2435986cb08623822365c68925f61acc7428f1b00be085c922843512220cfc4128da51f2637740488dd10d9635ba2e9c6891c2a0ce436f82db084a4bec35980031cde10c477a86d11dda174c4848911221a20946e58d8f00ee085c7c98ddd012237046ae86cb82660c6405f89388ba74bec359868908623bd43688d1d1dd910c692586c4884b4bec39e8745084a39bc774805f0d121cfc77686d1124a3bd2212d2fb0d5e13343ee84610c1e182413a8d890da6109478d873f20bd109697d86d3084a3c4c73e86891a1d1096269873f0e8e247c77f86c50a6221dc6b38825040f00c46cb400386721b2c16680031a42399c75c8de300be1aec1038ec3084a3abc8cb8911104a083496d4425867234841668eb900be1f74230860f0c1209d426686af1b123acc95b860f04ea133430487dd08c21abc6c48eb3067234841668eb90d764a4c75f84250636491475d44258c1e09d426686090fba11843578d891d6650146dc82d7806620d2103c33900063484733805f1bc61b2c1668eb9246e21dc886882512120b5c6fb8ebf280a36e4019820685af1b2c16680031d72399c6f19237221a242435d831b05ae29ac75d42d78d960b340018eb91cce378c91b8871229e0ce4690831b06323aec6aa82d70d12399c6f19237221a24243d786bb144e1b94478873f1d790b5e018868909b1000e36582cd05ae10940018e771be6017c362820b10ee209421892db1d9d10c61668e770d8a21dc412820b0f5e4bec2188d93078a241a218c2cd1cee017c18c8d630062022409a81431b2a3bf42a785510db9000e36582d7084a174c21887451aa239e4344873f0005354621886b7084a1b1488689091a3a1d147144431884a1cf41cc84310dd1247e7398e6b0a5e39e2218c909121e2444886900f104a1b146ed805d080e082c21892db078a364c73545d385ae1adc36584250f5e0b342e9891f073235446ed8e7d00ba082c3b587631cf21a2437287d1122250144128db10066023a6a8c5d31a5f017c49f491f8ba61d1400186891bea247c73c40038d6e1b8c0018d0f80be2492001c911104a24244228ddb080e082c2e780028ba71adc39e87451a1e39e46ed8e7d0d121d3c02e820b0dce242448891a9104a174c96d88f11cdd343e39e87450d6e017c049910d1212247c9228df48e8b1f743a2491f80be024c886890910ee209435b820b120e0f14492808f1bba4914343802f05460c6c18c8d6691e31b4c97d891e884b0b3419c8d2f1a36343c2128d51140634d436988f11a51354691b910d121221d446a84050d761b8c32d85cf0f71280e3ee873d0e7e34c43a2c31b28f9109619c92fb084a349216bc6cb059a0ce43a282d71a5e346c6878d3b0d761bac36b910d25f624248cb8d2485af133c3ee84610c1e182413a82d71bb63a1402e820b0dae362497d86ad1cd6354474042d780be0b5c35986d714063c4216bc05f099e1f743ed827525f61a1434386ad1b0a1aec02f82d70dce379c6fd88dd91ba242a6c2cdf31d9e3c3c1058d51806e4a3a46ed14f24b51d1636582cd08b6115420e83390e8a4bec79288dd1aa234bc68d8fc71a49354646e8d851aa123763ed8df31bfe37ac6f394fd0f8a171446e84f69b0b100c1058d8511de1bac7734d858fb621d443b8847104a000c04785c5006e1f1476e4d519cee376c7378e6b04161a3498e474586723c9436582cd0d661d1473b8d1b1bb639bc6a8820b1bba023c6a78033063236c4a028e811a7f4c0469f89088e8b1acc19c8f250d960b343a286d11e2234ec501cdff0dd6082c43b910d104a24246ee808f260235bc0198f1d063250146e847458d660ce479286cb059a1b743a284031be637ac95b8a029b0346a495047458d664a9c8868909059a36043a24d1d8d1234723a2c6b31dce3bb43a293011df61f1c7784d818d664a9c8868909059a23fc501cdf31bf21d149808e010f8e37ea365c33905b61bc413a845b08aa107419c82db0d461b2c3ee87db14061a12513ce671bc63acc4788ec294071bfc3078613099e17ac22d8455083a280c51387b71d863a142018dfe8d971f743ed860f0d961f14a0986849aeb0194724491f8a9a3b2a26ac7bf0bc10ce61678339123e1354773491f86720b3ca8a82c1048a39da26ac339059e54548868eb9058239dc1658e9909aa37cc3ed891f1b2a0ccc0328dc3054e024c35983f91cc63c4248fc2cf05820b2c19c8e9921ca133ca8a910d1d7239dc3ee845f08c2183c22a860904ea155c1ae8f0d0a9e1b0419a82a9123e10146c48f10923f3c347678e990c12184c35486ad1e12)))) (q (q (ReplayFast.packedGroup 6 0x358e3d687d89abb126c9844d59897211441914d55a35a45ba490c3a7245d20de4908837021d354630284b29a3b1ad468e498b8fde262a51cc7ef14b128de51c87ef146d353e52c87ef14a5215e318848d10ad350e37c851e9a6b23fc8164d3194b2159c4b94d2f84e209cc4054d2b88e6515a51ac4cf099a1bfc0598524931311cc25f4985891212b24b0c985146a290c2f9856712c226224c2c5ed0be228e44c2856712c302bc4b04d0f8b023dc2531d2ad14c5198634a8660968f2d1c97f4089826a0222597c05b027a023202ec05d165d343603080351ca5342634786e4965f00d4105808e94d711dc9d44a2994523efc2e79044945317342e58fc2944f1a54a77405780ae4a0407c8da71b25281e02184da927f16d46f1492f8c9a1ffa48fc05f0869243e8d99143232d23a603392a091bb1be47b847b1841e23a2362c3f90b8a17e219cc6b91be10a6603080330422023a043c7dd069e1b52001c7b10d8a0a6449f8003057e0b0c13a88bf0d520ce4043474580ba082c96d43399c4a1d1446e8e9d06723a5246ec13b0ea23bfc2a78d988e8b00dc3a286e8810f09d400188bf0d5a1aa43628299127e0afc16180871d323a7474a890f06731cfc2a68ea0810f09d400188bf0d5a1aa43628087053224fc161833911ba281c4978a271452247c94a854d1d7928a63748911104a38846e94a079dfa3adc77f8def0ea24b9471048dd91ba281c4878a278ea21d242a68f12940f00dc75c8f0f042e467c8d9490f806e243c75f8b2f236524e697280908d8b3864043c087000609d43624299927e021c00182bf058609d414c86ad117e3acc7738e91028e1d5c487c6e91222209426cc21701210a6649f8003057e0b0c19c827509b20a643d886db117e4bec3438939140e1d3c372890b1222453c412890f1d5e3a346f381471c41281e74c8ecf1be6051c01b805d238524e62b288dd8a524df23d8c0871c3d0a66043800304ea0a64362c6af117e387a14cc6c509b224fc00182bf11ba1aa414c82971d763b4474e8f151e0e051c4858911229e209449c8daf1c4202442d18dc90f6237d246ec6c509b224fc043800304ea22fc7788ec7123e4c0245fc7dd0fb6133ca8646c5810e000c16187dd0fb609d47738f09099e1b6c45f44d9927e021c00182bf05861f743ed82750d664bec26c86c51dce3c2426788bf8d521a12362c00305860afc043893f0d664bec19c827509b2281c45f85650fba1f6c22684550d6e1ad451388dd0d521a142678eb30a463bb4514875f0d89237678a88dd0dd1289e0438003057e1f74230860f0c1209d45134a07810e000c15f87dd08c2183c3048275140e1d5c35b8a279d223aa474e84cf0d523622503c08700060afc16187db1d323b9c784874d099e1aa4a168f0c89b313643a9874f1d31136626c88bf9d5e3b3c7468ec70d6e051c76e86e9122220947108de70bbe280a26cc657006e136445f914f11a6242c3748e99028e15a2043c3391a26021c497c00305863892324d251011d021e00182bf0fba1f6c35c8649099a1abc8e684c5248a1ba44978a07010e3c0a503ce9d0a5e3a52497c7570e8e3a82324c6490eaa3aba324c06123ee085c3248ed900060afc74686b900c213cc46788cd104e24440478ddd125e00cc6ac8ed11b7a0fac45e4a038fb61b6420d87c48c931ae40308648929b242c374493f8672344a49cc68d24c5247e485914f121f00dc8d046a38a5e417a001c6a3000638923d8c20523e51a8e37882750d461f743ed94490d091b5e6bd8637276d1b1625d8d2b1df5174e36284258ba621da196c7dd0fb6133c6db40039c2a000c19c86df05b60cb42128d1b1a4a1aec346894d1a521b5c00080651a121d143718a030aae34d23a2c90b0e03453c8d046d78672253469486bb0fb63e64484910d01264a9c69d83f91da9109619683390dbe0b6c212806123ee1ae426286d70dd1131603092b6884b0cb419c86df05b638540018275098a39ac02f84250d8a443448486bb127e1b5e922873d0e8a3b42212cec70fb63b7421285df0dae1a1c3e283f90559131619c86df05b61a34262914f12161ba4373931b0e7a1ad4a7e87451cfa39e42a6874f1ce5131670a84c50d1a1ec4412891126361c02478c21725b51ec601b8e15098a365c380d25b1d0113163468037098a1adc365cf9b0dcd1316356868d0fba1f6c230860f0c1209d436584cf0d0a362435986e7121624448a7882524c613142d183eb0f591b2e34680371cde4c6c48885d3904a365a262ce851ba2017c10892da884b1f74230860f0c123b7476384cf1b110cb670a83390dbe0b6c21284c50e02174c19686cb006223c4344868b1e2a1ec46cb48f18062085c91947018ba616dc38046cb8d961a243458d6b0a7a3c52365ce1506721b7c16d8425098a174c8fc832d80c24bec36580311a9e0c64a028e810d164a4c48491a924ce3a143688e7d065a14c473946cb842e1b2c919831b0d16501474045d380c2174c6d88033253a1b2c3d8c825288a1d122e9c21700c24bec3d892530066174c6e2853d24ee37246e886890da2169c6e647b1842e49d429885d28e03018427692fb0d661abc36f83390fb64a043d685270b020f1414783eb0a6214bc2c185d30d96085c047893b10460cbc80786dda5720ea2365ce79042e1a249194649a3ea4c022e9c0310066) (q (ReplayFast.packedGroup 6 0x1f2c69d440580321ebc202841f13d6337a196ce2507aa38ec16380030ba61dec72c80031c7e017c723860f0c12184c9908e4b0d420cb472792770f963972196c0031c7e391c22a845b0f960cb420f8e5d080a28022e9ce2507aa38ec16380350ef61f2c2e989071d8632ac7424907806a24bc3e585d30006116c22683ef1c2a085c4f883d1120d174e75f8e810ba63c724f8ce8107a24cdc4f88e6b0d420cb2497ce15006a24bc7788e6f1957428c4328d96925f00d40308dc7103e20748bf91a92146493c3e58f1c8ef738943e68e3a8b4b085c9d243d59c4a0f543ed87dd003253b466f43d59c4a38ec001844d08b60f543e683ee87ab38ec71283d500e21f3422686090c261694350804b09d624bc2de45a58f9a1dec30986090b72386471885a5192d0f5671d8455089a12e430786090f960f543ff856f0c992b262168caa8ef70f143e683d3008e11343e5877b00e224be10c921512ce02d23bdc7cd08aa113425c860f0c120f543ff864d059211543bd844d0972000c4978d311c0924be309860f0bca116c22a84211bc6399c761892f081e173c0ac8cc719660dec5644d3187a238c23bdc0031d12390c1e88ea487ab184c30785e525d21d943bd855a87a7000c1ea8e471cb20f4c6d643d5a36a0f441ea8db899bf1bc4941495b800639741e78dd0925f117c22a835b1d86361c7448e670b9e0ccc4ad415d80e202d40ae83a5074224ba66cc05f23a12cf635b92b495b71a3c1564435867e019421a43cd879a3b144574a6b80061a3c3458e5894b31ae46844a5380063812525c6b51f611a4e3a886930086290e18194229473172c6774a3582b643220bbc177225611142594a23890e11ac30e823f109a2b6c96f49fd885e372a4b5c54712d6150a4f4c37b0ace3ee2225c01906520c9405f91728253006424e82eb076e231409482350896525401694df296526ee22b844907d9265e00c80dd29ed263e00c80e524dd261606c81b88aeb2ce42ba422780321aa4a1640058032089c0024677802a489a2baccd919be17bc59e44d186ea45a200cca350031133e175867680570edc98a4019803200ac2ba8d3114a500ae6c0802b0032355a015c98f0056133c26885f113fa292c233842f0c5e122425688ad21ea22a4a4089bb0f5e479a4b9c71b1d250d86175838506c11a062338680915343e487a90df1a865202340c42f095919de250934a80570064511402188d6261200cc0190cee0e6c2ba8a53005625cc51c86810c5e00844cb88a913d11a0634085751a9d27a64dd89e91a9a0dfa4b9cd050cef19dc4b9489b8fde226a33bc01921d228e400c834d0ced1d6e1b984930eb528e63408a588cef15d452985670d0228e4a79867713d128c630e89d18fde19da4dac497213926663178d9e8cef124c44d4021803211d49e380190cee00846aa499789320e0c49e4927a012418c19f8f88915303ec01589e923723fda3e0c49b124d1a069b580188a471634291467d87463a5a337c17f047918ae3178646899b11c4a1240199b86006225fc7f90df21f5a17ac4931151009e090835e8033133c2668a310032009c0578520804f18ac01584cd099e009c3e08f8c804f28c400c866f0d02133426886291d46446c535401993a200ac26784cd1f1a265c51882f50056133c8f484cd0a82157c9568a310042006401380f9026211dc24c84bf0cf9148e37c878885eb133c015855f01f643dc95684cd018e15d452993ab02a2148c4c786f9148626d44cc8de90c3a0bd24cbc73d0cfb19f433784cd132e00ac26791e88c5719f433784cd0c55343e37d87888edf11dc9c844bf9a1e1dbc3b984be9b8715b4518498b88be262a015c02b1b0315d45294a6b8f5a4a7a520c7f914d528363fc8926933f1fb49a648dd9de6349a151c2a305b900ae01588dd21e634c246ec8dd00561cf426784cd133e370c6ef94ff0ebe36024cfc8dd0e4213343178ddf133e187444e8647086e125424788fb13762834426823f047a031c2a186050c4a444c5204d81a1964334869868d0d724b547d78909000236026efc5710055376e1ce913a9a631fcc51148dd8056159446e8a30946f121c9054a25890a12ba4cbc71f0a8118ae3158dde9317000c192497ba63646f4154423b818e08ea4b0c477278d00ae0158a310cfa19bc2668a248c571c7ca7f402b8cfa19dc39d87211462099c2ba8a53099e1334268856d0a4234c409080af067a40c4315863d1bb6457c4cb802b131617cc51b402b805600840fd857514a6258447c90f51f2e4efc4bd4d319a9e377c5298deb1a6241426f5c34d0ffd377e33e866f099a1f0438f85449bb700ac00c84cd09a2507c53281b89b9b121c23591249b97349c87d94269b8b18742358898946b28d451849978c3a186c4cb4dc3899a1d9c3ae94fe829b12440a64dbd893e078484e4db78f523a9a6d7c0ed1dc1369631480ed049d368623993849b3318a49c94d958c7e53826c7c0af0449362e899823c948329040c4898e9acf159c3234d43838a1ebc2f34a258ada359ca7f4961944a133c26686470aca148451284cf099a15946a189609b1302bc9a84d579462288c6ab8a410be628d44c74d57899e133426887a914ca355c2df8605133e05fc0d790e1131e212c2f890f5149617843d78d858c5e52026b7c6210ade46722baca310c4215d26b3d0e90e3d) (ReplayFast.packedGroup 6 0x4c6249cd103267e24e26ebc59d03da17926e9c63101850c46066831127fd374623580cd25ee511a6e7c7f30d01372627c81b6844f0bac1ad911d044e0c8a6e1c2eb01be049c0624837906e1caa6e0c46b1b1600826dcd0f921bd32f626e8cbc9b6b242c484917f221a469400092a6863f00d402f8f01254d0c5e18b831f08c50276054809d005936c6943921c9b5b1f0c0f485e6924b381470186870d1a0cb47f241558b5e055412f91848bf31a249118925055a3edc7f983f900e205cc2fc84f50bbe3f9a6d4c03700be470a6c3c0bf009a00626c1d1030ceb111412646738ce60edc33a866b10f1232602d88c89b034a5c8e4933a8e0b1c1436984ee8b67466c2d987ac827b413c7c4813d1e6535f60a490e3047d35c63fb8d0e9ad718dc6a74d5789c203cc2a14d558ade4b426a7c49521f243d41bf87e901f61c846b64d4d83b607944cb473f8d1a1ad439f8fae803300648824cd78032335a6a1c0192a0134ee00c8f169a7300649af4d3180324b5a694c019268d349600c94c69a43006484b4d1b8032537268bc0192295337e00c9498998f0064a324cb3803242a2655c019247d322e00c9146952b00648d84a6b80325032529c01928c5292e00c947494730064a394a1980322862503c0191cd1280e00c926a9403006485649858032447a4adc019240d048e00c8122927f00647af43b380320eca49cc0191b05241e00c8d7091ef0064a16476180321d82479c01911ed22fe00c939890f3006473f476980323952383c0191d151b5600c8e748d970064a0446b380324582349c01928291a1600c91628ba700649c545cd80324782277c0190d0900b600c802c88b71aec02f868f006a116c95384ef011e10ac842931a89df1a3c924445b8d761a3c958441b80be4cac66c44058d763422196c0750a1e142430885e8856f04f48dd415d8eae051c49c4087810e057413b82b7117e1aac001845b089a0fbc64e8277117e1aac2e98a52856f0064043815d04ee0cb436f80030fba1f6c30786090c260adc72786b9080a13bc1e285cd0db21a14479868707a6484402a8909235216d4a1a84f71bae345c02c806723d6106c0b982191afa048c8b645cd8c26000c30786091c9e101472387db0faa1aac91687ad1b5a168c10a87070bed13be0ae82b70c26000c30786091c9e101419680870dbe113422d84ef0f5e178464c95130fa913be00c815d056e184c001860f0c12393c202832d04ee1f743ed8e5d0db21a1434384ee880b000c2e285cb0b9a39745018dd6856f0064196815d010e09dc00187dd0fb61134307845b0c261a3c20286ab245a1a141f686b30db21b9c2f0890b22fe1a4c64c828b056e00fc64587b71ba11a4e00c832d0d1e05743ed87dd04ee021c20286ab0d0a48b436c8693152a3acc1e78dc08d27256c761440580320cb40ae808704ee1b7c3ee87db080a1a9c34286d90fa91016196868f02ba1b7c2028ebb1dd23c5435c921107a2242c484917f23521f5414585b5000237d427b85c514051016001845b089a0fbc196868f02ba021c483840507a61ae4908805512162424488917f2352209414485b51c2a006413b83d11b8e35ac6fd8d3900fa05cc10c802d130a02d2043c15d065a38ec0438a531c321a4c75986b90d1e1d5490892b51a42242c4848db90d6e46a449f46938d1e4cdc34986d50eaa3bc4365875fa29e36fa36ac60f0c2634a469c87c70bc228e469d46938d26387a365c90b1d361f1c77a4693a0de4cdc34787db0d72389c90883c5121624248a791a9140e16d42d186cb1b9e1f1c3d682c50d4a1a4a365cdd30d6f05cc10c80470d91021e0438a5287ab04fc087408782ba09dc45f832d1c760f5435b86d50e7a021c70c8043266e1a1c3af86a51e321ad4365475f9c5a1cfc71446d584ee22fc35b86e9121624448a7917f104a466467982c50102366c36d877f0ed643fc1c683a522de1b54692821700ba2d2c0f48de68dab115422d86132822252ca7a948510f236a235bc6871d5e010c35b86d50ed63af435a8fae8dab010c67986b78e7a021c75e86b50e7e243c75d86a51d7d0f560ae832d1c761f7435b8eaf1d120f543af873d0e921b5475e475f9d5e292c50086090ed21d7c2a04a4b8fba1b5450043d59d12117c22684550c12459475b875714021cd41ea4a0194963af235bc32d0dbe000c16e832d02ba09dc45f86871b361b6c71d8a011c32010c535828b22fe242c8cb86e90d6a32ac3d386b699573a9478c87570a9a3c12535c32d02ba09dc45f8a011c32366c36d8e3b078a38c435bd06f0d4a00643ee860f0c261f1ca4c85e514d61a4c02391f28d2737246da8dd10d6e1a4a535c6130c1e179410c8da894034cdc70c415d865a1b7c001815d05b127c6344843493d71a3c21a492f885252920aec32d0dbe000c0ae82d487ab12e48ce87fe82bb0cb471d860f0c120f54529868f125e05743e389eb1d0a399c6d886b7230246624f5ce150c12183c497815d14a63f3c6d4492f9c12294c70a8dd30d1e53921eace3b0c1e18241ea815d07a6241a0aec04704320572483c00308b611341f78c9c8ef735bc3ff43d5865a38545358e0929ca374a196ce2507aa0b4419645d39a623852202cef107a23aca196ce251c760f5419682c7080a1f3469c44059a36000c68b8d210fba1f6c226845508b61e6c1e883ef080a))) (q (ReplayFast.packedGroup 6 0x1274222867904f609d410c81e907da142415384051e963cf47a78f45079e4652202c017004a3ecc07c42a782661e5c13b82751ff23f7c7ba84351f39024e09983e9092e12741fc849f0dfe50841d4873d080a02cc3cb827704ea024c7fc8fdf20023dd42d386e91f3a24242fc91a90a1e23a47fe409382660fa424b849d07f2127c37f942107521cf420287970126143c15388e7207d0a9e35d86e91212443492c92a700ca3df2049c3f907d2125c24f849d02661bfca1083a90b161cf420280b30f2e024c35d86e9121244349538065228a3dea049c017005209d41fc90251fd63e0481a86e300ca1b244388093054e416408287c30c1325dc4d845f98e7a200403287c90a3e1de430485f8900309dc00b802904ea3f7c8008ffb0d9225323e4c67904ea1aec953910d12121b946848924880b09dc13a87c880d309dc00b801f004a02d4125821901f23d047a38f3b1e9a01a420292051e920b447a947c985a60b6437e83a88c13019456d45f984ee09d47f18fdf1fd63dcc7f680650bf110d61e7843287d30aa4003813304ee005c13c827b004a0fe420f841d086a03e46a48d4708c63d2c13a8f45002e1f249558f530b4e3cf41f482192429169e1e79199042a410a21ac27704f6107420f8007026619c400b8279003e1a0c01283f9045e1f2495584351a36118c3d68609145a09dc13a84dd0dc6169c7fc8fdf1f3a41bc7fd46e3a04a3fac81a906f1f4d169e35d85a309ba169c80f8fe51f9a3e8a304c5a304ee090c2db8f471ea63d3435d85a7a2f6481221ac277002e007c13a8609089a38147048e2509661a3c35d8219016a0ab48a28d9d0a1e3862154c0070266005c13c801f04f609d40128f571c5e40ac7188ff101f20aa46a184352032169c23182431f520f3c4e0837513d9169e13b9007093e12743cb84051f0d10d60128017003e04cc0038f5701f2350c71882a904ee401c13a8ff1205638bc13c827b07f2169c1d484350df6127c82b84630d76090c7e68fa88b4f09d47f88e311c5e09e413d849d08c6090c7d483cf13f110d613b900704ea3fc43cb83a91f0e1cf437d806520ae1a3c35d8b450dc510ce4d2810513a510164a8833313a90aa6117897c800f001c099840504a21e5c15480cd0866031c00b801f1ef253a409a81051e5a26442b68dff016910164db82310c82444c15480cd018e266c33f86710c524bcc21a824d089a16c42a185490ae21c7a154c4330266001c4de82a9093e26843cb81051ef10aa6003827708663fe413a8fe30cfe19c413d83f9083e1074154886322fe4434485925920424a2c202871f0b4d101639e86fd080a4092154c03b234a203434c90250f9240aa003c27508663f8c13b8ff90cfe19c413d83f9065e12746bb841f000e21c48bf82891002409a003d25905520a9c81086bb000e4a2c81285151e59200638f827704f20e34a10875d06b91db6059908c886710cc4e645a7937a272433f867904ee09d41fc86ff0e761c9482e8fef200a415434a86bb1b6a1b9a219c4330b4e28b23b1c309060a3f822d3c0cd018e427c4cd4435802e00a4314893688670fe470a85a7086a09dc13d841d0cfe19c43b689750e3e04cc00b801f016a1594066867f0cf219c413b868304ea1cf437e9421071a0e8c3b18777100210cc7ef8f730d76298c7b3850f1fc920060998017003e02d42b280c720b6410432988010c8a03fa219c5650196031c3478433121645fc14590a323320f144c944338dca10cc35a90649003031c00b8029037e4bcc40049938ce2005c0148683208206fc3d68fa892eb38542d3827704f610743b68565018e19fc3388fd9132a1c7a3b6c0c70eda25d44c98fd9132b1dcc955499384ee09d43bc82d292eb19fc338871e8edb032c099867f0ce2005c00f80b50e3e09dc00f802904ea1cf437e94210ef23ffc7f490490d1e1aec7d7903309ea143c81e4435818e04cc00b801f04ea03ec09c8137026a25d43b6870b132602d437e843528421de47f449939e561de47a84975827204d409b81330cfe19c438f876d84ee005c00f82750eda0c247f08fdf1e523fa403280b505a214647f592051fc920064c98975085e26523b6c277002e007c79890152006412c05a82d100ca14648299205206d169e063813304ee005c00f8275088a125c24f849d0f2e169c09c8137026a1db41d482d3284241e428e80b48edb09dc13a873d10023f847ef8f291fd20b443bc876d1fd63fb44f88fee90030c2413b8017003e09d421a80b529da344c16c44358e7a09dc37e94211002400c829904b0d1e10d43b6905c90031cf43bc87631ffe41244f5904c8b4f127c24e8797092e09dc00b801f04ea3dcc7ba830906023e0c7bb83a91c3e1de43b192ab1f023dfc7c280b50d1e20042d38f7b0a1e3df270ac0cd1c2a266a70fc497093a1e5c1d487731f05344e6898d111e6244dc3b98497093a0ea270ac0c704ee09d46ff8e0385b2380637f8a2c9bff09dc13d862925e6093410c8445083925f624b8477226d25d64ba80cd12f910561d684149bf710a4a1549038852240a6fcc0a705220b4a6fbc0030fba1f6c16a9421056613ba6fac7c324810cf631e84f90679317e62f82569be7121c1b79117018537c62b985469bdf1c8444e4deb823e4b9a6f4c4a1023a09826f3c7210abd378e3ff901c9bbf424c2af81c50e42) (q (ReplayFast.packedGroup 6 0x107609d841c8a3b4bb45138f59094f14f482f42ab806a017c2538f890666232440f881d22fe443451382ab20be195c29e90911eb1129e01d90450a9e155c82789df20c5107634d8da8880721ac41288c882b31534831403b894e1b1c036836704fa1b84799803b209e056428e8403207214bc298905f064e3d6420e82891542218c88691ff0556418c1b98767187d100e3708f3309da100c362902c8dc300d445d904f0dc23d640a09260917700d40a392608dc314c481c8245117636fa253d0590d1e47e201dc03b15ae4162143c31d1c4500ee01d8f59048a218c45d8dbf2072146c29e905f0d2a289c181902d007e0a1c7d583d1245a419a01dcf9120c6348c81c851b0dc23f5c01d8367144e48ac82f90670eba1f3425346e18d8e056c82c875920d61f34122906710c648aa0adc7570dc10566363815b02b23d647c48301007620aa362c9ed0d8e01b435b8871118e4a9c362879e866b0cd42018071016a08644f6902c8807411469a8fc2866b0a9403a80b5205a27c47e1842308062b1419a90630a9a155c827813f1f110cd61b382a50e420cd44f98c5d209e153c1af49f39f2241144ef8f3300ea1d343608133028a3d6402289eb20723ec482c8515016a40b44f88fc321121d7c43849f1843227b68378faa93d70d9c13e82a51c6a38dc34b82d493bf051c66c91c92865276e8d4879e93ab3eac35b890a894f40b480d906b0982129c66949d38f7a0efc21049c98b2e46124e0c6f7295126f61c3911c8ceb098c13086050ce926c61cb937a93571fcc5a049a7870a0bac56e49a5998e356a4d1c7c320e1082623588ad115e43e442690df041208f24d0c7210fc926562c493d2929b119c4a6493f893a24fa156c62505590c5e0018316932718a46ab499188ce27f24c5c473283925f621592708dc70e7c371497b8fde26624bbc63f1bad0a3634d828c902f114440b4975889a262a3f1c7151db51e0e23887e28bab11c42ea443d887a1e0a4a8c43d297921e624e8878929b120c853493fa8fe294a492c49d1495243623d8cd691cf281c69c48b188ce22c2460c48b23b10f8634e83e0902f117c49f48018ae618444868235046614144cb802d09ce469a3f2c5731f951f2622986108f2f16546e4477981f61d8e31e94928eb7121c26846fd85d6393221ac36b08691b8e077935a87a70f4ca1346c986ce0aa2341c37f066e4efa25ac683096a1b240fd90648d931a0c25a849b093227944db934d0f2e25bc0828f84896b1dec25a82a883f707ec50f46838cfe19e48e982a88b8300ec2e091a48c9f121c5b38eb08c770dc488593c087b710a41d683da8c1b11ac24386311b8a12bc09c90a08c1318bc3ad45f988d644e22d0c0c101fd162e24487f329f1161e27c8db08a13159c44d44359ba6041440b427b8e4a4c6213cc27904f638ac7168462886713ac2a042fd845222b4457889f109a0bf4a2343d3915a43e487a83d2883b1d8c7a283031e9110162c092c287e718c480843e988d650bca1443d386fe522c9df43cd8c5e1fa21dac2e10e4a0ed21adc0cd04710ab62c08eb485533804a1042a7823a0d6a135c6210b0e18ea121c7ed0c9d07ee3f88a5483a33b0437741bf8f6e4dda049c6fb284101a60f485c28053202c4f9401f88de1f92003c1330cfe19c413b8017003e09ec13a802507f2001c034879b012600a40df841d03a20fbc6a183f308e603e410c8f451e8e02d434c81fb0e3e3d544e683031e920b441d48f53065e1aec4bd41fb8d321cf437e8f530dd20ab448580011f91074601489f8837f00a4049808500d21e6c0038275092e127c24e943f13da269421989d313820dd44608f428053024c034879b000e04cc00b802904ea00941e281d1016609ac07c862903f6090c2228405037e13749ac424384ee09ec3e1841e83f704cc13a800700d209ac04981d10f36005c01280f90c5202cc1e28277003e00a413d856d054e090c0df825109ba16e40fd85410c1a480c211895f1b764cc2121c017004a03e4314822f078a00a46b782a7048606fc26e85b90c2644dc24f8608854f009400b80f90c5208bc13b801f00521a0c13d83d3080a111420e81fb0c82185c74185a084d73d141e88f4a83a3024c0998277002e007c13d80b514b626ac099801f04ee09ec0498017016a296c15380fb00d2074410c826b093a107c3d782750f3609e415482d10df61f2c1ae92170aa2194c0818645262e408a154c7d90fda3792153c27b04ee01a40498133002e007c05a8a5b04d609e413b849d06b6024c168827b003e04cc00b80b514b601a43cd87d90fda3f6c4d5426b84ea04cc3cb82a713b604144d541d184ee09ec0498133002e007c05a8a5b00d219e41358275083a480c24b8797054e0aa408280fd137a27542e183750a12277c1e683d104fe3fe47de902103a241b21e6c27507990aa613a8069026609dc13d92030f2e107424b8481012626844d389a3151e170c15483d1079b3f840b5857107510aa67f18e11079a35a2153cf7907a23dca049c27504ee380a034c13304ee09d41f48497093a01a416982d90df60ea2034c09307f2001c15483e9092e127c24e81330f2e111433c867104ee005c00f8683004a02d4153821f0b8648b42848069086a03e40d387ac886b3d1c7a58f4f11fe3d02153c0930266005c00f80b5040a0fe400383e9093e) (ReplayFast.packedGroup 6 0x46ac4669074807f084c82280330b8a024401f8ff31f564a042d1902d042a17dc16088e513b64022019c089012200cc28c904f0426411401f81551fe5096e8ea900882ab41643ab86e912120b0412290088067084c822808920b21ae4048803f1fe61abc13a80331f123eac71a8e372502168c312825b0b7a40b410a87b11f860b04804806d125a418c16b8d930fae0c0c5a580ad11d60552181c7a10b460cbc1a687691b661ffc43a864310050b5e8c7928084b700fc7f99281011216bc3ea4213812200cc7c480891c6a38dc2aa92c90fa90246799808920b23eac109905f0d121d4412d90630d6a0244822806125521b92048c08920b2096c83186b50426417c3a8868900663e247d5854f0dca413c48888250121096e109905f011241640198f891f5640b42e086b913020a62109c0331f12022482c8fab0426418c81682110aa20d62109c08920b21d249728fab04b602460a38091042240b201fc0331f1202247d5803f042609f41b382dc8427416428e917f1216084c82f875105ae296482242d7a0be41642ab8334842700ec804868f1c6a38dc353852f209e388c82286db065900ce0198ff30076402404490591f5600fc109832f066e418c16b905f07820c0c79943c18cbe0fe4816808920b2169c7d5430380663fcc7d5803f0806289a16bc0331fe6022482c868f0a7a10747ac421385ae3d6429e821320be41143a88a270606219c8bf888f12160df409f904f0a9a0cd668e906285af1a3c20e42138d721a3c29e905f0ea2290a019c08920b23eac10980331e660b0416b421384263ccc16082131e66022482c82d7a0120ccc94b887310ee443448d88cd12120b5c04490590d5e38d471b832d0da6418c3a48b368427022482c8fab04260c161828335208a142c1acc15d209d0cd699d881d2352016c9504305a67620748d48d81201238d471b928101160b5e474904484b714bc827408b8c22366a044cfab1c6a38dc12d8f890112406c04590450d2e3ccc01982d7201200ec7f982ff00fe3f0c722902c85af38dc71a86971e6600cc040861505fe01447f98f59060240b410b8dd510ca4cea045c0892036096c7c48fab0116413c2988f5900720b5c80485311eb202e409b852f20be4a14416886b05860a247f942d78a623d64363852f20be0c14415408b8112406c04582c9201200ec1678ff281173eac044901b04b63e24033813f0116096c044856502ce3ccc80d83591f55022e28d8f330066498410990090116207c40e917f235213cc32b82c3205a422c7f9408981120b44799408984b63e247d5808500b600cc10982cd205a08947f983cf011204f40458285103e41148bf850d0516299c34a84a702c102267c4805b0a623d64044881f22fe0a24351428580b6022c40e91a923aa0b1c804425b9f56096c03b806f00f601e47e18f33208a0b5c804425b9c6e38d412d8ff305fe0a148224307859a406a17fc50d22321844940428584b63fcc1678f33058640247d58213006649d212dcfab050a4024163901b05fe413c298854f1eb24114180803f05923ccc0a08061205a085c12d42ff9f560a1480482ff058e406c19a830706b302140a38213044a299a19acfab05fe0b1c80d803f0a3614347999045028e084c030933518aa198440f906320be45fc1ac875d21ba40b45308a6d06da375217fc2c720360bfc183c2c91e650bfe0998565007e02141098169012214f440f905f22fe289a142c2ff208a143488c828520590bfe01d901b05a23ccc01f821324e90aae363803b20360b44799931f02ae416401d901b05a23ccc8168217006a017c047881f103a45fc851906705fe3eac916850d05550bfe0ab90590076406c81682d11e6600d402f8217011e208c807881f22fe0f3c6ea828b05ee195c34a893b20be0cbc3b986dc8557091482242858076406c1688f33006a017c10b808f103e45fc8519067103a46a48868e351c6e17143cf90450a1a48b42ab85551f56418c1e786c10516422434a8fc320be176441f415782ae3d6429e905f0e9e0aac799806f0076406c0a980510d761a3c372890b121245fc8868245208a143c05a902d2332422414242ab82ae3d6429e905f0e9e1aec3478e3300be00d46a5891f12162424488917f221a2094406828b254e023c18382ff075a122c43d8897041a10520abc0fb007638cc0ab8f3300be050c4e3841a82af1aec347803b203601bc0ab82ab208a0cd4059902d11fe3f347e18fab02e613d219ac04b016a40b435d88ff1f9a0a12155c04b0076406c0ab806f0d761a3c28780b5205a3f34a7282859f5608647e1403b850a40e41558f33007627ac8224285850a0f048274285850a3e2401d90450a6e0a147c482ab1e6600ec82286c10e9a348c7ac804502a23ec482c8515066917062ab90448a6f155c83143c1850a3e2401d854f20890a16021803b208a01942e08f59050a04fc29b904e850b0aac79985c11eb201140328333008600ec82280750d36413c2b590590d8a1b84142886310ce20bc44783d506fa02dc3a9875920be41ac364869d0f9a1c141e0802c8dc30bdc1818b0920bd1b1601d904505563ccc28a80750d9a03ec797469b8b823d64032803b208a14de2a6906323fe21c48bf8a270a6e417a2e0c69b083b0c0409b80b90b810aae15590390d3600ec822841d1f12153c82781471b51)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x402400e903905823fcc040801d2072017480482c11fe640b48378fab0066416401f901b07fa366c039805f0d6e08644858a350dd21d5c827405f803a40e41608ff3205a4cdc833803320b2010c346923d0bca166c02f890b22fe289c145905f078a4f8202fc03320b2007481c92950dd2418c3a8876120bd00fe01f805d80ba3fcc165901b00be411404692311f1102360199059003a40e4346805d1fe60b2c80d805f208a3d8c83180610aa2413a030c03320b2007481c868d050d017e02e8ff30596406c030805f1f11018600e903900664164346856b00ca413c498815880bf01747f982cb203600cc82c86bb003a40e4346855720c624c43a480011f5d017601990590122242c00e8f99207100ce02e8f3300660184804405da05a00cc804801d207200dc21280332012007481c803700ba230c4138d9680bb01747f980332012007481c803701aa3e2402f8fc31c8a0c1a02fc0332012017c00e9039006e0354042808f208a034c2a6813d011a2074417904f1f1201747f9807f0276135c7d5413b84ea00cc804805302e600b416680b720360ccc1ea40d5811e411402e8ff3006640242ab906328660c1a047c05d1fe609d4019900900be007481c803711de36cc92c8fc3065e0fe406a88cf104e0a64047808d1f560814099805302e604ec4ad81f8827701747f98f8902760c1a06ac03304b5017602e881f0123453c04840d3a012418c493909a812300746df903880bb00cc804801d207200dc6cb4033803a40e41618ff300661d7c40f403380663eac00e903905923ccc01b902d058e406c1618ff304ee232402e8f891f86361c040cd231eb100ce00e903905923ccc01b902d058e406c1618ff304221e3c435882526763e2414c90450a9e204c8278f33028e0b1c80d401d803a3ccc019905901020b2480440818066416400e8f3300c30b44167901b00763fca019c0811fe6007479980910a32413c03090450d7200cc0698909235216d44748fc31f12055c8048277058a361c80d815b1eb1034e0408ff30d1e0184044d21120890206048801d1e6600cc04090670b6e50141f590e9016606f2040c061208a1ae40408d3f1f85020600e8f3301020b048044081803a3ccc019817304320204833868b00e2018427a9044810316dc4364061803a3ccc71a8e370d2e143c044401d9c6a38dc040905900c23fcc00e8fc301a6411403f82fe81a700cc040905900c23fcc8168e3500aa00747e182c32012017c1378173042e09d40bf8e331c6e131c0ae8f8900ee361c00c8f59016e00c46ee88070b4a4d0440f881d0b8a171c414910d24b20fe420083fb040605c412f85b12502145c827814301a6035423882e1088505760308ff3010241641619009205a085c18388f502764cb443b401d810241640308ff3205a007482288ff0586402200ec033010241640308ff3010a0714111902d042e1a8402a8e351c6e143417f8615245a13ac00e900920ce168c32e83c51b2643a40dc40618066020482c86a100aa38d471b8061208a143427581811f8608340ae41818d9a1844a87415d8066015404090591c6e018482286152012017c286922d20ce00d4047881f22fe428c816406180c213b401a815d1f8628a4106864882bb060480482770066020482c8061006a021402a817300fa40b401682171b8e057405b881f103a2084833882922fe20bc469922d0a2e413c0dd8f89027a0adc142810f0ad2195c80d836d234906ee13b82c71b0e406c7ac8f2122a90606019808120b200d435080551c6a38dc41a86c71f8606ec82785310a2e14bc7ac84eb20be16c434a828906120604431831f1a1a081488683f9026604d46d98f89065e097c0fc41bb806a020482c86c7056e0aac7c4415d8d3200d46e383d1261502060ae90090102411404281bb042601e403e902d1f1204f47e188e9236e38820ddc52d0a62024426e815d2012021401980550426007403e8223126e06ea0aec033205a057422d901b1fe609d410582071eb20c64a0290670d1653947e18d870a62021409e84d884171aec019881d104a443448886eb26023f0c8338173280a43a4218415da05a1b7c042836702ba3d6416d80310102411403093291fe6084c03c807d1f123f0c105830482bb0c0c16b808181020572181c3670dbe021416d42138426406c0ae90450d720b5c7ac8031028246ea16bc08501221b7c298852684270574822902d042e1c3c15f8ff282bb09dc04880330a16413c10990630d6a1d1c0ae901b057e3fcc01a8d09122220945978f89205a085c02e8ddd1f86361c7ac415d8122142c827815d042e40b2109d02d0122142c8278277006638d410b815d20360afc1a78ff322b21a3c01a83f9267a419c109905f0e9e06043748f59121624448bf8825051601741e28fc302e64c1a109c6ab11ee14e42a9919a82ab0b047f940918dbe0226019922d0fa900fe1629008806740b404890450112416401f8f330066406c7d581551fe6116c7e685a720121ad41fc9063069e45620aac08920b200fc799803320363eac15f90090d763e4c4128911248a1ba482f873d063614bc827874723f6418a048cfab007e3ccc044905900c240b49528298807f00fc7f980332036022482c8fab058a40247e7902c807f00cc165901a8067022482c80910426411435c80330b8a00fc28c904f0eae) (ReplayFast.packedGroup 6 0x132c2648633114e35ca0e6c1cd11610f463858780879f0edc95d43c189f206dc86390930b3616743b294830376138c0ae43b38456132c264860310c2095a1aec0b107e90d6603a802c86af121c3338663128221644578d7b04ae49eca13434b815e058219fc4f91bbd0ce66b588ac866f18fc9b64335855e1274920834b06c90cce07f8ae88053122417084690051013e1758447077a0c944de804f00590c8624e82af06ba115c7ed431fa1f243d4341431da6f21ea40ab8e928637132426588a48633119c0c3942f047107fe26e86251d460ab42a185990b2e04b4070809d03fd0c2637c85810a510c1e1c08adc860b1bc414790ef07c2277417787a301a50c0e23484aa82ef1904314815d02ee11542268265003212ca0bbc22f02ee185a17fc48913d10bce234858a85af15bc2ae42cd8fde0b1e2b388e285830b041638af303222d0a163c18703162e8a160cb8b1646062464b4007800e269215bc00710010aae0038d86813b001c04e42a9800e353214cc0070e090a2e00386728513001c49c4129800e04a2143c00708950a16003898e84f3001c4cb4019800e006213bc00711cd09d60038d2884bf001c692425b800e345a124c00719bd09160038cc68433001c6594213800e32aa108c007191508360038a948417001c5354207800e24920fdc0071471075e0038a188377001c5034181800e280a0bcc007140105c6003898482bb001c4ad4123800e048a0adc00707650566003890682af001c45f4155800e21e20a9c0070ed105460038706828f001c36a413d800e1b2a09dc0070d6504b6003869281f3001c34240d5800e174a069c00709dd00b6003802c8127091c124844501231814132408f89264422040c4671591001e00382a880d711ec4b34061a02243ec86d404985c2516a01ac4670c9d001e00383a5006a001c03083a10fda194c0244061806a001c2be806b0093012452740358102001c2b9806b00c204cc33f867104ee09d41cb838b0e3e02248058ff520a2418452a874f20b60b448178f35006a33640a9881f0b563d6a01ac2751fea00d4338867f0e3e418434a905104ee402c71d8e391f16019404784b5226e11fc1e282172619023e3a0833f13c1023607686290c82047c6c140898ae603b48d14081800e0e84030877a80d70e840034061874a001a02fc6410ac1017624985088093287c3fa8a54804b1c2c7934017a1ea43e431b804904ad001e00b83a3000d005e00b8007149e01743bb8025148e28b415685ed1479017650f8017149e001c3f98a2d0df209dc13a900b1fea416c347931b121624248a791a91b7e475481d904709ba13e451e85ed148d00963bf876b21ee28b200bd395000f295400b867f0cf207ec00389b704ce279439d87250ef64192003c007002e07ec4b78e5b07022792003c01703f6287c4b782770752273413389b7146e18dc00388ad141243e487a84090dde4e5c2078ff8802f25bc0128a4f072a0e2402e87ef096e11dc00b4025804a11dc1c4805d8cfe19e44f2873b0e4a12d413c4025804a016e3f6864a804b25bc3fd8395002f266c00b8025139a03e40668f5a80934dfc6bd40438b2a18f428184d4807f1d8c1c686fb284200fc3df87bb0e6a165431e804303ae1f644e087890e1622fc66f87a91bee153c08592e30c2e4db41ab862702f24974260847e808700fc3e3812d024e0e3437d94210f861efc3dd82670c7a010c96382f30aee153c277936d009248a40538d24809304b409381212842261400c81dd0b7e02d435782dc808700fc1c686fb2842322a01fc03f0e220bca01fc03f071a024a01fc5950c7a178428186fb19be1f5201bc6fb071a00ce16d804905a9007603180b925dd00060198037003a000429480011e66007481c803320b21a3401f881d104a46a4488833900bd00fe0008f33006e00cc82c801d207200fc2a784f909fa3e2402d923925b63eac102820d25223f0a01fc01d2072000479980330102416201dcd5104c900060199059003a40e402190091f3200dc000904f0a264114021831d20110006000905f007e406c021900900763fcc02482750066416435d801d20721d5c7b380610ad63d648228f8902a202fc45e832100ea482429f890c800300cc82c804320121aec01f901b003a40e434687510dca52ec48589091f12453c1229045234200044988536808700cc82c803f203600dc02186b9208a144c8278757003a40e4374890b229e0b046df8ff2808700fc80d801d207200cc82c868d008601ac3a4875720c6413c2a6805d011101ae00e903900664164021868d1f5d017600e903900664164346890b229e136c2d18909235200dc2899045121e01042da90671f563f0c10c86b702e621b47f94043803a40e40218154806f0174799803320b2007481c803700d602063aa9044806f007481c805d1e6600dc01990590e02207a035c06b209e40b400e903900ba3ccc01b803320b21a3459787451f123f0c2ab90630d6a1d1c3738b4712163d648a793131b2e3eac80482771b0d01ae816801d20720174799803320b201ac48884c5208a20942a78f8900b623c2035c01d207200cc82c868d2422017e37390450066416435a815880bb00cc82c805f208a1ae402e9009003a40e41608ff3205a01aca0b8fcd13a901ae7e1806b0066416400e91f72071017e01f901b00ba)) (q (ReplayFast.packedGroup 6 0x174e23b85b51a0231341bc8389272207f48c38cc88b7f2b942df85c79762340430e85c18ace34522dfc63115ca0b365d88d01059a31322dacb55148216d42dbc7f926a516d65d88c4d27fe212c87c91fd107633222d3cae52792169a2d9c2ad19dd0c5e88e8323044e0efc18b45af8e363f0207bd50501ee3b3467745ab8ada33ba2d3c56b0b4b30046418e5b1a0115ae3f78d00809f055c0274091a02e446c9dd81a70c0e037c1098091089e05f410c455190b64042276c7fb0c95132e244837121da367a264c0e10425131e1b884851f7112b637c9118881b125411590f921ea103444f444b928e03ec42f837e886f0edc7ed441b85d612744628d531fa625d415d815683430684a4343f590b225046bd86ef0f5e0f560e289b487670e743fc8e9683670a74743400d815a058a004c1b30992132c20d861d0c5e112c006940711f6191c2b28941001228fc21b85ed14920cdc517400d876600262a888550366106c30e823d02fe00241fa89b88013003400481b30836187422582291b1a087c52481e107aa282a1fac55110aa06cc20d861d047a05fc00684cb0992501c42c81d0876700340d9846f08e227ec4e78357851e1f82006c98d083606cc30e85f30aa221546f0800906ae125424783b3135a00344fa8a0503ea145a1d9c1b3083618742a88855086e08f40bf80090766154c4fd43b3891e282a1abca2f083617c452481b30836187422584cb0992501c47d862f0c8e159427640bf8f5251c2004c41b0c5e112c0d9861d09961324a0388fb0c8e15944a080bf00120d5c4bf83b30be2285c5088595282227fc247833686af106c22581b309961324a03855110aa22bc2358489095a438410a898c801302fc2a888550996132420d81b3280e22bc225856b08d6122425690e1042a00244bc40bf817e131c2b540098836132c26481b3280e25046c2861d089618bc23583f5001221241ab456b883618bc22581b30c3a132c264940711f6191c2b28859128226a49df83f506fe1c8450b855581f63f2a263c41b0366132c264940710b2131c0e290df1371131e20d81b30aa22154870817f043d02fe26394cd098e106c317844b0366187426584c9280e23ec32385650aa221544a0855512b2159c9ff8a1b1422270c89a871b13ae0ab42498337017d155620d862f089606cc30e84cb0992501c47d86470aa22154457846b09121df4257814512e1131e2aa841b0c5e112c0d9861d09961324a0388fb0c8e1594114855110aa22bc4a0856b08d612246c2877d095e1fa43d78367028a1d34390895712d20f544b181e3243625dc52e84c68ad7106c317844b0366187426584c9280e23ec3238565045225044ff848f07aa285c19b8a108aab106c317844b0366187426584c9280e23ec32385651282190408f8d0709021fa439085608aa71ea46d0444b8836112c3f681b309961324a0387ef0aa2295c42c8855124225c49ff89cf0f824d4c4dc8dd313cd15460d9841b0c3a08a426584c90c5e180a29fc2490fa21bcc8f180d28a731ea43ec45378f7e1eec069451d818e1c2c6f8451b8c82047c2b985608a3316549e845178f8626d2200c6250801145627c856d218d144e3148583045e18f419e89930c2e045408d859d0059143631f822f0ada0cf430b89930b3a057226cc49b0c7e13646ae41b39ade06cc528450b89fa4a1a284c47d01d6093a27fc0a726aa026c01644f58b064102134c63f027a09a2263c15d1eb9101e2b690948637165419e9487055641020d9c99d03660c6a006c4070be60032203c9830be228ca201c50504950c6e51f861b0be617b44c68a2f1492100c2b2862f09f215dc52b87ef080e0c6c47d8646880f35bc263822b1dee26e46c687fe880718bc26584c7099213e46d68a0b091e100c19b89411c362292201c64508050ece50a85f312fd092e07080f3005906ce0d989b9049626342f88a2f1492131c9f884f90fde191481e857714ad092e51781b31372368c51087f327b606a49f88a49215e282c10f822501c2076c04e41b3836629242f8824b131906ce0d98a2e801b17b44c34009801a002426584c90456121c46883b3115a075420384ac83ff16040ff43f58996132411588a707e913ce27d812c87eb12541fa40bf942e17b450a4045817e087499c8045005913be0d3907f27760a140f3809504390d5e26584c9045622941ab44ed92820cde3f4872121ed06ce31f8da70b2a189c11781b3220212cc2dd87a5089a16ca0d9c63f0b2a06840d984ed1c8204f40168501066d13b631f85950c4e08bc88184550c2d138e26f81ba82ef04940bb44db8c2215c43ed8087055a04b426e84fe89b30aac13244c583c6069c10f44ab8b3a07b40cf92f487f7184415b82350466385c08d83fa843702b410d41178cea044608b81110059092e0d4824b21fa12aa25bd0fd096b126c0bc44aba7b6111c0708d7f042600b4222933904c1129e250812304c111fe157801688b7045c9fb443188624612225c41b0fe62882218c59902b9109607c927e883b1ffc081428988ee126c144441b9ade294220ac0752a0617a2207c7f30959100e263903c880341cc2ca8235046610040f3850526d9100609d802d09ce16ea1fdc4e700590fd61d983eb8b9e35ea16bc621046218e46ad812f1ada0b5c39c950f0c9617643f680870c2d0f860cc821887ab) (q (ReplayFast.packedGroup 6 0x29c37d839927f6078c31f8125043216746f68d790bc608342ab8784878315dc1e0439d8c62206c6e9430f885e061c44142cd8572109a116c22d075e00a2140c87f08ce121417085fd1d8903c6078802c84ff09fc14085a4856307540d0c847001d032e2cc81a080b72b9402d80cb056231341b58c8306f2197468042b181962b9402d834d06ce320c1b98d010c1a495467f40cb80b60d9c5728ce306f60dbc6808c830af633fc67187f300b62b941b78c8306ea31341338c0121d22ec430e80ca850712749d841e58db21f120a2c2b1013626ca091c367245d032e0a28a2280771284175847d083200ec2538123281e084a01dc1d9033200ea02dcd6f073a016c5728cff01960a0c0f2865d189a2ec49ff884b21f22064238822919060b842498dd308863004a258cc9075a50dc65441e5819611dc14194570196016c1418cff073a31345728c8309260b34600822b020a374c42c885d1f8a18a48a6888919524be47628199075a092c0f28cc8859b126c3fc93ae850733fc1ce8ae50c5e0b340658ae500b60e746268cff1a0215ac141896119050a0e317872505c225ec0478941020a213460093ff09922ec2065ccff073a313402d8ae519c6143c3f9848922d222bc42693ff1762169c67f87f3091245a445690f925ba30041bf80fb0c5e43d43f487210ae2157ca4980fd21be018c0e2832f115e21349ff8bb1272e1af443f873d08d229142d08cc9039e1ecc206841505ca1cac48c865f0ca6032c141830f0e160e34a5545a1893a005c4e985d91ed24b0220accff0fe612248b488ad21f20dfc07d862f21ea1fa439085710abe03f486f8063115e21349ff8bb10c524e5c35e887f0e7a11a452281cf0f661034172872b1232197c32980cb05060c3c38586910a82253465485a115a202cc20a45a78992169a287c39d189a338c2348cff15ca016c68085670fea1ffc317848905e6132c166920b0c32186c64188ad19ee099c87c81a91802437c0e28d0119c60e746268489241622cc41e805b15ca143c063870d029d143e1ce8c4d19c611a468082671802122490588ad15ca093c222850f0bd23322287d0f906fe03ec204840d05be519c95182c51edd0e766b785c70a1e11d4a2b839c8ce711bc11f439d8b8e143c1ce8cff15ca18366418ddb180218c46e9849110be251c9ae839d0fd21c843fc938e8a1f171c67f8ae519c6143c4348c010fe603e45d8860d1445143e67f8ae519c6169c641848519fe171c02d871b21d22ec430e846b0fe618bc2c585f9095e15940bf88ad115e33bc87a884d0fd208fc39080c7255a151428782248b8f33fc572867521d219cc33c85c7180119e6133867283671bdc38e87a7036519d667f8ae51a02159c67190e917621874235858a8ce733fc6808ae50ace320c8748a31176100ae24e802a8ce306b410f441988fa10620f2c49703ca10f2330c1790ada1384054852882fb037c3038219042605f232ec391245d169632e86608b0b0e6457a44c98c8243f4314817725ce13246c1456fa4be4ffa19cc1a501e2502a02dcae501ee016c1b383391a0216142b78ce306ea313438d87f7288115be19c87fd1a010ce61bd837906e6338c62686711905016e07b856f0ce6338c33a8d010b4a300402d8489067212bc8b4846b189a03e45d846758ce6338c07b8b550ade169460084870fe218dc0308cc91a9e22b48b48c0318991696133856f8cea03dc3fb87ed15ca16942b786758c9603da2b7c675190603dc3fb856f0fda12145aa8d011aaa2ec423584af115e2134a148cf7099617ec3be80c7208233ba33acce30ce713b407b457b8e6a15ec6b846718ff64d4a334c735064100763ed91928013002400e466780122042331c0091011003e004800e8cc30024334465f8012241232ec009101d194e00488048c2b0bb412245b3873a16ba1d9c475076516ae3d187a703750d967ae859902e10c2626e830881ef03dc67f40f9870e1bf207bc5b30c2a03dc5728b5519c6194c68087f50ace18bc320865d190612840978d5b0b5631341758dc30cbe186c67b923b1d5a03e4654807d08ce10bc1b287212189197e4e2872122d516ae244862f0fea0dec8b488ad21ea1fa439085ab0ac1197631787f50996274430d846708d233dc6548ead1899194e6718b550ca64b74641465786ea0bca329c4890fe618bc1b78641151231348b488ad21ea1fa42f9872119ee4fbc095812502ee03cc212464f8df6463a2d9c61515ca338c5d8861d08d616cc68085670c930dec2c545b395ca187424487f31ba23134a82871b0b65185630a8cfe83af4d140eb46038ff2180a30acae501ee4f24680861504ce320a30ac5670926226c30e861b0c822ec41448cf68c070e744c445d38c3a2ec207bc0f719fd16fe2168ef881ef300431880f719c62d5457285bf0fe6174c680856706f637140308bb1199243a42f4cd0119c6121c626920b055e005c45645d399c61fcc5aa85e9189a174c5648c03199117a667187f3090e2d542348375159245a466488ad21f243d41bf93bf01f61c849f545d388d643a45d845bf8b4e2b922daca230c1a051609b814529b5169e3178c0119c6320c3f98df30b4a11ac2348bb11512313207bccff16aa2b942d38c010b6a16fc07b8ae50b4e30042da85d30b7d176687a8d7b0f5e43e437781c508460ae498a83bd0495) (ReplayFast.packedGroup 6 0xb042f285df176d0b0601e863f26f223e487a90e904ce122431787e91b0a1c843d785df176e1c6c2b893ef00ce04ac2818143058219d413b80b50d4203043c045e591f243d4244862f0af5177e4cc8b868b9b43a4a7885cd21d218ac2b38149176d17368748ba88a8f0dbc512453b8e4251da296c595282113c630e85b489d318745d044e3a7b21efc345438189ce03d42a242d1832237020dcc6fb2169019e2b8855a807b00f431e806703721654312871b0ae205244b28541010e38e493641b9807a43a4168803d02922b7c01e8067029243a443481b907021c8466a90e90c5e12243f48949224222dc1e0c4af06de31d21c0c5710e3618f42b087e30f0204ac3798537058106e60de86c080cf00f431e90e900ce165402186250e3615c40a4944d010e139c27284010b5206e413b87a12511019e01e90e900ce0b460a48adf02920b4466a41498ae218f427c814885a353c45fb85b517510b0638d81e31bda1a8c1e180f512c9019e01e806703c60e0428285710e360b04346886907821f0c16843c183c6486c35187d50b3651e42a043818ae21c6c31e855d255a06dc09581250ed61674a5f802c85a31eec8f6858504ed0b060f1868d0f961bcc90d859b04ed0a7e1cc8f8e841723e487c86ef17ed019e01e863d00ce13e42bb81498df2479428f84e30a2904de2bb84f90c7a0f0409e81250ab9019e874803d0c7a019c34f82c1026a04dc0a0d0f921ea04e61bf88e1277d04de42590e1175104d65f985f315f5019e0de863d00ce08343dd87bf04ee15c409a826504c6113c09593cb078603d45a841358ae21eec3df82770c7a07b40f985df0786156c14f84e91ca1019e4bb80670416035e0f983c280cf15c438d80f50a8a4a049d0403d807a16542d190e90b8a05d402a84f9243a37243e180d7208e019c46591770bee08149148135242a3eb2033c4f123aa46ac033900b0d7e3e2c7b69064826b232c8bb85f7042a40ba06bc595243a1f0c6e484f90086168c2e28d9503da07cc133904722de402c8ea88cb22ee17dc8178215042e3eb4a518f3480ab021c020ce390c2100f606b84f921d204d4020863d23ca00f454b8515067a1c8409b868d1b921a6c303859d00aa3b240e08044826f071498c41358082035c27c81e30269035e01e8ade80db03d4281869b0286035a01ec06d008218f4874868d007a47942f1869b0b3a14ec02ac0f500aa4c3a09ac63d0bc616748f2868d0082082c05bc6070d3603d406b930f2862050201ec06d0d1a05d4020863d21d213e404380b7029214ec6f685a90f761a6c01e85350d6900f68308f5b007a3e2c2a794850a8a4a041c08326807b04e409b813520a2407479a854d0a5a0b44832903b20b600f439f453b8382087a0a4c04102ea01b405b84f9010e1414346863d259e0f0c4bb85a90f861eec8f685470a764fec063869b0f5e03ec2ab87e301a61bdc2e686ad05b2021416a8367029220e487a862f227e1f9a2e6c2930d61151e3468505078625dc3dd869b09f2151c2a2854f27f5151e88884eb088b1bdc3ec43c382ba1a1205bc68d01ea02dc3dd869b028601547ad8f8b2076151409b81350a9a407479a906505a2011c82d8f3f1f59035e06b915282871a6c07a854f0aae15140a0c7e309d2034a06bc44508a20a4419540b781ea18f435185e5043a166c274869b01a6151c2a687e280db43a402081e302ea07740a081c11f5a03c40718f5b0072079c3428127016e17340f4863d0cb647941e190471c7638e417b85c502862764251900b08c609bc03686c708ca13dc46388cf1052194c43780d71b66060c0c28c8f0c5e132c65141438c7a47943e994ad0fad050602081750cb605042b684e1015214820a0d0e90082078c0ba80f51eb607a40e286c301f61ae4a7881410286254c3178be116c2541c5f446c39f1604d435cc0a71e69196e0f381dd09f2196c342854f0d6b1ae4828465b81ea3d6c0538f35026a050c7c5854f20a116a6119943c843b1a8c2f285490b361a6a02ac04b00aa087226fc6b90d69135e02a81c0808343a432181bd0d9643a432184d70d8a13e40de863d0b8a1f0c8f286c900020fe40ba90470d8646ac46388cb229e235402093f289af1b1427c863d0c8643a48f281bd0ffe3eb48238515067a15b47b690512016159c8ea88c7229e135c81d84df0f5a41a42d48cfc8083196c3c6804120d251e481d46cb8d761b263ff8fac8d8b43a40de86430ffe1b061608fac8d0b1a14071802c8d771dc457146b98ace33ca286c6290a191ade31894d88d6b40cc7d28b3d20911ace21790c48d5f122447c8901081222dc20746a794de17cc57146a38c0e420234ec29d198a457234dc71d0e2a034a342c68500591a662f98ae08d2f186c57146958912373a1efc00307bd156624484930ab11a4e3ff89bb22f91a463ff87d88d1f05742ce928d036d1a3628187bf0bcd1a2e2ca82490a6e1a2627293688d0b173406246838b361e6233fc1e9210519e63e181e927a917a6233892e81e3079c2f440df81be03c2225c44b066d19d60ab82770de6542232fc1e726e119762ca8625155d183628285e68bfb01d42f345e983ba00b22ecc7ef180d171e0ee8199043d169e016809d279d16963f78aea8b431fbc5ad457b8aee0cda287c7f315b1109e9fc844f27f6078c092821907c24f2a20ac1e30446)))) (q (q (ReplayFast.packedGroup 6 0x53c4177868f050e12046dd8f9721ee2bfc2b286b6843b11d41ca81f90dfe0b6c03c93910a01082e19e806e83f312e49c8849b03f1020e2f98cea80ef0c9c85b406f807a0d3401e83950fda021c3fc90e908ea01dc041806f041636340539485238e462c8f7863d08020f8c89783230e2a4e0c0e082cf0a6e0bfc2a784df0001082e1ca8475125242c2041c0770106029c04d868504161f2c6f6420b810601dc053809b0d0a0774011803d1b1a0e543fc87ed08ea082c9c8821f0a0204ec16a9281010e18f46f685a90f5e14d4195856704390cae82490331ffe404c6ba8f7e864f0a44867874921a90a463a1875121a108765fa8c3518e5082e03b8083014e026c342859d046600f41ca87ed010e41e47e885332175020e03b803d072a11d404187cd0f961bc4167820b01ea0caa105c32706461a6c22b8682810701dc01e83950fda021c8748475010603d405a807500e601c425c85e705aa114c24087bf0f760a4c06987e30e4218f42ae86110aca53c444e4083872a020c83c8fd10e2a1c74297863d0d1a14dc10e4083872a11d403880b50522356203bc03d072a1fb404390e90106082c6c6948529ea18f420083290f9a1f2c03b858527010ca66c694f5290a0e5472f938084170e5423a820b0f9a1f2c37b86f10ac6034c34d82ef0fc652fc194855701c601dc2dac13d0bcd158e2cd8799089e12e2105c39508ea0b6c03c84b92722126c0fc8500810700f41ca87ed010e43a423a85630f963a3c2b2863d0b6a03d429a85a92722357434282c90a0a01fc041862f29e2071410586468ac700f41ca87ed010e11d42b187c90971158e01e839505b61fb4874847529e212e4747848129c6159431e8def0ac516d61ca8f1e8b0b0a3c662912e8a0345648f685e689ef491c6b144d5a706150a03bd1ef00ee18321f1c3290d520c8a1ecc3d9098200f21ecc39500790f0615c81f70b850d4687b808685ff1f5435682fe869f166c1ec926501a50cae05a80710bf90bfe93c87d4859345643e586cf1f2a179a14ec6f50b0901b62378ba0807b01b438d803d016f1fb405b4175890e0dbc0ba428d8fe60a32036c06d007a0a363f78ce882eb3bcc6e9406d8fe600f202ac59514c900f61a780550079016687c86ee807b0d3c195803d00da05d402c9379051a0a748989050851b145414681fa816f15c4219406d869e016456c8643007a01640ba80b700da38e471d90510ada0b2434f40b78ace33a2036c1750bbe016434f90e929e200f49bc864320fe078c17f806d0d1a0f040db80b70fc606043908481113905d60ba834f807a1c6c9bc84d50f4e3a4a195c05915b10a762b38cd2851b0bac23c82f70d0e0a7438e83250bee0cac071834e83671e243c386ed02ad01661f1803d26f206cc146805907c600f49bc82eb036611e427b8324869f3fd471d8e39078a17141a8834f1a42402c28090470f3e3bbc463405987c600f49bc81b300b20a3638e828c80b30f8c01e93790366016427bc29d051b07ec1464059807a0f8c17585f70b6a06cc23c82f71fea0cac0718059051b145456f40598c7a38ec71c83c50b8a0d4c1a8834f1a42402c02c8505208e157436384f70a62231c146903a8bef11e489345b587c605d401e879d26f213522a6c71b08650a368bf828c89ab18f413b84a38376140c0334415835e52221f1c03d0c8616d41f18415088a4de42a684d4888b1e9c37987d888670e64a2044158c8600f42da83e3082a10cc38d865d0c7a05242b88445250213ac888869d231a27721f1c7ff1c7238ec2fb82c98ffe0f8c25190b500d207a4164822287c70a3c9bc847907c61efc1e0869b05de499419580e301ea03c49b88d3087c71f4c3eb87a70de21a6c69d830507c6456a2fbc1e327f609d410f45b5836616d42f2c14915bd16d60d986430ffe38e471d86110d4d16c60d593268a9b1efc13b44d58fa61f5c3d386ed04ed11169bc84790c7a19d434687310a0613540f181e70ab654443ba877f231504de2bb9123026d10ce23c829b01ea06ac34943c18ffe14dc3d3844480db141403683c285ff486c2cd81e30bce1a8c3ff87d30fae1e9c366869b01a61f8c2a684f9016e10ca160c7ab0d1101fe2ca85e100fe48f2020ce3b008106ce0d9803d05fe0b0218ec7a90b2a51c49449369010e16c217fc04306390b060d980558c861ffc01e87a928e201520d9c3c1007a4de40d9879d070e054c3f180d30dda48d20d9c2c1036618742da846b0c5e0bfc60343c187820b040d9861d0b6a11ac2f2854717a517960d9861d0b6a0b0445690f517a625ec60342c1858221a416083c1891200f40d9846b0e3605242b885e5109a22bc1e045e58c3a1df487080c702fe15149408e7a8583099c16045df8ada4142160c1b308d612241608901116e177a160c489036611ac16085df895e0dec1b78c88858322bc42681b321c205fc30e877d018e00f49bc82c103c61a3434d828f1cf50b06870817f0c3a1df40638479058250a414789bb06561c2c5ad8b210b9b159c30442c18c3a18ac2b38cfc8367173401e90e90582177c9bc88f90bee2e1c2f28515036607ea2fbc63d26f215c42fb879d070e1cd413b86ed1f1d17de87a90f902722d722f2c0870bbe240445b88f90c862e1c3ff8e39118a2edc1bd84b116d210245cb45df91f243e46e98b68858323e487a90e904ce) (q (ReplayFast.packedGroup 6 0x340c5da8229009217dc48a80fb289d11062b99389088205821f0cc05074a0f841c58c8687c30f846814801874a130a3cfc6290f3d10f607d843c814b364c8a44099814a026401640e781ce3b92386c46b0995194e31b8262821b047c027406580ca194c0864681890e1c3434047fd815e49ca331c8a30cc51fde2bf8912804f0e4c39a80268fb70e94a2043bd877a06749b947cd8a52364c16e47ab8b5209e21edd1fd29360f6a22dc58908b51b362bf86cc88b7127c22d82610f5605923e5c11f04c11f262fb89408f8f15940b047b1815a088a3d5c1eb04f1158e2b981690ac609e23a4c74901a51d4639087508f3f144c6d2479d85f6227a3ccd3611289117608f86410ae611722a1c11f0ae619046f8845d8ac204dc2ae4007823a34cc3208d5b0ae615840f881eb0aba09e4969845d0a8613840034793893e047c32082610ae615840f881eb0aba09e409b8df08f1f139c2a1451d9aca1474185477f915a03923bdc16d031e00223bbc0fb13411dd605693d68503213414082388563061415847739116483a289c63d01da08bc2b9851312d51dc617080e5137e35923b5c0af04451da61c980ad0df6506a120c36908d608a4426828104811d9e13e939c8ec30e9405689b28883046c01642138c6e124c0e987b705ce250c4a2844126c103566838deb08a207640ef821301aa4e220afc0d502bd006600c8222860b0e5c0568304860f0e1415793550ec20c1a182c3051cbd1d9604a802c8ec304640898df90059097642c825c8337066c0d5802c869715e41a5475f85da4e223aec887146d09ce1388273113d1d6631a9201095d1d561b9808e8ea704847e5475181f6483a088c75102222cfa3a8c37106da2c1a2b1c11b0ac51d2624e82af028e2fb2354c63704561aa46c8441b88f2106a3a2c6f30e321e2a0d9c1bb03651d0e0a387d68e7f1224425884d063e4b7a39cc3ad037d1ccea668b048e3f1edc6fd470f81f6379a386c31f11591c1e1b48429075a00a2382ced7272d1c06a668aee8dfb0ddc1bd8a5e8deb047c0b246f18c66132a375caff0dd32d54373d0af16691b9621784670951096e12d824e8c2b1cd449f43df88f208c424f83b7270a357c1f7926524ae0f7c0a386148dc303945e946df989a039464146dd85fe2ad236dcbd106ee2ee2258c42f06ea12c215ac4890d0103ae0758397051e44bc4dd82ed04b6025c15a938687e3115c22483f08c2b18543c946d980ba33a2301c49b0c05194e32988308dab1c848bc46cd8e621e2235fc57f0d7d1b2e0ad83c188c204a2150c7c3093a08bc23d828b076e4de484183c124ba034c0f78207210e0a8401683ef05e20f7a364c4870b7d1b1e2448dd08d8b121c23485be8d731ae447146c38aca0d3a360c0cf00111afe3fc83608d73159435ac84d069d1ac61c689548d531644468469d852a0b721b0c39306c11a4e3f98c388d170e34399947a8d131fbc667468797e212242684685893a473a1b0c7351a1d0c5e24e822f08fa0bac0758385062e0d82002c003000919ee3f98bf0841311ac33d8209284e212c1078db88d0711ac5b4467ba1c211ac1048215284d19d63f78bb68cb7111c999463b8e42009a315c5a9005918263f78c888bfb08a442993ec8bef124ca6043bf877e212a2f5c7c3097d177e23a839b2721173622281ba8b8713e429b45bb917a1e122d9c3a1272116be3908d0e8b0b1c647854563812e059a2aacb170a9f17cc638408381062d2229bc63d18b501be27c806e8a6b1fcc5e5440f8912103a265c7f109950f863f8863a863310bc18c4329834a0f82104c61d04110bfe17f8328864f0dbc19342ff82660bfa09bc67b026d0f961cc85ae85231d4c14843df87ca0f7a0a2c38d028914ce3fc85b280930db402445318fb62722297c7ef0b99130e14684c280db119c0364501807a016a183c2eb060d0a2e24e828a85fb11c417e44df890e317a231c62f11510c462388310825311e4094440181f6023a1f1c0fb29ad0f664a38336877f43d419b434f92822164195d3bf06fe1c842aa4263892a13e431e90f921ea096412b80fb038a4cbc943872120ee17aa007c843001d06c60f681f30509045e0c485f882230da458740e5890a0da48b4404f8af2013a06cc63f0956045c07280d9022204f413141178c7e12ac0d88117027a044419141b188f606c41234329864e31b41bc8c0a864f0dcc1b58c368647440c22880c485ff0dec68c837518290bbe8ac916f0e62157a09bc66d0531027ea75806d243101be37c8137271900161758004807b00f41a683d9007a0e5423a939100de0bfc01e839521d2027c05982ef11710bfe19e806e85df45641ca8475059212e4293852508a214c44a742b995d64f0454b429384921f52037c06f15bd0a1e54594a714e1013e27c93dc800b0ae4027800508c5013e1df82bb009d02d6302854080e318745c3404b8b2a012c03880b48097012c02385ba80e301c403a936c843b18f4200420b95ee17cc5d6406f80de0f620fcc64326de33ca055c56d0d36425203cc7ef19f901be01e834d00de43a401e83950dfe02ac05982db067a01e419484f9008636b48b740ab807a0e5403790e908ea082c9c8809f807a0874055809f08ea0e540fc83950dfe140416a800505260a3c00180fb0fda11d431e84f91cae3724346936d0a6e181c2ce8dfd069e) (ReplayFast.packedGroup 6 0x2c4206ad505046219042b8839f27de019c095805b095a17c45a08a6f0ff20dac1e882768123019404840b98ae218441cf8350812308c40a480870c2250dc34f406581aa019462c405f823e017a032c09102de019406a8091011a2e42032c7f301aa02440328485023e19042b985610e4202e42358215164a17b459340b98c82047c2b9855d0ac21b4c2358231073e200c05c40658c7e11ac06a809102660944118811f0ae6157419e85610a06021c390861100ca309407781f108ba19b42a2832d072e058a0f8c0ef0e361d2c37140d5812205bc06a41a388f2131206ac0d501220d2c0f881a30f52189425282310c86047c32085730aba14c43c985610da61f143ff87d283470fb42f885f318ed05ee98181a302f64a220f8c5890462047c3209455073e54120f5c11f28aa1cb42d586410b12157424f83b70f9626bc0f581f10df209e43ea81592306051a1f6cb190bda2c6a1cfc7310a6206ec09684e528990d2e06a80910fe608c408f833d010e18442aa429b86d20dc4629411188d20da4a2f40d58fe60352073c39f01de1c6c2c48fc10b0a039c3c592c10a8a1bb440184ea81ab0444048834b08f2341c06a844f03560a6c1f642ed85da03121a5c11101220d2c0358af90462047c32085730ac2157436988030b7b17cc5d7434b82220244317846b09961214077846b023e19042b9856102ca1c841cf821516b504463f98110868702b488a41dfa6f204b43ed4111812204440b7c11f0c8253446f581d903be15cc2ae82790ac20d2c9694111812201ac0488111023e19042b9856116fa1c8424285bd01c90446a7583430173190408f8485094a15cc2b087210ea2085408840658c3a12141b482e101ca17e445688af110a05bc426920f0efa02e401c8064868704cca75811f06861214588811f28aa1c84a7582158c5e43141e6821527451d4625785bd915a43d41e643438c3a1214128836905c203942fc88ad115e2214426877d007203240b7806504df1c84a2a406586860d1c137806482df08a40b7889e8a0f0cf43a88514881731145d683df8c3a1fcc363427785c20c42048c3df04ee024420585011586316431684850f7a43a45c8440b87be09dc0488ac304ee0f7c0488c59094a48643fa8547115e213461293ff0a0d02462058501007a11e404885bc8f7b1fd430e846b13d116f6316873d094a190c3ff8489098a53c42de8ab70e1a2a122dec7f50ace27a4323846b11f229345c3440b8e7a129436e83a90fea190c6f1427787be09dc62c840b007a32241478e610fc24932205c7f3156e305c1ba848922d222bc42693ff07873f145c3427787be102c280827707862b0a2c5c7bd23c50f0e657836f0786141e2648b9087871874235858b0bda159438d8c9d212a329213bc27707862baa262c7a9102a472c3ec87d30776527a1e1c27707be102c7308ade84ef1fcc13b40b78e3602da13bc3df0816024428083c304ee1ea48478cf28787000c13bc5ed175e11ac2a388ad21ea36146b987af1b7a330a001c5710c8208c40d787e125e21ea431283f70b7a14c49098003078610c4943850704ed102e2628ac3098a2bac252850f07be3f14205481f9ae62b1a205c40b06d22aa2205caa907be0b8424294d3095e22bc456888521ea2a14114862f0fd2361440587210f5e51546de80fb08162b3a262c4c50fe6207c26483de903f129490c8547115e21345c893ff184913161ef836f094a190c262828d0d470ea46f144c5898a016c3f98fc529d6151c45690f51ae636143d78dbd185a36f42a388af109a3f149ff8b96898b1fcc317848503c61314a758547115a43d43f48d850e421ebc90d86a30c264de40f182310d1a515409682750d1e4c144b244c788d2132a1efc81f14de0f7c40f8b211656208428085670c5a1fd441184c708d62be475688278bda2d3a411c61d0c362be47568b4e904318bc26584691621207e1ef881f08062b0c4108c58903f0f7c40f8823156d20963d4945c904718bc265846b29a62a1428085ed1d5a2b8a40fc81f07bd208639e84a50752159c3fa837b0c861cf425287ff217a18bc265856d2259207e321873d094a1ffc1bd87f5203a0ea4201c5f10a010f7e2018b5b0fe629bc5958b21090a207c1e795051b4e1ea457c83df0c3a3744588481f966a20746b98949116e17b40728b4f16221ea44b9481d80b6206e0a48b4a8807100c40e8643103632ba40ec8130c86206e1e785f101ed20461a080fb28a9100e2018aeb094a2b3c287842d046218bc2f8805b0a0218fca6990c50e4215c42f983510cb22b8a201c4031021206631787e90be61c8428a8cea902312943218ccf1912130c1b7848321b622b487a8cf30c5e17c43f4805b0e421452201c7f310210a662b8815d08064fbc2ae87170531204640888138be2016c0a48c9c902317c4118805b0c7e17cc18e814919d9100e314863f02ba2594201855c8f2b162438d87da8def121c46e44178c6e074c3db841685a70b6c16986f70f29203e8ef931486c315fc1b0480d8b121bec3ed81590fa116362c68528901350143ea48078b1a149a402c2a9077a09e21f0c3a107c2339a401d1910a621a6a400c1db28750f8665683a507c210a466694cd0716321c6818467180a18dc26543e1872e0f8413383e1011a119c4008367190e46bc456888521ea22bc62883e1074a))) (q (ReplayFast.packedGroup 6 0x12de31e857327890f562b986290a2602247b2835087870f0c1b88369178d0f0e5f7836d177d06ae0278c588073018c01c404f896e000c0d583c326d60f0c2a1861d0c5e2f4c1ea85df0c12318c8578c8320fe013c47c853709f231d21eac473007a14042a68ab70a760f543f687ef098a31ea1eac4950c5e42bc63286470f5e23e487c83d48a9b17b428045438786150c2f685011a8a2e1a2a1cb871b4631f225ec473097a20521e1d3c9078513862b893790b9a3f2a1e1c4e107860d0c63e453b8ace3222270c5a3078631d400c949687ab1bbc1ea8c6287872f4c1e186090c622adc60b82c719111366056938686af193c3b080ad23d650620ebc1c51cad06ae0d581d718de12ac25b800317a60d5c63e8d45170e187431889e30266094ca4b907f009d094e30e84870c6223e447d90f9109a094a027c6470aca31d4077804f015e4d243af811b07cf13840164253a1be09641f390e083af12dc0eb81af0f523a0c63a41d798de1fcc00184b704a62f4c0d58c6f29d62e1c63e82b10266075c26c94970f8607a405686fb26ae4e7226cc48713c604cc631831d18ea22b405786f9095e201c1b3907a83af31bc2438c1713c618c40eb8c89115a22bc1bb90f9109a17e486f825907cf1dec3be4253835612dc27794968357000c0d584d917a506ae0d58253096d06ae25b800303561f843d48bd30a76445416787d90fda0f9a29dc737036a016c6378c630fe642ba26cc4ab07cf31bc55b84f1170d06ae0018bd303561364a4b41ab895631f460b861b0c6231bc55b8c89090e11a44f44019815e363c19e81ab022a006218ec63121f2102486f825907ce37040e7831c8563187430d8b80807311c4a2380c9047a00e415845078c3627a225bc4b718b112f622784bc89b3052463a44b7964212dc25dc5f1190512de2f98c7d0f5251c463a44ab8fe631ba18ec03900110a660a4855484ef17cc63e41d798de322451b8c1683031b7435140f7845e0c6a073c61b18f901962b38c7a8007019400180e718b20a6463740e780ca000c0738d0518dd039e0018c5901ce000c59086090462190c2f885f301ee18fc18e8c7c81cf000c073943718b1039e001806518dd000e0018d0504ed000e00180e703020194a588aba81cf0604001806501ce1fb40eb91570955075e3f687c11929039e0c080650006039ca588c930c5e159c4bd90e9128e2e24455861d0c8d06060018ac3000601940c080e703ae1904255849b220630945c88caf01f6017e30e805e89571fbc64941d78fda01946218c948303075c13b8d8d0006016c31680e7096e12d45c884ab0aca060427080a7229112ae30e88e313a2308a13bc00300ca32520ebc0e70006075c137c7ef195d075e0018065192a039c0bb82310c862cac65785f30be203dc18d94f100ba2afa0c0ca0f157a017464d41778c8211dc46d817728a5039e032800327923252019c2d5006652e202fc5671269000e02f816f00be0a6402f80650006039c01e805b03ae2b6430e805d0bda336ca7d8cd281cf0a3436e81d715b2124c317861d00ba30dc17093ff11c6039c4258565196e43d46698d73016f0cdc02d400380be01940eb8003016e143c0c0805b1cca1a4c17093ff019a0dac4288881061609f43f0831083031fb483f81e326f21a347328693088a034c17093ff019a0dac0dd885104ee2204385830b0e1209f422889bb03560602001c06500be075c137803d00b6000c188c5ed19b909be0328ad9062203047328c39010a09ba188cc39092618bc9ff853b062109be249861d27fe03341b5884b1afa43d407d826f07990c4617088e306d6347c18841d783ae0a662d884b483af3f145d040e789260edc9fe8dbd14b603ec3d782a50fce441c1a0405f80ca017c0738d0500d62e82073c05f00ca039c3f6898b00ca017c07389ab00ca017c0738ba103be0c4c0eb828c81cf039c5a080e717420c4c14c81d703bd117637d87d08533039c5d086430be203dc0da8b3b15b201742f98cda83d70574a2a41d7a6f212ac31f829881cf075c0738af883af126c0eb81df150a11cc24d8231097a17cc18d94f100ba2eb20efc5f100b5039e24d81d6812318a497c84d90499017e032809100be1fb44c589ab0fda262c146857f0c82047c11880e7065a4fbc7328cdd0e62509442590f503be047c32093ef0e4207ac67182e719710fb605f8ce2821b35cc596405f8122019402f9437065a190c2ba81490d3d017e682805f0c8615d4086869e80bf124c317861d0c4a15cc22e805f0a86464439080c71cca4d9a196c589046219041cf805e81230194196809087a30dac13b432d865a0fb456c432d89760cb417b836b04ee1c2ca1b8b410c8208dc11886430be203dc0a483d10d3d0cb62b887ed0a9a0cb225dc4930fda190c146849b08e612ec1b385850a0203dc8ba93ff1096221428381f88b0b0a3423987ed093612ec1b385a10fde124c30e858508e20b849ff80cd0bfa21441d58881061609f41f787a90bde33f22c2c28d0fda158632a917487db50dc2d243d18ae218441cf92e1289a516487f432da86e1a4a048c091065a016c2f88a6f0c3a0d2e02e8b5a865b08c418d803d0c3a1a9c02e8c53092618749ff805d10962d6c87a88188637184410ac08701ab15b418d87968123019404880d5042a016a14fc4ad053d08562f88b410c06) (q (ReplayFast.packedGroup 6 0x4eac1cd855315fe05fc29d8af916960fd4766884d0475150e3168aff0a8a125c1db931511f217b42a187370a76145c32345458dce2bfa2a1cb4d1cb629a229dc61d15f1145e5ad856714dd142e312811b022a09e43c7802c89d742bc66144e1999e159c567445d88ba1fcc22e8459017206ac270839b0f5242bc59a873715f211ac39f90e1169605fc74144e188b2000c57f445d968211662f880b888a71bfc16e439b8b8a541205cc0b9073600c4490805a882b02b49a8439b817200c420a845308e614041cd90f1089e2054280839b01de1ff492644538a0203bc6778ecd2a09105600181ab017200c460084150ad63404626805b08762ec4225c4710c3a1c944bd931912820714426866f04351056018841488774eac02d441580b654142b986250f5233bc0bd904109ba09e4532811b0a1510060e2876a85833f1433a4031806210ec05c81ab05824f244cf803d0c623f142d280c322ea216442693ff0ce90fbe0b38165012a09e2160c2c1279202e2160c0b900620b0483f84ea858306ac21d80311f8a105416043e3a9e2144c57142c1a9e20b0457584910c62030c1ce885f0aca251c19b8cf2858300f4318851315522b7c39282e106da100419e4057950a144c5db4031887600c405c80570b120e9c9bc87f9088a0afe0dd86a280af06ac02b82bf0b2a18949bc8a6500860b0426980d30fba0fea1a3c2572022071428b8cce857f1fbc2a140578b72124431880570a864f045a5894707c60cf202bc5b9092218c42f98057128e217c12c80fb067a33b202bc5f3278233f2018c0b9035600c40d5800300ae158c3f6803d0c620d1c2708a6f15c62aa49bc85710c7a124407d825910b2217442f884d1112251c2668a850c520fbc39082be87df15c490787eb06ce1ebc35185ab08b90d1e31880c310ba222442c884d020a12449bc8149007a2d2c2b8863d19da3104266804b17521c8431482bf80ce257c2818217825a2592108c2110f01015e0d58491089618c4061885f128e15c49df93790ff21c841d186a280970dac9074031807a124431880310b4a030c082917510ba0b841b58889068e1c842a24031807a11cc31e853b0b2a189418d80d5046a116422982330f52299470983ef0972012c02b9189057e34446a385051c0e00c410b93411c3914ee29d85b11cb61a5a29dc4910a76112a2a2c51503f1112e3188adf067a15b4225453b892218c4061839d0a260f6642f856507b2020a21dc0b90356000c21d85d289d70e8429d443b8876006600c8bf6814302843b2443b807a3f1421d87f9088a19749bc863d0ae2052427081bb29ea342c03384eb0a0604b42a2443b9f8a197421d83048ba7000c2e946a38f0e1e24376812c8d37162437d87db0d9a04b2306c17f1049174e57f85f317f602fc5fb4305980e017454b41439a5a362492640b9828606ac30680b919c61fcc671805b060a36bc2e98bb1041211ac5aa8ad10e7e050411f88ad018e52bc36f43058b120c145d8820916aa493437c80af0a4e030427d9443248e16ac26a4683818e3b3205cc14301721fcc30545638c7a4de42ca862500860b0409680d3037623f226ac12d0f010226314808901da135205cc143035618343418571029202e42b181490c7a050445680e518811a0e0a1860b8292335205cc5710c7a4de42dc80b9008600f430546138c7a02e4230821c8c1b000c3068c008c1704b4305460d8286000c301c14917ed158e0f885008a7702b42b144d98c3a2da221dc61d0c362d8a0a1c28d028634040a1805b0356000c600849119c60dc41ea843b176211ac2fc84af02fe22b487c8ec121bd10ee5d8820916a90f566d783059f8a54120a1c003035610ec6749379180e0f5426c85010c0641fc0a187210c1a14ec1b383048c1b51a445646038b72150a2edc631115a43e412c80fb067a020a26cc4d920fe19742ed8d1906d20f9c61f45dba9e253ac31884850a762264456856521f243d412c80fb28d63f2a26cc6430bbe150a182c0ad060a136472f86cf0d3514ee24284af08d62eda1eac1ab087633a41ea803d1a3214ea2d8c61b19f9150e67e85f316b514ee01e83a91c1e150a21dc1ab000610ec29d44ef8c2612ba21dc4ef0c6210ec2d8860320fe021c31e822f08f618a40d3860d0c2e093c2ed824b0137026c11045b18c86177c2d8466d8c62180e89084ca8bbf0c6c3ff8e388b6313bc318843b19da17cc5a545438c86150c3ff85de89df0dc424286030b6213bc3098683095d184e45690f512f516c632e803d0c2616c430688ad0f5e43d46c246138b9a00f42d888af109a53ac5b4823f0c232f240668a968c1b41fc23d86290626069c12780e1049603c4306460386e2121432187ff0bbe0f542dc81170989177e01e8eea822f2bfc08b8b688b9b186c5fd45b181ca2f2229dc00303562fc429d85b90b6241fc66a83e78ae60f9a2dcc7a9017e165431285b9010e134c1fd45b1892218c434f833d01f6096442f894712f50f569bc847b1b4a02242a183d50d36184c04387bf2439050e077875f0ae61f949f490c7005a140c0a14585968215d62f98cdc8a8711ec3cf453b800606ac5f8803d07521b74706831b16762b64289c5670739105620a8087043910ee248833d0a2a03ec390825910ba43e444488ad08750f9e27c80af067a148408d811507cd13165b1862f0e19) (ReplayFast.packedGroup 6 0x3140a2939d052a00b21fac043015e34ac060836085172b7c0a48ae483af18c401594f1065e010c0eb828b19ba28ec67e8487146e0ddc45688af0bf243e442690df04b2511c0b686c0851718c419785ed05160fd42438a3706ee22b445785f921f221340bf818f030a437c12c9447038a0024110896d015e28aa1facce319aa19bc56c428b95d6340467980a9824202a20ebc02b00864e9c57185ed15ca2b7c9bc907f09f215b41fa40a98af20cfa015c28b0c6253c4021802b03ae2dd42f68b7716e641fc27c80a90a6e4e3447c8d6716f5075e09981d707db016c1a3c5ed188d075e0eb80430542314c616856710ae152c62081c52919075e2788d2b187100ae015813307da0a2c01583471a5653c402182a1176e2e5c2b3854b10ae1ebc0eb8ba887eb02a428a85210a4e1a840fd4347a9e20d1c5db8ba10ace195a1a3c133068e0fb602d85ed175d0d1e5d082638eb622b431e814080570a2c0158d2b29e24fb4426884b21f218c447185670266098c02d8eb10bda0fd46604263851600ac695863111c6159c2b294f127da212c1318cf2805753c49f6884b109a18c447184f1026600ac361805a805743e475885ed005632c2145c28b04ce2da41a38d2b04ce0f6660385670c5e238a1a3d4f104ce2da49f6884d115e1a1a178c48922d10a863e1867e8517099c5e442078dde00241bf40a9815205c419e41b5910e1d6a0a5c1ff17ed030632180c10ffd02fe56784e111c630b2021c043078a08ec05f80998132067c02183c50476052c4d5409980860f1411d86431bb202640ad86cb1c720e1c3ff4099833e010c01e8098833f17c40218501078a08ec02180bf85d60e14077912e81331164375404380860f1411d80991a5626ac0218099036a1ea46d380bf078a08ec695845915fe2d0457c86e909e22d2c5378393033d05560a983b70516055409688170e1106d605f9504833f1be42c087d502b24b1a08cc409115902fe04c881b008502c630d8b4e8133010c1e2823b013217c42f98d2b023216e405f83090162016a08ccd2b022f1fcc66e41138df214e204cc3c5047617c42f981130132369c08b8631090e311c67b8469054216fc6614099822617cc2f88043078a08eca7581170c62082424385bf02321ea40bd856300b602645d2411997462e4c08c8baa822f17cc2f88459022d026606283930131045e5fd8bf7017e3002089c1130be217cc08b41198df2081c965411799aa0fb466e411380860f14695823a8087044c146811300861fb423d83c5276608ea089c0431b4e541408c8043036a369c08b83c504760a84089819f167e2c3c178806b14d90bc62ed875a833f0f1411d81170086369c08c82a1062601ac1a341198232010c6d395048233010c0da8fb5033e369c08b8313078a08ec1508631023233a466786c518a5046617880c5005a046425b41b580860f640da95051d3e2d2a0dac3d900864eac08b8313078a08ec0da82a116b60d1e3148517169e2cd430d8495113a152c42b86b70e421ebc0e280fb0c7a395c1a343d980860f642f8843a87e7159c56f43d980864eac08b863106260f1411d81b505420bc42d88ccf091a07241f983d910ad0bc6178861b1986072498c872106a7145467642f18c520bc42708495113a1adc39080fb0c7a14541a3c3632922021c31542f18392215c2b386a6822f116457f804308b2369c0694043878a08ec02187ed08ba0a32021c11716b6045c02182f1176e082467442f188b2301a08bc04308b2045c1788aff16822be4588848706ee17e4a82817f0f523a0c5a542f1822e010c22c83c504762bfc5a08af909e229bc09ac66f1695045e09a811700860fec1a38ba105e22ec21a3c2090be2338a09ac11708b2015208bc1170c62010c1e2823b092a04d45d08b7d29d616fc51b8b97005622b209ac1170086190c10485df0b09045e021845917e22f241bb864309121ffc08b804117f5010e0218b5b008604d42f88d00826b11640218c07092a18c45db8c53068e216442684cd0a86183467e404388b2010c09a8aff078a08ec5aa883b0dcd04d602183c5047611cc5a584990269010e1a9804307f717c4626404386a6010c1e2823b2a0a20ec3d483c5047612642f8805b176233241c7847128ce33bc4258e8302fe150a1a9c3fb08e60f1411d83530f5251c462043fb808611cc1e2823b06a61ea4a38882502fe1464425854317510d4e24c85f319da04d61a984b88087116402180558be23002021c459179218bc02181350c4a139402a413588b2034e2f98bfa80874de422c83c50476010c3ee81350f521894a38882500aa05fc26980d30ace0fec54840d389b2191c47d8b69109a5182021d37901a611641e2823b008604d60fd851502690bc669390fb146d09e68578b928227121c2468b2c818b0bc408980dd018902662c1809902ce05a408c82788d3b2ec47588b968cdf048419e45d38636016a1a9c33d06a614522dcc7f319a915ae3f98ba0840f0a2c3d387a3040e205c09681530e11154e31293690a82165c09640b584c2099490492c080a34b0402880b48a8b497410340a381461a720f2c1e50fad150e238861d0479133ea238aa888bb11cc9d94227823a1284118838505d611e426780ef1fa6089a22cc3c504ce08ee22e8459047643cc2d0423b88ba4f2400181ab0172117422c85430a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x50c133817b04c2016c24d944b188e18bc9ff82c7109643d46b98cbb034e3302130c00308de18746338c310c5e124c17093ff0bfa212c1d583ad21ea32c43f381e1093e4d0a0bdc2670006023c11480bd02de2ac4572817b1545050e04780bd02de11ac02d82970006050c24483df04f2303c613854706de078424f88ad0bf2098487a817f024a36141108c3b0f5e200404e4143852e000c047846b045202f40b78ab109122a8c072836905c2050c456889f03c2127c9fe888508790a5e04780bd00320a5c1ef8c1d04f244d46134297817a05bc00c8abf04f244d4563408f817a05bc5ba8a7f011e36345cd848909a222b487a83cd0e4214545d1408f817a18bc0b78a7f16ea00645c68bab052e2e6c24d826717020b841b586412896440c5c980fb1ae6023c4a087250bee2eb41d18e0a852f02f45d5862f02de29fc5ba8019171a12241ba827909a22e4c45681e121ea22146c283cd0f5e1c8421182a5226a2e046cf82e110222eb205ec16f0c360a5c05e862f017e529c425884d21ea23ec2f686470aca099c02d8d8d03c60a8427c83370bce1f0c2ac42a19b1a335205ec2970452186c0b784a508d6099c00194a70322212c427884d21ea224c45788fb0bd217b402d81e30c5e12246c286470bf20f343d786bd0e9a1b7490d859111a21c0c150849f08420eac44f80bd06621cac48c891d05d2235417c87b90f1a0f72150c4890c5e11ac15083df0a8e3022150c57b15890086244846b045223e447d890121ea213445b8d85047e00848b483ff0f390a5e14b82a11b1a2e82150c16f019d0a5e32091130c5e099c001848908ce12940b7829716e212bc45690f50bda016c30d8fb90aca0cdc5d44297891217b402d846714f229d431784cb0bd22a0c45690f50af629f213ccd7321d617a20d3c6f90cc105eea258143958e1f2440f4111976e159c54240cf8bda016a05acc310bee32c2028c26500a202d2060c8f921ea35cc59a40bf84ce000a00cc0c1017e0f1400c800300863f1426c40c1818202fc1e28043003202e400180cf06ae3c8a067c3c5003202e400180bf019e190c3ff8f230f524cc45fb40c1819e030405f83c50086006405c8003009e17b40a18bfb0fc23b8413e80c702222fc20a1c3c50032000c05f80cf018202e402780430bda050c0d790dd17ed050e5f58a9321ce2d8a067c0bf078a006405c80030086033c1a18f22819f02fc1e280190006013c9e48304818302fc1e2801900062f2205fc0cf01820f1402180bf003202e42e2804f034e050c0bd41a78fc21cdc770827d018e04440da417b8bda17145718ed321f222b4072946c819f0f1400c80b90bda02fc6238e9f188103061e28043017e069c00c80b91b46089415081a708f61dbc1658f60817f010c05f94f1035e1ea47418a0e817f033c05f817b078a006405c804f092218b406080e5115a43e487a8257032f173c6c240c1878a006405c80430b8a51b466a87a9015e0304998417b817e033c1e28019009e010c05c8643030205ec0d7821f243e193a0bdc5ed09222b8c769815506d643e49888b9a817f033c1e28043003202e40278473017e0edc40a85ed02f624845d7847300860edc40a815515c505ee23983c500860edc40a8019009e02e40bd8baf008611cc1db8815078a010c00c804f089633f20bdc3e315c205545d640bf819e0f1400c80b9009e010c2f680bf097a248413c8155215e2b1a05fc3c5003202e42f68043009e13ac1a1862d00ae42bc05f40cf82f60f1400c804f008602e431685c5052e17b416780cf29d637cc62381af06ae094a067c3c5003202e40bd8297008617140cb80ce859f190c3ff82cf29d60c743d4933118810c762658c44859f033c61787a926610a5e1db83c50086006405c8473102a0d1a129d0dd154105ee1e2801904a602e2088c0e5137e04420aac56f1da5051667181d31971026e243831c8033010c00c87e1052e1ea40d782670cba026c0a2821f02f64a24101859702a9026e321804300321f843d4809b222a0b3c348409b80861f8414b81af0f520fc41fb8473093220541dd83b901350c76905875b15d5065ea7d8c2e813707ec0b88e6c8033010c00c841504ce065c04d8f2300b50a560da8ce2832f010c00c8295032e4e7c88d42958032010c14a809b0542016a0dad0af1971065e00c809b07aa010c00c82950136065c02d831d036a186c2d8875d198506d624386310bda0fb466781b515c10fb623489e915c50c7604d83ec854317b42754295834e11ec11783b7093a15149c24253a15e30b20cbc0430032069c9cd80190136016c021929b0c62248c0cb85ed0c8e336c2b38ad2832f23e487c8eb1086e32e204dc043003241fc0d3847b062618a412780e1049603c404d416d8c36311a067cc310bda30ca054c61d09e2121c18e8271081900ae278861d090e18c41bb920b0bf222b445790f9109a437c12c944700c605b406780c9032e043c41788408033099c00c8bc9003200aca788b7d1552311c9d380a91871075e8b88c2c8153272c5548631065e094c09086470bda1594626833f18810066054802b04ce010c54b8bfb0bda006460040a983ae00ac5428baf0bda2ec40548ba883af18c401594f1008611c40eb8d2b052a337457183f5249a0a8466186af0c8e159439a8752852b00ac0eb80430bda0a2c1fa8cef20fe) (q (ReplayFast.packedGroup 6 0x8fc820866c832f18c400c819716da2dac138c4670995065e51b88ad08d218c40cb84cb0a322e0a0cbca37115a43e486f90f5032d07560ea800b19e609b605784dd0b064522004c8ad115e06340c190f9109a437c12c877d1a5e00220eac32f02c6002c0ea8573040a08fc00c8c250072310405784dd1d9a14840548c2c847f11ac30e8625090e18c42d1813300560ddc51b85f9115a22bc0c6818321f2213443f90df04b21df4004827104da14720eac16300162df451b88ad21f243d486f85191b0a173c5d841a1915e1b820b1c013180e002c009831d031e12240b1418f80262f220b1c61d06ee45a4457884d0efa031c7668bf68213521c27e813a815313f440240a58d061df2031c01317e1002e0058cdd0bda338c19e8cd4804343e487a800d87d61bba005c133040a0d0c0c7873d014a1874235800d0662002c0108c0f0e7e08fc2bf82ca80430814099873d00160cbc01c8769184d002e23584870c62529c0c8884b0e7e17e487c80a921be09642f6837d00c6002c446400d814a003401080bb821e11ac30e84870c6208ac07283690e7e22b42fc823f21f243d4139818d0306032486f82590fce173c08481a10bb9008601080bb18f9043e1158707007102ee19780390ed2330a01cc46b0bd202a4456402188d61cf4243863102660814a538191109617e487c836921be02ec12c400d814a0064652846b0e7a121c31881330bda0034072836905c222b46e285f90ad243e446b90df04b22114031840d0bb900362f6858908d6187439e8631026608140d583930042191c01c884b047e031c006403988d643e405481d4804311ac30e84870c6208ac47c88fb004243e4139884d21be00e412c40bb8bda43d4031822b0fd21f9c35e80bb113e043c20683b1126502ee17182e5106d02965be94f1014a02ec0b188ad01ca17a45c087691725058e243863121f243d486f87e70272173c31e8baa817718c40b18647014a1cf42438133040a17b42b488d7122e24ac05d88ad01ca17a40ea885f128e1fa43f386bd0cc90756243863121be0eec12c40bb8c62058c39e81330c8e15a446b88450bda02942348487040a43e486f825900c602ec170810f8456103444f83af03a902ee031873d026615a446b882f08d208141dd810f017610320b1c589090e18c400c88f9120243d445b916906ce02b40b182e90fd102962c48019171602b4052939c831f0d0c1ab83b907aa311c30e84870c620064a538191109621342fc90f511f60d9c323856507c630fc056818e87c718c4323874d277d0f561a18357077208141ea8cfd08d6187451b8377115e371442685650eea08fa1eecfdb08ae2b721eac61d090e18c409994a7032217b4425884d0bf243e445788fb06d20ddc86f82590bd2191c1ddc0630ad2235c005c82f108a002a1dcc019077230742f68c1f067a306a1dcc46b0c62081400c83b91946132c01543b98c6211ac09980190bda0ee42658184877317b400c8c9b067a329a0c7c6ff0f990616235861d090e18c451b8377115a22bc2fc90f9109a06140c790df04b208fc00489ef067a27da1abcbaf0bda2ea419e8bb08687004c00c83b90b120d0c114846b06ae18bc24483bb17860f545e680e506d20b8445688af0bf2227c87a887f07961fa436a851c87ab16241c99493004e1cd431e855f1b361be4057858d0f0a14f40b143bb891218bca5385ed109643d43f487210fca30021dcc01307720eec1a38343078712242fc819117f213145e643bb80260ee41a18bfb0026529c2f6884d115e17a424483bb17ca19e45ff43bb88ce12bc1b385e924162f146fa8bbc86872d8c2f68342877300641abcbd90bda2f6c19e8bd6868f0f0c36d434396c20cf45b243318032309218ec01316d10c1600982f980322f7a179d4a719b90ba6390939d0df616ea167c84d294e2fea165c0c7015a0e940b142a1818e19ca14bcb31093a2004016408f83c25282009c08f002605bc02d825f8c4a08c431f81e30b2a178c91e84e30fba175a0d3c3ad085252da009c4c90025027e2a18297288d004e009808f0542027c2b28231059e310204fc2a10026027c0d38c40813f0b2c30e825f0542006404f862d0c8e240445b88f921ea30e46b985350a8e30b43d793b9182d0b2e5be82a185424f2400941a78936069a150c25f00260a8416583df0aca023c11882cf19a90b2e2b2808f059608c41678b988597023c316848909a222b487a87e90e4215941188ba90c8214c416542cf8c8214c41cf82cb8ab613cc15642a18026097c00c82a1011e18b44718ba1091209e42688b97115a078424f90f513a636143d785cb0b9e108c5d48581055a3da47ee42a18c5a238c5c8418183022b6214bc46d09120bcc959840e84bf004c9e4816f15b205bc009864125ba444c001818184f22b3a0bdc5670c3a11ac324414381661bfc16c91590a49004e047816f0c82099c0a1849b096a4cfc00980a704bd050e3218180817b129c0ce821e812715940b34045a7f6078c2138015034a0114049408f899202f404781431b1a099c001846f02f618bc1308c3118ce4ffc47184931096159487a833719a10986317848907be1ef4607840b0a8e15c445690f5066e30ea0bdc08f04ce000c23781431b1a08a405e816f15622a8c569849301ca0b8438388af10162b1c1d5849f1295050e04780bd02de) (ReplayFast.packedGroup 6 0x96407d833d010e18f42d4810101fa437c457889121ea11a46f9822b046e081400c89e90c36039c6c283cd08c609cc04d8ca529221ed43d987230a0a0eb421481cf04fe00b41eb802f001e0652083c05f002e1d6c06ec0211159026e63e847f1985005e0158009045e037418d805b00be121c318846900322b0c0c0809b0ae207fc00b88ad01ca12bc55b83670cd1005e043863121f243d400b8259079a022c387409b890e11a404d8aeb115a132c23f8ab681bb017c01580dd00b61a5c2f2846901362bac45683770a6e226427c83f281bb00ac067c5ed15c502de05987cc80bf02dc004822f0026017c18d8bfa80bf02dc182805f00560024009805b0c5e033c0a58bfa819f11a4244827909a2301c5fd8be7115a132c05d90f517a636143d78b3117ee092c76640b78056004c05b8603019d02de02f80130c36195c2b38c0680bf00ac09b4039828e0a5a015c009002b259c2248d99033243f40768d3d0ae64e24220809d011100260098009002a00ac01c8bf10c3a03ec61c805f10b20dfa02fc84d27da2b6201cc0390056005400480dd00be184c05380bb0529017e07d801906fe216442682f3192900e600a8ce90056005400480fb007230e402f8ad88073004c0048015005602dc01c8cd481bb004c00a8bf0816f00645f88c3901f6017c05b812115b102de3188c9519ba529c4258c6f21f2475a053c5730a15018e0d594a718cd00e62b981150236142c09d84dd0b32457a015cba1002b018c01c802b0c62002407d848704b2216442690e102fe13c400a825280c700ac00a80390c62002407d848704b243e44568859109a43840bf822509e200640728ac3020e17a40538acf156e02ec0b8402b80262f2400a801300562a3c01c861d05e222bc42686110ef900ae0098bc9002a00e430e8013003200ac45788b5109a22ac3be93ed050e031c549862f0c8e15948208a90805700ac00980150072002400c8063024e12242f4846b0c3a37442578a8d06ce0abc27f89b280c72a2c268848317aa3b7c5eb402b8026005401c802b152d005601c8009002a18c407d848704b22164426861d21f222b43be80c710be536c2b280190242018c05b8109294e311c06e8fd48213006405686fb273a364c2c68c1a816f0484243846b0c6203ec12c90f9115a12bc14d8c1680c71874426877d090e11ac257895d21c208a407282fb03560f24221401580262f240048013007202dc03182f90b12006408486250a1600545fe939c82130b3c0d040bb83b60ef205bc03908d600240098121068e02dc5e38bb9090a13ba05bc1210c3a004c00c848922d222b445790f5109a1df406380b7078613d45fb40b797ba25ec0d540638242002201cc00901f6006401c831d0c62121c12c90f910be22b44a3806314e62db423385e9095e2dbc1b3800b16e1018e24384690eb603948b4942714ee29d41b38429001629e201cc009063a18c407d848704b243e4456812116fa03945c3400ba77e1c8419040098012002c61c401192822164006400b8026002401c8571002218740058bf100c64fb4425884d21f243d41a780a5801a016a031c00b00122b6201cc0110c3a0024009800b003200e45df8a9f183230dc318846f0ace191c47c88fb21f2213411e817f002607445df40398022002400580390c622b641638ce88073002403140119742002605b800909e2004c00580390ae202ec0528367150e41e474787350d1600440598f2e814b12242788019177611ac30e85f9095e06444578bc11786213405240bb8c3a1b1a01cc4f1002600ac0bd8bc6805713c430e80cd27da0dd46e88851090620f460382c70ace18b40a7805b010a088c0f48be68013065c05b800b00562aa42b8846b0c3a006405d800906d2043c0848aab007243843be94a702fe0c045588225238a18940538bfd02d500e6425884d21f243d41a790df00723612084c01908d602ec00483670ec62b940b194930ae21cd42af835f07fa1d8c5728f5d0302042424e940282c7043c08391710bda2b1a05dc0bb06d206ac39a876327d62b948578ab88177121c25788ad21f243d40a090df1b0a18f401cc5cf15c900ae00580b7032e18c4235801900562a6c55384cb00722a6454e80bb06ce0f7205dc63108d6132c243861d0bf212bc0c68183115a22bc0b193f48057081400c802b021e00241b386dd06ee0f745664009890e18c4235861d045217e425780bb001100ae318846b1582132c01585ed0309065e009800b152d02de5be831d0016065c05b875b115a43e486f90f51b0a098c10340b796fa002c0cb831d016e186c3ad88ad21f2437c87a8baf03aa361205bc75b115a43e486f90f506ea11a42438631113227a42b28ba7016e3612103c5cf00b507562e7851900b5065e0058a84816f173c05b413780262a5a04fc61d0452191c47d8901109a22dc04f41079096529c57140dd9b264e72005c7f7001502a608387290e4e0ec413f404180323272005c13701ba002c32187ff0082338c0da8cd5015e13742c18521015241020b1d0f9045612541398206826f004c5f880dd832e314c005816303aa065c5db8019195e15cc11f80af09ba3b34203852101ba04dc7ae8108847f02ec639419783aa058c0058197047e11ac318826d0996303211fc00b02c607540cb861d146e22bc426877d018e0ddc6e28565040a))) (q (ReplayFast.packedGroup 6 0x27e1d2816b02da04dc04f8af1162a08a4a66810c813f05ac0b6873d0c5a04dc099848904f21c0430e809f028e039445688af21ea09042b48d850fd2032446c85c90e4e2284a0341478b8a04dca66814682db04dc58382790e6505ae2c4816a821b2cb43e4810c82d703bc37a416380862caa0a7c1371681052e379878a828f2c6c58a82791625051609b8afe827f071409f414384ce2bfa09fcb351682069c5aa41398eae416a05cc71b232202e209bc009024f02b42b989b082230e1495e410f86d21dc2044c573011104262b8839e820f11bca4e40db890e12a2014c641005102e62c481f080631714018409188ee024205bc11b096d02be0d58c56814b08140cf409b878a08ea049c3c5017101f607182ec809f0f14027405f81b61d7a020c2310d1d00ae1b4822c805308c4218401786d200a2007c7f513d1002600780410012016c10a821c801300ac004861d001e005c00c8c411d9a031c61286730042212a02cc6830ce50106007801704da3102015c013002e2f22004c0170012003c6d18b7c802f010402f800f0056016403e93ff10964fc400b407d8c3a0354766805b018e008442584ce80bf0024007802b0082368c02f807d253e12fc3d287a10f5e1fe46f28105170e15dc0fd83910d4501f602c8009001e368c020805f00562edc72d8b8727e2016c857883b172d017e02c8009001e368c5424059801e09b4015c04100b200ac007863115be0b1c9ff8cf31096184c00b402b80120104318800f002600641d080ad005611943d8939b038a05fc02c861d047a212c42690f911f6095432380fb0125016600780091b462ea2020c00927920102026d3e30556244a020c013180e004c02080590c5e013202cc009001e368c18e404d858e2a5a020c009003201041d086ff00b101060098bf6805f0b0c404402ba77a4d341d080ad0b660b4c3d8939b00fa06b40ce820322de0b2433582a2801f003c623802f001e314c015800f00820134004861b1552144c4b08c16805700ac02640598af202da026c041001e0cc402f804d00b22df202fc00f00820cc45be94a7109643e462084010ddd016630d84950c62529c425884d0bda43e487a88fb04b20f3432380fb0e4215942b38fcb189501365398059154101060c7800f80124f24007805f008200240268cfd1cb6258463e405f8082004c5fd400f8082003c571404d8082003c004801315c62fec0268baf27fe212c87a8ced16f212fa026c631175e4ffc163804d109600842e18cf4809b0b1c675404180820134004929f0ff2006437c84f70d5a1aac352800f0bda016c2f581430e6a070a026c009009a010400785ed00b6171c87e914d01c2169a026c00f0082013402f861b0136186c02686310012003c020811100ae191c5c388f921f2170c41d869c81374fb442585ed0b86016a02fc019001e01040268ac3150a0166a5385ed1096170c572404d8026003c54b83d916d1010600493c9001e004c020800908ee186c56f8bf719e6144c9e38c748083004c2f68009001e006402687f900b62fdc020805921f243d43778d7b038a1ebc3e987d70de61eb43c892ae80b3212ca538ba8809b17b4026805b17ee18c456f8059058e2ea202cc631174e1ae4a53404d9716326c55e8bd70c620b1a017d3c90011003e007802ba7560022007c00f009a2ebc6768d8f0ed605fc0e2854300b2212a007c04d0056003c004801900be02bc0178d8e80bf2ea4a53884d0ae60d3a026c013001200ac5fb80af1b1e0064017c22303ba070402983a108a500ae017800f08da004c00c94f1249a017c05786310056363c111817f038a076c0e0804d047a212c42690f911f6095432380fb0f8d017e5d785ed176100be00993e4801f003c00c8c9d0ed607741f3400f8032003c654402b9b1e02bca67822302e6080a007c5ed1949002e06e80e4801300240058c3880130024005860b001d0026004800b001e00ac0ff8cd4805700ac02d800b0621003e0058ce9001e017c017800b0c5e00242b386471676396c0d48c6f19aa15b4a4389931d06101c1b287a52279003e02f802f001618bc47c88fb112233a487a93bf1af61af400590f906fe040407e86ef018600241178019192a1c8c2368a1d18de003c65c8145075a073c20487b3063618f413f83d71676337435481930cc5017e009800b17e100be005802b15b1005e87c90f50149003e24a847e80170024005801703fe003c6204017801e005c0c7802f115a0024007800b031e00ac11780210ba500be2438019040212bc1bd8c528017004c015800f002e00bc02f84870c620064100816d0c8e159404d90f910be22b44a384af00160d9c62086f9016d026e318816d0c8e00641008df3090e096407d813f095e22b487a809b182e00343b1805a8137121c3188019040205b44f48c528017509c0058429090e18c400c8c230a0e307202fc01917762f0c233861b0bda18bc24489e900b62f040a48bc6805f005c007801311f243e45e48dd3090e240445b88f90032080460b84af0d5e0d9c0eb400b890e12bc1b3837b05fe002c6154017801e00ac554400f8056041c02d8009045e0c6c015810700b6017c00b875b115a43e487a800f0c7a04e2007c02b020e016c02f8631090e005c3ad88ad21f2096407d833d19e600ac083805b001218a402f8631090e005c3ad88ad21f2) (q (ReplayFast.packedGroup 6 0x151a02bca97009f00c402b8019008611e4049804f215e05f440a8db7076e32f2027c057009e00c472d804f00620064021863100e206bc6cf8725128e4c6442f81c506fe4c0c07d807d0442027456f4071819e024a02bc0571912015c0a6803100e2140402d80e701fa187408040fd8ace18c4018864711f6213407e810181ee2e1a073c0310ace18c4073864711f6213407e8b870c6206ac24a80e7001e31bc23b86290ace00c432388f9113a1c8435b80fb0c7a170c1b180870b52060a07ec031001206ac2cf82c7160101c60a680570be2067c590815d00e200c42b38495035618c4115864718ca1adc44e88f911f6040407e872321f21bbc2e888d10a56064c5c3419f829a159c2f88031092a015c0d586310456039c3238c650d6e227447c88fb020203f439190f90dde1744468852b03262e1c0ccc0df1641064e426846f1ed634bc3334057829a00c472d80570c3a16c40c9805b01ee2eda0c9c14d0062396c02b861d0b62066403fc15d176d015e0a68dd310be251c01893bf0e4204146f287af1cb621641ce85650326015c0cc805b0c7a0c6c7e5807f046a04c20ccc5f116b5015e0ae8caf0aca21340188cf300ae0a84820419380620e742b28dd310be251c72d84910c62064c0418199033e17cc19b8cf4833f00c419b8b52833317b42f88b4c832700c4004850102fb17b467e4179845e174a0a6c14d156d0576018916700110536561814d15ca05e40ae8aea82f300c450980f70d2d057631884910062367c4a3885f04b227442b280fb00622b9419f8ade829b00c457582b90e4a250498c884d039617b45378ae30012459c5098a8513a219cc34183f2801f119c007414780622b0c2788b90827f00c408bc137165502160428af882272da454b87bd180d006e018801b0011037e01890e90011030e37e8a6d06ea2c3a05fcb9b173a42645af40999676459c274408580622d0453784f115fd01e6018800900322caa028c501001100c6018807900a202fc33d403180f20a343228085006201e40288147027e1fb404c805b26f211140a985b90df2160410887d6813301e402881470fda17b42dc8113022d00c609f807900a2051c04c87ed012600c40618693034617b408b40c380f201440a38093035604fc04c8155086a48942b5408580f204fc2874079810a43cc3f680791316176203cc08521e604fc3f68099018600f428081a30bda01e2061c08521e61fb48ba845d027e021487985a50132014404981ab02aa0b02042d0f304de0146028828d0186014409f85a1010a100c8ba40858c8a014406f87ed1886176423b93b30c12124409f85a506d6374c42e8889020a0b841a082a505ee18c4314814d086a021406381f9049e1bfc0be82d881bf014409f80c30b421fb406f85d9046205e430493b3089a17c402d863f0cb205720bed405266105e6028813f0b4a19d43f680c30b4219548ba83d10e1607e4203815d8be601e206fc0c300a2168433a859f109643e409f85a50fda374ca5a86088187014409f87ed0b4a030c9d784c11886120424c85d90c12374c082885d111207e42b0836705ee0b841a090dd26620a94a02876c81871fb4a5a80510fda13041b3867508de04fc2d286090186126ca0e847522ea0b8406693ff10962144a258641110a220434491030616122c07d827d03f20d04152876c818701442ec86310c3a04fc2d28609018621644268673294e031c03c8ecd03f1006e0bc81990652057400d80de82f310640bc844f08fa091c0be84b282bb19040d2819906520574191418384960932028c0510fda0e3437d932482d71be420240518fe643cc09f8051007a51b4028871b21e6101c2dc4051a1e60144255411d8852060a028d0f30d26047402890f302d6045c87989ab027e16e40a4818f8bde016a0b5c5b900eb1be42c0830909ba032c28f80750496410208ec7f300a243cc08e84c90cf504760c9836b21e61fb41158dd3031e216439087df023a15c4906815900010146879869321e615ac170819306d611b4879819f09261fcc30e93ed019a0f442fe884b10a2175438590f91102374c18583cb027e19ec0b585710c82127c02891031e960aac7d0419fa1e61a4c879856b05c2064c1b5846d09261fcc879861d27da17f442583ad21f222146e9867b1972127c0f0843d27f9067624b8600832f4aec223867c832b1c440ac93b50a7d064e09f90f30a1d063e6e9810509221dca0bac467085e05d20c6c387127906162b884d48307119ca47417182421d8a0b6c7c30fda4f7a0b5c9ab19721a4c2b5806d075a0b8411488530b3d04fe3f6934d027e0a320a3c7f31929009e39a802702420d5209fc7ed074a1bec923869a80c7018c5bf411d98de17dc65c410d826e001c0018b2b044e0062003c08d1a0a002c31685c5026e2d045ad806d04f2132c59a8b21000e1894a8240f98b060d72005c5f1026e058c00586bf026e002c9d5853b15f22c84114846f09261fe43ca8b1105c2341457f86e7092e203c425809fa94e19cc5a78033818e3b345a5400b826e010c59581371682027c086800b026e010c57f86e701f20e4c37d82af05aa00cc6c98994801704dc544800a821b027c2c481370a762bfc57c80211096529c3398b4f018e41045a5400b95fe2c840058b10819304dc57c409f811a04dc2e2809f072604746f4845b027d) (ReplayFast.packedGroup 6 0x7c42590f512f617cc670831b19b500ce01980110c82001c249862f000609440188059023e146c2b9855d0e421b4c1e6873b12921f7445b85f30d2a17c405f405994f609c4541403380220234317800315b209c457540078066004400382310c8201fc3fc805900e214c42b88109255a4fbc03d84ad030a13ec5a5405980fe00cc02c8133104e207203fc03300b2021429d834a80e300c418d4033802200cc0034059800e00446828a6f000e00446828003078a00c4004847500b2015602a892880b300c40474007800e016403f80310022000c03888af109a021457c861d013d01fe5a08059800e04cc0188009007a14040088641092618bc001809908ce132c03888ad115e43d442687e90bda1c8402c857128aa019c095829e80b300440018cfd00fe33cc30e8058813304cc01880090a0200443208231013215c438d85ed019e337204cc0310012026436c4007810a026c249862f0022000c0188b4108ce132c53780070a361c841e690c5128210a442680e715f20cb4a538b4e81cf2d4ca008b3281a715c438d80cf8212101c1c094550177021c014409b806204dc00485010022190431780030462033c23384cb15d615c404d871b0702060408480bb03d5033e018813715b1026e0188137011f00240678500810b00440bb80110036021409984930c5e000c018809b00b6023c2338547115a43d43f480c98e4214545a5409b8022006c31780030136023c23384cb16b602a603a8b4a8137004400d8826811f006c5a04085802200c4320808d010a126ca298265267e049453781d9005a0ce400440858022023401880850a02004c53740858022000c018810d0302512c53740578c3a007a02ac62508ea126c1188641096a14c413281ad01ea139c047854928720c52027c011006700c4015d4b100110046019802b002200c402780a700a900ce015801101a500ae008804f00620512008c011005609dc018804f014e00ac00884ba80570044018804f002f04dc59040118062013c09b809b002e004401580310066002c0428057195102160188209001616242cf884b109a43e418f834f0dde338c10783a70ff242ca019c031001600ca02bd3f10636021c11980848057013c00b8011006204dc04d802b006204dc2c4814d0062167c426834f2a0900ae018800b0b1204dc05440118056015c008861d006204dc04d85730192378465493f119390326018884b109a43d41a793c11a01015e0088031006704dc5aa93f11695004630e8031026e026c2f88011109a2cac0198672805718740188137013600ac2b980a900ae0d3c4268de1029902a60188b55169e2cac79c834e80af04c4018859f109617cc87a93c119e900ae01881370735005e00b8031009e00ac00580a900ad00ae0188017009e015c01580a99762029e18d823308c2021605382b6805700c401581cb26321c945db40578b7a00ae01880c8802f00c402781370136015c042822f006203b407b93ab0016039c31484910c6208ac5448df106363134100870b148a32a4087842f09be4314a6a802b002e071c05440f78062002c09b84db16a9039e26d8ce2810b013c02b8085006204dc04d80f70be203b4117863106363b3464c846709963402042c031045e021418d93ab19c502162f8808480af00c40278057026e026c0738101027e2a2431e8141115a039415a8c24827f00c4027800b0be633da080c031026e015c073800b16aa2a2431e8b1102821dfa02bc031275604dc04d805701ce03dc080813f006204dc04d814d8be6329209fc031092218c4233842f218a1ddca6a4101820204c62f98c9e820318c423384cb0be633d207bc0310c6204dc5ad8271027d039e9d58575010b00c49d5814e80af00c409b80570be200c409b808508ce2caa042c631099617b45a640578b8a2ce2027c08500ae013c57f85f10c06016a042c031001200f402b804f27ca00c4004871b080e2fda02bc04f01ce03dc02b81ab00622e1c590859f0be221346418571069d015e08080570c62013c01884911ba6217c4a387e90e42021402d84db0ae2490c863823500f604c2042c031009e039c07b8101215e05342f88155010a2cd41d98b10829b03dc07385f115f1040607380f70136013c0188a6f150a2b0c2f8859f0ae21ad402d40f781ee00c4004850101ce015c02790af0062002438d82ad00622ea465f84f10766335207ec71b080d03de55b80e701ee013a008c031002103de5098031001214048578a85159e0ecc56c846b0e7e08f456f817f21b9039e11780570062174c02b804f21d201d42f8803100122d2a04ec4db00b5015e02b8c7d006217b4280800901cd015e02b809d009e03dc01881051bca1ebc0188baf19da13c425f8cdc81ef00c42f685f30a02016c004881a80af2b8c027854d00ad027604e80df18fa039e2f98b20813b013c04e84950c6200c46e9885f128e1fa439080df0136039c07b835300b503de01881051bca1ebc24a81051ba608ac0188ca5169e13ac5448175188e3374236836b05c20672073c0df0bda17cc40e409d809e2a2402bc28b006200242f88a6e809f015c0278c0680af015c027803101ce027402d8bd300ba03dc26c409d81ce015c027809d17a614bc38585f1080e2bea04ec0e700ae013c0ae84d90139039e02b804f0b9a027602e8bd281271224007407188ce)))) (q (q (ReplayFast.packedGroup 6 0x509c45690f50c624e5c3d790c50e42121c005800329aa03eca4884df038a0b34212400d801600c40008005132205e2005c031000a00042178467284e22b487a8631272e1ebc8628721090e17cca6a80fb0d92000c19a8cc2800b0014005822f0062003418d8ce2801b15d4000400b8be20002002c9610005000606f80431656000423380050c5e037c005813300622cd413c842900b60324862400181be2d040008a4100050016002801d091218bc06f800b026600c458884d1115a22d487a88ab0fd21c840078565169643dc02d85ed001a2d3a007c0df006218bc32380b1001b037c0548000800b000c002800181be002c0998031001e00040b18b3504f214040064001a1d201e406f8b5b01be003c0058567000618bc8748b41093204cc117803116222cd423683ad0002016c0488aff063602c432388f90712519a000c00f01be2cd4247862f168211dc0018499008608bc01880c10dce1edc6b985ed0c8e2bfc4a08b4f169617fc40582890196000416f860f2171003e06f800b026600740b190e9001b030c5ad803101be010c244801b115a43d487c862f001604cc1178003001e02c418d805b001a050a00ec0df1682000c0a1883b0005006e8b4801f095d005e01880dc800b11f41178dc30e6a0e1c175849d003a063415d800502ae0c92005c00b002e00c409b8003026a2d52005c031002e04dc0868aff0062005c09b80ed001613d45a5400b8062005c0058629026e4eac5a08dab0bda006a00fc4671605006e24a803116160084456920b1699005e53780030062002401d8a97000e00c48578003045e00241a680171586056c56740178062000c004803b152e001c01880090006300c0c04013814e2d52008c3870835001e0188009026e1402001c007002208c4018802b0026081400b80031a0a016c18d82988007005c0158011046200c4001832d0139000e00b80130036001c008800300620ac402b94010ab231bc2f9801f1701005e2f88013800e00441188031005200cc00b8d050a0201c40098b1a8067001c019804f164100ce014801b005600443208007046200c401980d300f500ce0188011021a0152014c007002200c401480171a0a14040098b20802f006c0038011002e04cc280807a802f001c00b80508053001c2f68c7c803700ac0088641046200c42b8862900360424298802880370044019802b0036023400385f10aaa052402d402b8022001c11880310c5e00ac02c80631a0a01fc032831b00ba14046408b83058e3042032c0070022000c158806511f621342cf8b8680cb001c01885f300ca191a03fc01100c634140158007046200c42f88ae5063617cc558406380b200ac0038011000608c40188063063617c402bc03118d22e0c244805680c70164015800700fe018c2f98c7a80ff016400382b1005618bc0088003006201fc28d872100da1acc637407f80622ab453a8489003d016601580110462023402c807103bd016602c8011005605dc04680310c86017402d850105fe0ea403f850d0ffe3aaa03fc0070a9d01762f8802a80b300440468055800e2ada015c0071642004402c8d05000e18bc019802b00fe140402e847500060f1402a407f8062004c5808b1f058e2bb202ec033000e0ac402c802b0c5e0044018805d0ace191c47c90f51ae601fca258c6280ff001c2f68b18805700446828007006200ac530405980660164003807f170e05ec644407f800e31ba03dc03100262c0457683df1629018e00382b10c5e004400180310ace191c47d884d00c6019e317809280bb001c2f68c7a80b3001c55b80178062005a028c0070062014453040338332001e0198133000e0044118803100f60164003805d0ae200440bb8031006604cc249862f000617c42f9850100b6019c114859f08de212c87a83370ff230ec0cb82e10bea32ea033c5f3010501760198133000e0044118803100f60044003805902ee00cc001806729e200c431785f10be60814249805d0c8e082c6758cf50aca0efc2cf40678022001c02c8177000623ec426859f0b79016600880330266001c118803100f6001c019813300b20044001803100ce01b42f985f100b6140403f8261010705245d14067800e08140198133092618bc0088003006217cc2f8806700b614042b69401066e0c9c1d489411292382c45b86950169016600880330266001c118803100b201ee18d81de80b300c400385f3006604cc2498011000601ec2f8805b00b21c841e68949116e1a5403fc14919a101662b8864104624ab4282805880f7001c0198133040a004400185f100b6019c2b6850d21ee0cf44c984f90fba1cec36881250b69019e317869f04e2020a014d3ef00ce01bc09684fb010e00a4079878e80df150420384e70175016603385710c520d442d485030c2e092c2cd82168067001c249862f0022000c01880330ae201bc0bb8d0500b22b94542859f109643d43f4872121ee2b7a037c033000e124c0088003006201ec037851b065a1c841e689411292213445b859f0be61a545cd406f80f600cc00382050022000c1e28231006217c402d831b037a1aec7d6806f15bd01ee0198011011a0a2c02cc5f1000d00ce0038011000608c4018803302ee34142f88ae5063601642cf884b21ea25ec34c40598be629fa019c007092600440018231006200cc30e85f10b3e) (q (ReplayFast.packedGroup 6 0x27e0008ce4813b0004610409b80022ca204cc0011941024e0008c90812300045ab408f80022d62046c001185102160008c4e810700045cf407f80022e3a03dc001150101e60008b8480e3000463f406d800231aa033c001176501960008cf880c70004665405d88e20d6a02cc637090e10b40e48ac9202210e420840578c46446c01940558002339c2be800119ce18e432680010c42339a028c46b253250a2027c7ed04f1012e9b58655069a52c40258042809b0004643404b80021fb464380011cb63012021c0011a0500ee000803b0e7a35bc1f084c3195a33fc23384890c6605bc60284cb007a321c8b888ad24160c1c628403f8f3646fa01ec001195a006c39c8ccc807735bc01cc0011a0615fc9cd804d0f6100d630f82d0806735bc003802b9ade002402d804500021074874802b0012016c24480330fda00c41ba81b9003600dc7798038806743a4004805b0002122420e8037006a00cc2bb8020807300047a1837f0ef2321a01bc001180900d600084d118a100ce45690f921ea0caa018c00118a100a6014800110f900ae000843e8053000456a8aa506d22aca012c001083a0032010c00119e1007e0008c84803b00040828c8680370004476400980124f3400b4019871a1bec8df92e3248e0792004cd6f000232b400c8961001100660008009000e2ba420e800f199a1c7c991400f871a4d5415780370c29002600c93cd0012316400c9365099243a400d8019279a00245ef8c952432003a00dc019279a002456140198012004c00bc0010665004e0008cac8023000407f400989920022006c00115d1002600693750002321c0049375001900260008009090a00342338ae9180a0dbc1158635020a37cc76980350fda216442e90f9199a21fc44488ad09521bec0088c5105c23b1402583c70e42009418640118df6004438987190e85004600084330aee33c2006c00908ce12240068ab719122f4c1bd87f101ba12ba007c635048637ca006c00908ce35bc0008ae9180a18d400081030fda37ca004c001001200340078651190d003e004800d0ca2000423b8ae9180a0414115936b18a21fe479b8ccd0bee0972006c00d0c9600243fd800d800243a43198ae91a0630146438c510206041439282e10fda1d52004cd6f000f000467340058002530a001c573024218f405b87ab02c9000600182670062001400c8043026e00f40048001000e2fdc07e93e4800f00140218007006204dc00c80031bb242bc0068cb909e22b3a006c38707820042000c031000a006402180031bb2000409b80070c5a00340078be717e2123c089400f8062001400c80430006376409b800d0012001c8578ccf036a05ec567400d800600c4002801905d6376423c86430ffe38e471d8684801300040048b690062001400c8003070e010c0038001215e1c6c4ba8129172d00260008b690062001400c8043000637640008643000e42bc3ff92c5172d0016009800f0062002400680030be6029c0024013801e17c40068ca8801f0034018811700130024007800d10262caa004c00f000600c400485b700620024007800d0002000c64a814710d22f7a007c00d000600c4007861d002e18bc6578ac30ace0b1c6128d150025005e007800d002e32bc0bd8c94802f0034561401384ce2f7a007c00d00022e42006c00f001a00c400985f10be6005c07c80a719dd005e0188137000654143378cec802700c409b8b4b006204dc00b80130c3a005c0188137003e007457f4017806204dc00181352a09003e0068031026e000457c85f10be62ec40538bae801b0034007862f0006005c00d850100b6008440d85f3029200fc67640218c3a00c401085f30b3e213447d86470ace33f406a8cf2804300c458882c716b5006e00b85c50be254145a584dd00362d6c37c85810a3e101c27d87110492154a00dc61d0c5e000c01882c702f6159c5888b410c8e0e0c23a88f921ea35cc9c88b34802f29bc2f885f300b62b8c06a8ade801f00340008af90be217cc02d8baf01aa2ea2006c0310012003c00b801b0062002401e80070bda00c40048003001a008413c84f1005203f465f913517ed00a6661913527c90086018800928da03f466a400d800e17b40188003004209e4278817b180e33f40068cce80431874003862d000600c4a368ce90ace191c47c90f5004235cc5f8800d1971006e00385ed00620024001801b070611d4494861d0bda00c45718adf152e0076010801d1d99006e0188009000e000c5718adf0302101c766871d0e2a03d40718038802f00a40188009000e00040018a85175203f45db801709320e0c23a892916d2354c8578b970576162c0554017800e0004001803100da2e8400d848906f612bc00b913516d100a600385ed00620024000800329e22e8c53f802917360e0c23a853312522eb42e08b62805300040018067175a0e1c37c871b0b024b1a00fc0310be2043200ec84b0541006e5d08279172d003e1a68002801b078433880bc80171cbc3a440058cde325a000c00b000a0004052822f006217c418d8ca88017001400080a502990016001800f001a0014005807517ed0036001800525ba0032007d2dd000b00c40028001085e129432187ff205d003600085f317f6002e018822f00160c6c01880050002119c31886c913223324000800d01da00c4002842f08ce) (ReplayFast.packedGroup 6 0x324031804d071a403438f863706ea02a4018807d0fda03741e980350e6a1ebc15980b10fc60a4a03ec6fb237e1f5c923879b041a240c0a887a50161018e1b78707201a0e64018404583a602a201cc00d007a00e4047403d812200f405b8007006e01140068017002601f41d6842d00861edc4be90ab039a1fb4390836f06ea013406f86b0808b02dc0488007085a00f401b8043012e026c054809d074a011400983ad21561c842918020808b02dc241820506c2013408f80450afe018a04ec3a5016e01ac009857f01520eb4003842d0b5e42aa04dc03d0133010401b4097812200f401b87ed016e001c2168041015218cc3db945108720372048c03d01221fb405b80371a0a005c009897d00f902469d6804280fb0104054403d808601f49d6807d0086020401e80b700aa10b424191fd21f222b404b84a908d6024204bc055016e47f442c884d085a0d9c04b803106d2013437d8099013602a42f781bf01620eac852409b8df64de43ec86fb0f4e054c2c4878881330324a1485390161025e1b38055016e07242168251040a11e414786fb1cbe025c7388fbc812311a404880c8807b020403e804300aa004c23380b7075a10b4241822b23fa00f442c90f90152224440588ad01b6026c37d8098813705fc0c3818b019202c431391010a121e6c71e8030810301f402180b7091a001c006842d23fa43e44568d69010200c204cc6370aa21ebc3e783da81030f94010407d80fa026405b87ed000e005c0408012813301f43f6804300aa02dc564846b08ce11a40648013012323cc018407d8ff2010a03dc187019a3e7c95f8f4880cf0e3c03387fb0981019e15780670f5e12641c79391098249f422487ed038a2b7415380fb0dae00da03cd05102724072039d0bf0e824302033c49d0cb64ef2028c10f006d002e00380f5001e023c0088013085e1274157838d201a0dd401891291a820a74005400f801e03d2024c489092601b2020c04102ee0144010814901e9011e38b84a302590106064804100920e54023406586365322023c04700920104009803f011e061c03284750c7e08c4033841308be1964a644067893618fc13281ed01ad0196024804108ea0d9c0328d5b025e0bac0f681f300fa104c01640658082126c0248051009a0dcc50680428083099c020800700be0142020c03f008e01040638013011e001c2448106808300fca0080510092011c02080e70e36023c00392e1003612240864041807e5004133804704621fb4020809b015e02f4049831b090a10b41f48098808311bc3f6805104ce00fc118831b011e02c4003804d030e0102024c05100920334018404980620144032873d01ce1fb4118831b01623584425888500420cf407d812f00920132032c03f011e11c4028804700ca039c65787ed030e08e442688af09620272032c051008e4b74009804d06d64b742388229030e08e4425884d110a22bc032849b009a0b84249889f0bea02dc69981f508790196a0080b7023a001a02fc36f00990146023800d021e047c68280f71a66030c02180b7002615fc02f80c9045205c4028804d0e0e00c202fc11f1bd606c40b24047802e017c02340638df647c472f807305dd014619e80b8808f005c087803f008e01440678171012101460238017023e34cc68281330186043c028842d0182018c37d83a509421cd4a0180a304d1014602380171a0a04cc061848901b2043c02892dd0099014611884c300ce0c6c1f48064808f005c06c8d050266030c08f8d33091200fc022c10f0086032405b808f006210b41b48051065a02c2020c61f026100fe6b793fb03c6088c10f8047024a08642ce81b70aae09d4095804529a21a349fc82bd28024b3c6c6803f010601ec03c807f017e0dbc2148467023a38447fc9029115a0cec2fa403f83c64fe422a93fb0446087c02380410c3205fca0094d1259e363401f80d50176030423581310252032a01fd3fb03c6087c13a8125025604eca688223008e4fe422a80410c3205fca0092cf1b1a027c03680af016a038c6e089030fda00fc065409fa9a200349fd81e30446087c0238125043216740db855729a237b43dd93f908aa010430c817f0d1a027c23581310fda032c37d8184813f36340898129013d04c66c585468253052401041178e8a06ca061c0550185044e08780c30e7a03d202fc05f023e0e5c6838deb08a207b40f9813d20fa057a087c2671a0a001c39e810f020a1fc46f1410f9a0a001c24487f1072e00c423483670716013408780b7076a22b4181842d02de023a087c38b009a03dc6828007072e00c423483cf0de202a2044c3130111043623584a9115e2134a1480b0820f11ac18740dd89121c12055c429075a041c30f878305fa047204ec0430ff633a2046c09d01ba02ac4be808c820b001c1b8804c820709ac0104101871235bc02640cb8fda039c3f880ca810b0dcc1b5808481ff0dbc2358229019a0a0400940fd852201dc3a6875721ad00060008bce81ef00041f040f580021072079c00115f9039e000810281c700049a740df8002454206ec001161903560008aca81a7000460940cf80022c72065c00115cd03260008bb48187000456a40c18002318205fc001172902f60008c8c8177000465a40b78002333205ac00118f102c60008cfa8157000462440a9800233fa052c00117c5))) (q (ReplayFast.packedGroup 6 0x20c7cf4041826600d402d8077215e02da016c011026600d402d8205008601dc0bb802d008e03cc0fe80411f760de41b9808d215e0212020c03502ee011c099805b00ee01f44be80a4806b010401b80f5006a1f0c102804901120044021807700ba017c032ce5b0201017e69b806480bb125c1b384b9088e11d4036841e802f0d9c00b404981ea011e016876e806b03d402180771cb600441028101006a0324044807d007211bc28c884b0472031c068831a806b010c03b8e5b12c20132016c4ed0746040404980771cb6010a004d14d1066236c070817323e600b40f38008805735bc0158047006900ae01584970972111c4a5402b805649a201ac00d01ea268c007402b858a01a2012c321006d007e0128d05004a00aca2593c902ee007c064849f0086005e00b8013001a12e423a803106f201ea015c02b004a003429680a902ee03241d1810100ee010ca25801f122a02244a0884d00ba0e54018402980620da40264025804a4b740038035004a00ac024805f001a005c01482010df6028425788af0146032403a8002814700c407f804c814300943f6802b04624f7c320857102b204243c0405f804a0cb40154035804a00ac24f871b0c8247042b88265024a0e0412240258086043c012402b8056010c0878025289601040158043021e007c02d80338bde02c2015c0a102664f24007c00f011e02c402f8041031d003e39e8019002e02c400980a30092005c0068033019200d400794a7109a22bc00384af0fda06e402d802b0f364cc4001402b8b261beca53884f11be064430f85ad0056000a051d13500bf005c006805f006e02c400980c90e7a529c42590f91e860064005804c80bf001c0068033006e003402f808e8137119c003405184a25334028408981360322043c4670ded01be0b984d680d735bc035403f81121f0c31e857909f2395c0fb81ef0b0e178414281150c0e00fa031c0a3003a03242358031006e18dc031863d086e013426580e5008605044564063886e18dc00b846b009a0da426580e505c2010c45688af21f221fc0a080630c0a1d9c043401d803a01bc051d4cd002d0286a66800c80df03242358013299a00348e080f5025e15c438d804d00de151c1a280b0803b03240508037003a0034035812701de15cc0b280fb013f004c0478637085e027a00ec0370912032423580a3095e22b4005801c814703d41b3836f009a0bac39a8282814300dc064846b002e049c07785730222013404786370e7e132ca128043278602c2000c001019211ac01b80a9020a1d6204fd4e712b9027601b8dcb0151026e0c3807c80c7013404794cb0151011e0f487b0804715cc0318047004604541f740478336086c0ed82a9014205a201ec047007902660878095806e072405b4085869a030201cc08f002602c405b80c908de17bca1280a9109643e48fe8098803f13b4047400f803e003c02183790071007e091800f801e007c39e8019000e0dbc04a400f801e001c1bd801880db0abc04240098012016a00fc01f00860dcc0364085808602141bc80d2812f1c94109405180a20062035c3a100d60e2c026406b80aa025c1cb803101ee01ac7e280c90ae6027430f80e5115e21343be80c7013d01ae07b808f013601ac02a808f072e00c404e8097019250a442688af07160394026409b872e00c404e809702020e9c9d580430192043c30f8189006e518404d884a813f02b40b0811b022a066c9cd409d81620e94021810f07420e2c04b80f7072e0d9c6d3804d00aa00dc24494eb095e22b404dd0f52781025e1d28076812b003c026406f8c4a01ba049c177006d011e31e8046811336bc044403b894a00ea013c57f004d00ce09980328123015456c408788d21472041c677242901de002804280e703f403b807300ee1d1c3a790c2810316641ac928680ff4054825875720a5018e04a91da800b1cf426187ed0e7a001202bc63704561c949e082f506da25144448950807f11ec12d4039809600c2010c73d0031000e00180210c961fec010400399aa0084001939519e5000e01c8ba900c622bc42688ad21ea015c23587f1010e000c010863917ee08c416b8c75099624542fd805b047a196401f8ced03122d2a031c05708d61fc40018489004212bc1bd914105ae2a4202bc7f10006015c4568dcd15bd015e3f88d6b004100e60018adf0fe2000c2448021094a015c1bd8b4b00c62fdc01c8e5b197e31d46b58c03115a134462040639aaa0082001c10317ee0084310808100fe11ac03187f1010e122431b8d6b099622b4257836718ea04846b68721263207140018083187a0d24a854083934e542c677408180c6040c24487f1241622b40108d6b17ed01fe01092211751018e679858f0041017e02f84a502661cf4031405f80be01f424386e5115a007687c801d06fd01f6008801280c7002c040404b824e012c006404f89261e643f5403d829615c415f40398c6e018201ac035012611ac03f403588ce11bc041402b8aee02cc26985288033010c01e808f00724f2401a8011002602dc09980070056006c23380c904520064026836f023a22b445790f5112a2134a5380b104be02a42fa87b711820b9a00cc0110266001c01580c9016e120c01a801310d200c405580b104be02a40278018806b004400986fb016e04cc01b822b2792001c015801b08ce) (q (ReplayFast.packedGroup 5 0x18dc170872500ae1ebc02782a500410006011808f002a0024006806b015a0b6c15280250002012c0078043001600dc05b80a9002e025c0264001800200960028009001a01ac00a80ad05b60a949d3800f00ee002c01b80b70152004c1d684168047023c0028009001a01ac0258015015a4e6c32f802100460b7406291ed005d008e004800d002a01ac056939b0f620b7402980f080430054004800d00d602b416d401f801600da00ec00f0ffd0006000800b006e011405b4001801e01dc021800b0012003400080548033003c03b80430016006401b401b801e01dc021800b006e023c04a801984f6013200bc00f008600c41b6804c802b1bfc001401180d6059a007d3c9000b002c004800d00d6015401b80110026026c0078019016e006c39e800515921ffc047812700620ddc859400f801200340078015011e005c00480110026003402a842f001600dc00e857f013618dc244806b003e008434090c5009a1c840124021803a05b400b401f801600dc37288ad0ca6000a00bc0090022004c0068055085e00742bf809b001600dc03580a9013a021c2f787ed0162005c2c581170051003e004800d003a15fc008801300aa002c01b80c9003e023c217800f0fda00840548017010e1e5401440218012004c064808f030e10bc006857f00d63e840de858b0079007e004800d005600ea00ec009001a0154035804300ee1ffc010801d003d00863ff801100ee010c00480130136002c01b8637001a015403584cb009a048418b801f80620ddc80e40118012002c01b8637001a0154008801f008601dc03180eb086e00c4263804c803f002400f808f001a015400880210fda018c01f8737006602a2010c011001200342bf806b0df61e242d5880c803f0044004800d00d6008a00bc06b02d6009a008c009001a0154244800b006e01ac00c80b70e7a00143ff8011011e049c01883772416046485940118032001400480b7001600dc31b800d00aa01ac04a806100b24c6408282a50c75003e004808f0026002c01b8489001a01ac04f93e70631002e00480510019002600493c9000e002400787ed0e7a01f404d801907f2005c31b800b1be60132007c01f001204cc00781950021007e01080088023002437d8133001e491c4e080091e4e06ec004c011011e002411180b300050026001813300fa0f1407a80090ada01f41e2801e801311dc6d18008803f1bfc05990dd229214440374017802e00da008c0f5002201f4099803500b601dc01b897d002f007c05b4011802200b40448133006a016c102804300ee09440e5801700ca011a00bc0410266125c102802d0192005c02140479f76) (ReplayFast.packedGroup 4 0x1ade002c01b80050012003400880670932001c0018001001e01dc0358013016e354c1d6842b054a5312008c04d0016002401b800f008601dc9e08941109a001c00980050022000400693ab019211bca1280a701610046002801100120034033801f000200640e580a88023007c31b80030002081400780770086002c004800d000a03cc24a825710be251c05b93c1263242bc390936300e1001e0018009001a01ac077912f08a243c40024003802a003c0218009001a01ac001870b0ae601cc3908017000e000403b800b0132006a001c009001a15cc00b812100d60594004800d00d6005c00191dd0009001e00a800f00ee010c004800d00d6019c00e80788007002400680ed0ae601ac08580170242001c001835f21fe157c07c808a8007003c004800d01da001c07480230ae6005c0628121227a0044352808128de000a003c017004200041028009001a001c033803880470024006857300450046004800d02420042011c015001e010c004800d00d601fa00dd319006d005e0108009012201340078043006200041028077002e0324238801f0036006424b81cb00ae1f0c0544021894a0012000c0050002005e00493ab00190006000808f000a0024006806b272211940258067092e003c03b8043001600dc0188017009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40170 : (runProg 6 (evenMask 217) (s40170,get4 s40170 0) p40170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h36 h44 h62 h63 h80 h84 h92 h102 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s40170 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R (R Z7417 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z563,(R Z4474 u36 36),Z563,Z563⟩,⟨Z1365,(R (R Z5301 u62 62) u126 126),Z1365,Z1365⟩,⟨(R u45 Z2305 45),Z6292,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3531,(R Z7513 u92 92),(R u65 Z130 65)⟩,⟨Z901,Z4763,Z901,Z901⟩,⟨Z1553,Z5573,Z1553,Z1553⟩,⟨(R u113 Z2518 113),Z6440,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z305,Z3764,Z305,Z305⟩,⟨Z1107,Z4952,Z1107,Z1107⟩,⟨Z1800,(R (R Z5858 u62 62) u126 126),Z1800,Z1800⟩,⟨(R u49 Z2682 49),Z6614,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z460,(R Z4084 u36 36),Z460,Z460⟩,⟨(R u84 Z1228 84),Z5108,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u102 Z2068 102),Z6120,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2887,(R (R Z7076 u16 16) u80 80),Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3353,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u65 Z27 65)⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z4547 u62 62) u126 126),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1409 u92 92),Z5438,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6318 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z178,Z3591,Z7558,Z178⟩,⟨Z929,(R Z4803 u36 36),Z929,Z929⟩,⟨(R u93 Z1593 93),Z5633,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),Z6480,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3825,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1140,(R (R Z4977 u62 62) u126 126),Z1140,Z1140⟩,⟨(R Z1866 u108 108),(R Z5988 u92 92),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2787,Z6729,Z2787,Z2787⟩⟩,⟨⟨Z492,Z4194,Z492,Z492⟩,⟨(R u84 Z1244 84),(R (R Z5146 u62 62) u126 126),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2133,Z6160,Z2133,Z2133⟩,⟨(R u124 Z2975 124),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3412,(R (R Z7456 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z696,(R (R Z4668 u62 62) u126 126),Z696,Z696⟩,⟨(R u29 Z1477 29),(R (R (R Z5471 u36 36) u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6354,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,Z7674,(R u65 Z226 65)⟩,⟨(R u84 Z1018 84),Z4834,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5689,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2588 49),(R Z6526 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z365,Z3882,Z365,Z365⟩,⟨Z1169,(R (R Z5010 u62 62) u126 126),Z1169,Z1169⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6034,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2843,(R (R Z6917 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z510,Z4318,Z510,Z510⟩,⟨(R u93 Z1299 93),(R Z5212 u36 36),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2187,Z6200,Z2187,Z2187⟩,⟨(R u124 Z3034 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,(R (R Z7482 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z771 u80 80),Z4737,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1498 93),Z5527,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2496 49),Z6402,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3716,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u29 Z1044 29),Z4885,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1751 102),Z5739,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6570,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨(R Z401 u80 80),Z4024,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1198,(R Z5063 u36 36),Z1198,Z1198⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6078,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2869,Z6949,Z2869,Z2869⟩⟩,⟨⟨Z544,Z4406,Z544,Z544⟩,⟨Z1342,(R Z5248 u36 36),Z1342,Z1342⟩,⟨(R Z2236 u108 108),(R Z6250 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3219 63),(R (R Z7399 u16 16) u80 80),(R u63 Z3219 63),(R u63 Z3219 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3321,(R (R Z7421 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u44 Z569 44),(R (R Z4506 u62 62) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1374,Z5419,Z1374,Z1374⟩,⟨(R u109 Z2316 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z162 u20 20),Z3540,(R Z7519 u92 92),(R Z162 u20 20)⟩,⟨(R Z906 u20 20),Z4770,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5582 u62 62) u126 126),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2523 49),(R Z6452 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z317,Z3793,Z317,Z317⟩,⟨Z1114,(R Z4956 u36 36),Z1114,Z1114⟩,⟨Z1815,Z5960,Z1815,Z1815⟩,⟨(R Z2731 u101 101),Z6656,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z472,Z4100,Z472,Z472⟩,⟨(R u84 Z1232 84),Z5116,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u102 Z2072 102),Z6130,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2891,(R (R Z7080 u16 16) u80 80),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,(R (R (R Z7440 u16 16) u80 80) u92 92),(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4576 u36 36),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1414,Z5449,Z1414,Z1414⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6332 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨Z182,Z3596,(R Z7637 u92 92),Z182⟩,⟨(R Z958 u20 20),(R (R Z4811 u62 62) u126 126),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1627 u16 16),(R (R Z5641 u62 62) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2555 113),Z6488,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z343,Z3847,Z343,Z343⟩,⟨Z1145,Z4986,Z1145,Z1145⟩,⟨(R Z1870 u108 108),Z5996,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u63 Z2805 63),(R (R Z6779 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z498,Z4211,Z498,Z498⟩,⟨Z1251,(R (R (R Z5155 u36 36) u62 62) u126 126),Z1251,Z1251⟩,⟨(R u44 Z2152 44),(R (R Z6176 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z2988 124),(R (R Z7199 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3430,(R (R Z7462 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z719 u80 80),(R (R Z4687 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1486 93),Z5494,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2475,Z6362,Z2475,Z2475⟩⟩,⟨⟨Z255,Z3645,(R Z7722 u92 92),Z255⟩,⟨(R u84 Z1025 84),Z4843,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5696 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),Z6538,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3886,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1173,(R Z5017 u36 36),Z1173,Z1173⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z6044 u16 16) u80 80),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2847,(R (R Z6934 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z518,Z4354,Z518,Z518⟩,⟨Z1310,(R (R Z5220 u62 62) u126 126),Z1310,Z1310⟩,⟨(R u44 Z2192 44),Z6216,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z3080 124),Z7310,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3493,(R (R Z7487 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z776,Z4744,Z776,Z776⟩,⟨(R u29 Z1502 29),Z5536,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),Z6410,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3729,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1065,(R (R Z4896 u62 62) u126 126),Z1065,Z1065⟩,⟨(R u102 Z1757 102),(R (R Z5748 u62 62) u126 126),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R (R Z2653 u20 20) u36 36) u60 60),Z6584,(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R (R Z2653 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R Z405 u80 80),Z4035,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1203,(R (R Z5071 u62 62) u126 126),Z1203,Z1203⟩,⟨(R (R (R Z2053 u36 36) u38 38) u39 39),Z6086,(R (R (R Z2053 u36 36) u38 38) u39 39),(R (R (R Z2053 u36 36) u38 38) u39 39)⟩,⟨Z2874,Z6955,Z2874,Z2874⟩⟩,⟨⟨Z548,(R (R Z4416 u62 62) u126 126),Z548,Z548⟩,⟨Z1352,(R Z5258 u36 36),Z1352,Z1352⟩,⟨(R Z2240 u108 108),Z6258,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 (R Z3235 u61 61) 63),(R (R Z7403 u16 16) u80 80),(R u63 (R Z3235 u61 61) 63),(R u63 (R Z3235 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3327,(R (R Z7425 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z579,(R Z4515 u36 36),Z579,Z579⟩,⟨Z1381,Z5425,Z1381,Z1381⟩,⟨(R u109 Z2321 109),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3564,Z7528,(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z921 84),(R Z4774 u36 36),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1567 29),Z5603,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),Z6460,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z328,Z3799,Z328,Z328⟩,⟨Z1119,(R (R Z4964 u62 62) u126 126),Z1119,Z1119⟩,⟨Z1850,(R (R Z5970 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u102 Z2763 102),Z6668,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z478,Z4134,Z478,Z478⟩,⟨Z1236,(R (R Z5125 u62 62) u126 126),Z1236,Z1236⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z7085,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3384,(R (R Z7444 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4584 u36 36) u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5457,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2386 45),(R (R Z6340 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3616,(R Z7641 u92 92),(R u84 Z186 84)⟩,⟨(R u84 Z968 84),Z4819,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1631 u16 16),Z5656,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2574,(R Z6498 u92 92),Z2574,Z2574⟩⟩,⟨⟨Z347,Z3856,Z347,Z347⟩,⟨Z1152,Z4997,Z1152,Z1152⟩,⟨(R u102 Z1963 102),Z6012,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u103 Z2819 103),(R (R Z6788 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z502,Z4234,Z502,Z502⟩,⟨(R u29 Z1261 29),(R (R Z5181 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2171,Z6184,Z2171,Z2171⟩,⟨(R u63 Z3011 63),(R Z7204 u92 92),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,(R (R Z7467 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z724,(R (R Z4703 u62 62) u126 126),Z724,Z724⟩,⟨(R u93 Z1490 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2485 u80 80),Z6378,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z268,Z3663,Z7804,Z268⟩,⟨(R u84 Z1034 84),(R Z4849 u36 36),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5710 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),Z6552,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z380,Z3990,Z380,Z380⟩,⟨Z1183,Z5042,Z1183,Z1183⟩,⟨(R u103 Z2013 103),Z6054,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2853,(R (R Z6938 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z525,(R (R Z4364 u62 62) u126 126),Z525,Z525⟩,⟨Z1322,Z5231,Z1322,Z1322⟩,⟨Z2205,Z6228,Z2205,Z2205⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7316,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,Z7492,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4751,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1508 29),(R Z5544 u36 36),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),Z6418,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z290,Z3735,Z290,Z290⟩,⟨(R u93 Z1082 93),Z4910,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R (R Z5781 u36 36) u62 62) u126 126),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6592,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z429,(R (R Z4043 u62 62) u126 126),Z429,Z429⟩,⟨Z1210,Z5091,Z1210,Z1210⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6098,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2878,(R (R Z7053 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z555,(R Z4430 u36 36),Z555,Z555⟩,⟨(R Z1356 u92 92),(R (R Z5266 u62 62) u126 126),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2249 44),Z6270,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3273 63),(R (R Z7408 u16 16) u80 80),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R (R Z7431 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z593,Z4535,Z593,Z593⟩,⟨Z1402,Z5432,Z1402,Z1402⟩,⟨Z2329,(R (R Z6312 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z174,Z3581,Z7534,Z174⟩,⟨(R u84 Z925 84),Z4799,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1581 93),(R Z5611 u36 36),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2531 49),Z6472,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z332,Z3820,Z332,Z332⟩,⟨Z1133,Z4972,Z1133,Z1133⟩,⟨Z1857,Z5978,Z1857,Z1857⟩,⟨Z2773,Z6692,Z2773,Z2773⟩⟩,⟨⟨Z486,Z4176,Z486,Z486⟩,⟨(R u84 Z1240 84),(R Z5138 u36 36),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2116 109),Z6152,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,Z7174,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3392,(R (R Z7451 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z692 u16 16),Z4660,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6346 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3620,Z7662,(R u1 Z195 1)⟩,⟨Z979,Z4826,Z979,Z979⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z5661 u62 62) u126 126),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2578 49),(R Z6512 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z357,Z3868,Z357,Z357⟩,⟨Z1160,Z5005,Z1160,Z1160⟩,⟨(R u102 Z1967 102),Z6020,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u103 Z2832 103),(R Z6838 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z506,(R (R Z4247 u62 62) u126 126),Z506,Z506⟩,⟨(R u93 Z1286 93),Z5208,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2183 u108 108),(R Z6192 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3023 u60 60),(R (R Z7294 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨Z88,Z3462,(R (R Z7477 u16 16) u80 80),Z88⟩,⟨(R Z748 u16 16),(R (R Z4716 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2491 49),Z6392,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z275,Z3690,Z275,Z275⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z4857 u62 62) u126 126),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5733,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2616 113),Z6560,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z386,Z4007,Z386,Z386⟩,⟨Z1193,(R (R Z5049 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u103 Z2023 103),Z6064,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2860,(R (R Z6944 u16 16) u80 80),Z2860,Z2860⟩⟩,⟨⟨Z539,(R Z4381 u36 36),Z539,Z539⟩,⟨Z1329,Z5240,Z1329,Z1329⟩,⟨Z2230,Z6242,Z2230,Z2230⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),Z7323,(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,Z7499,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4756,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),Z5567,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),Z6432,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z294,Z3758,Z294,Z294⟩,⟨Z1096,(R (R Z4919 u62 62) u126 126),Z1096,Z1096⟩,⟨(R u103 Z1796 103),Z5843,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2671 124),Z6598,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4055,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1217,Z5097,Z1217,Z1217⟩,⟨(R u103 Z2063 103),(R (R Z6112 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2882,(R (R (R Z7071 u16 16) u80 80) u92 92),Z2882,Z2882⟩⟩,⟨⟨Z559,(R (R Z4462 u62 62) u126 126),Z559,Z559⟩,⟨Z1360,Z5294,Z1360,Z1360⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u60 60),Z6280,(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R u44 (R Z2268 u36 36) 44) u60 60)⟩,⟨(R u124 Z3308 124),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,(R (R Z7418 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z564,(R Z4476 u36 36),Z564,Z564⟩,⟨Z1368,Z5303,Z1368,Z1368⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6294 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z139,Z3533,(R Z7516 u92 92),Z139⟩,⟨Z902,Z4764,Z902,Z902⟩,⟨(R u29 Z1554 29),(R (R Z5575 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),Z6442,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z306,Z3765,Z306,Z306⟩,⟨Z1108,Z4953,Z1108,Z1108⟩,⟨(R u103 Z1808 103),(R (R Z5864 u62 62) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2693 49),Z6616,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z465,Z4095,Z465,Z465⟩,⟨Z1229,Z5109,Z1229,Z1229⟩,⟨(R u102 Z2069 102),Z6122,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2888,(R (R Z7077 u16 16) u80 80),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3355,(R (R (R Z7436 u16 16) u80 80) u92 92),(R u65 Z28 65)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z4548 u62 62) u126 126),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R Z1410 u92 92),Z5439,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2359 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3593,Z7559,(R u84 Z179 84)⟩,⟨Z934,Z4806,Z934,Z934⟩,⟨(R Z1604 u127 127),Z5634,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2552 113),Z6482,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,Z3826,Z340,Z340⟩,⟨Z1142,(R Z4981 u36 36),Z1142,Z1142⟩,⟨Z1867,Z5990,Z1867,Z1867⟩,⟨(R u63 Z2789 63),(R (R Z6733 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z495,Z4198,Z495,Z495⟩,⟨(R u84 Z1245 84),(R Z5150 u36 36),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2136,Z6162,Z2136,Z2136⟩,⟨(R u124 Z2976 124),(R (R Z7192 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,(R (R Z7457 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z714,Z4680,Z714,Z714⟩,⟨(R (R u29 Z1483 29) u61 61),Z5489,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2435,Z6356,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z232 65),Z3641,Z7678,(R u65 Z232 65)⟩,⟨(R u84 Z1019 84),(R (R Z4836 u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R Z5691 u62 62) u126 126),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2589 49),(R Z6528 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z366,Z3883,Z366,Z366⟩,⟨Z1170,(R Z5014 u36 36),Z1170,Z1170⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6036,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2844,Z6918,Z2844,Z2844⟩⟩,⟨⟨Z511,Z4327,Z511,Z511⟩,⟨Z1304,Z5215,Z1304,Z1304⟩,⟨(R Z2188 u108 108),Z6202,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3035 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3488,(R (R Z7484 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z772 u80 80),Z4738,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2497 49),Z6404,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3719,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u29 Z1050 29),(R (R Z4887 u62 62) u126 126),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1754,(R (R Z5741 u62 62) u126 126),Z1754,Z1754⟩,⟨(R (R Z2650 u20 20) u60 60),Z6572,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z402,Z4027,Z402,Z402⟩,⟨Z1199,Z5066,Z1199,Z1199⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6080,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2870,Z6950,Z2870,Z2870⟩⟩,⟨⟨Z545,(R (R Z4413 u62 62) u126 126),Z545,Z545⟩,⟨Z1343,Z5253,Z1343,Z1343⟩,⟨(R Z2237 u108 108),(R Z6252 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 (R Z3232 u61 61) 63),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u63 (R Z3232 u61 61) 63),(R u63 (R Z3232 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3323,(R (R Z7422 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z573,(R (R Z4507 u62 62) u126 126),Z573,Z573⟩,⟨Z1375,Z5420,Z1375,Z1375⟩,⟨(R u109 Z2317 109),(R (R Z6301 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z163 u36 36),Z3542,(R Z7520 u92 92),(R Z163 u36 36)⟩,⟨(R Z907 u20 20),Z4771,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1564 29),(R Z5588 u36 36),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),Z6454,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z321,Z3794,Z321,Z321⟩,⟨Z1116,Z4959,Z1116,Z1116⟩,⟨Z1845,Z5962,Z1845,Z1845⟩,⟨Z2734,Z6658,Z2734,Z2734⟩⟩,⟨⟨Z475,Z4108,Z475,Z475⟩,⟨(R u84 Z1233 84),(R Z5117 u36 36),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2073,Z6132,Z2073,Z2073⟩,⟨Z2892,(R (R Z7081 u16 16) u80 80),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R (R (R Z7441 u16 16) u80 80) u92 92),(R u65 Z32 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4581 u36 36) u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1416,Z5450,Z1416,Z1416⟩,⟨Z2382,(R (R Z6334 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u84 Z183 84),Z3613,(R Z7638 u92 92),(R u84 Z183 84)⟩,⟨(R Z959 u20 20),Z4814,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1628,Z5643,Z1628,Z1628⟩,⟨(R u113 Z2556 113),Z6492,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3850,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1146,(R (R Z4989 u62 62) u126 126),Z1146,Z1146⟩,⟨(R (R Z1894 u38 38) u39 39),Z5998,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2810 u39 39),(R (R Z6781 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z499,(R Z4214 u36 36),Z499,Z499⟩,⟨Z1254,Z5172,Z1254,Z1254⟩,⟨Z2156,Z6178,Z2156,Z2156⟩,⟨Z2992,(R (R Z7200 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R (R Z7463 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z720 u80 80),(R (R Z4688 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1487 93),Z5495,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2482 u108 108),Z6364,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z259,Z3647,Z7747,Z259⟩,⟨(R u84 Z1027 84),Z4844,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5698,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),Z6540,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3973,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1175,(R (R (R Z5019 u36 36) u62 62) u126 126),Z1175,Z1175⟩,⟨(R u103 Z2008 103),Z6046,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2849,(R (R (R Z6935 u16 16) u80 80) u92 92),Z2849,Z2849⟩⟩,⟨⟨Z519,(R (R Z4361 u62 62) u126 126),Z519,Z519⟩,⟨Z1315,Z5224,Z1315,Z1315⟩,⟨(R u44 Z2197 44),Z6218,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3083 124),Z7311,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R (R Z7488 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z830,Z4745,Z830,Z830⟩,⟨(R u29 Z1503 29),Z5537,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2506 113),Z6412,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z287,Z3730,Z287,Z287⟩,⟨(R u93 Z1070 93),(R (R Z4899 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,(R Z5770 u36 36),Z1762,Z1762⟩,⟨(R (R (R Z2654 u20 20) u36 36) u60 60),Z6586,(R (R (R Z2654 u20 20) u36 36) u60 60),(R (R (R Z2654 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z406,Z4036,Z406,Z406⟩,⟨Z1204,Z5088,Z1204,Z1204⟩,⟨(R (R Z2055 u36 36) u39 39),Z6092,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨Z2875,Z6956,Z2875,Z2875⟩⟩,⟨⟨Z550,Z4422,Z550,Z550⟩,⟨Z1353,Z5261,Z1353,Z1353⟩,⟨Z2241,Z6260,Z2241,Z2241⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7405 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,(R (R Z7426 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u44 Z580 44),(R Z4516 u36 36),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1382,Z5426,Z1382,Z1382⟩,⟨(R u109 Z2323 109),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3566,Z7529,(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z922 84),Z4777,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5604,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2528 49),Z6462,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z329,Z3800,Z329,Z329⟩,⟨Z1121,Z4967,Z1121,Z1121⟩,⟨Z1851,(R (R Z5972 u16 16) u80 80),Z1851,Z1851⟩,⟨Z2764,Z6676,Z2764,Z2764⟩⟩,⟨⟨Z479,Z4138,Z479,Z479⟩,⟨Z1237,Z5131,Z1237,Z1237⟩,⟨(R u45 Z2084 45),Z6146,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),Z7086,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3385,(R (R Z7445 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4651,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5458,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6341 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R u84 Z187 84),Z3617,(R Z7642 u92 92),(R u84 Z187 84)⟩,⟨(R u84 Z969 84),Z4821,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1632 u16 16),Z5657,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2575,(R Z6500 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z353,Z3857,Z353,Z353⟩,⟨Z1154,Z4998,Z1154,Z1154⟩,⟨(R u102 Z1964 102),Z6014,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2820,(R (R Z6791 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z503,Z4236,Z503,Z503⟩,⟨(R u29 Z1266 29),Z5183,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2179,Z6186,Z2179,Z2179⟩,⟨(R u63 Z3012 63),Z7206,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,(R (R Z7474 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z745 u16 16),(R (R Z4704 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6382,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z269 u38 38),Z3665,Z7807,(R Z269 u38 38)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4852,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1712,(R Z5713 u36 36),Z1712,Z1712⟩,⟨(R u113 Z2613 113),Z6554,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z382,Z3994,Z382,Z382⟩,⟨Z1184,Z5043,Z1184,Z1184⟩,⟨(R u103 Z2020 103),(R Z6058 u92 92),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2856,(R (R Z6940 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z531,Z4370,Z531,Z531⟩,⟨Z1323,(R (R Z5233 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2209,(R (R Z6236 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z7317,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,Z7495,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4753,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1527 93),(R Z5547 u36 36),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),Z6420,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3739,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1083 93),(R Z4911 u36 36),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R (R Z5784 u36 36) u62 62) u126 126),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u124 Z2665 124),Z6594,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4044 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1211,(R Z5092 u36 36),Z1211,Z1211⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6106,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2879,(R (R Z7068 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z556,(R Z4432 u36 36),Z556,Z556⟩,⟨(R Z1357 u92 92),(R Z5270 u36 36),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2255 44),Z6272,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3274 63),(R (R Z7409 u16 16) u80 80),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R (R Z7432 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R (R Z612 u80 80) u92 92),Z4539,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1406,(R Z5433 u36 36),Z1406,Z1406⟩,⟨(R u45 Z2330 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z175 84),Z3582,Z7536,(R u84 Z175 84)⟩,⟨Z926,Z4800,Z926,Z926⟩,⟨(R u93 Z1582 93),(R Z5613 u36 36),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2532 49),Z6474,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3821,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1134,Z4973,Z1134,Z1134⟩,⟨Z1860,Z5980,Z1860,Z1860⟩,⟨(R u102 Z2776 102),Z6696,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z488,(R (R Z4182 u62 62) u126 126),Z488,Z488⟩,⟨Z1241,Z5141,Z1241,Z1241⟩,⟨(R u109 Z2121 109),Z6154,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R (R Z7188 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3393,(R (R Z7452 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z693 u16 16),(R (R Z4665 u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1470 29),(R Z5466 u36 36),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2412 109),(R (R Z6348 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3632,Z7663,(R u1 Z206 1)⟩,⟨Z980,Z4827,Z980,Z980⟩,⟨(R Z1654 u92 92),(R Z5665 u36 36),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2579 49),(R Z6516 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z359,Z3875,Z359,Z359⟩,⟨Z1161,Z5006,Z1161,Z1161⟩,⟨(R u102 Z1968 102),Z6024,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2835 u127 127),(R (R Z6886 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z507,(R (R Z4248 u62 62) u126 126),Z507,Z507⟩,⟨(R u93 Z1287 93),Z5209,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2184 u108 108),Z6194,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3028 124),(R (R Z7295 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,(R (R Z7478 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z749 u16 16),Z4733,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1495 93),Z5521,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2492 49),Z6394,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z276,Z3691,Z276,Z276⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z4862 u36 36),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R Z1736 u36 36),Z5734,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2617 113),Z6562,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z392,Z4008,Z392,Z392⟩,⟨Z1195,(R (R Z5052 u62 62) u126 126),Z1195,Z1195⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6066,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2864,(R (R Z6945 u16 16) u80 80),Z2864,Z2864⟩⟩,⟨⟨Z541,(R Z4382 u36 36),Z541,Z541⟩,⟨Z1330,Z5241,Z1330,Z1330⟩,⟨Z2231,Z6244,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7342,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3519,Z7500,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4757,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1532 93),Z5568,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2515 113),Z6434,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z3759,Z300,Z300⟩,⟨Z1098,(R Z4927 u36 36),Z1098,Z1098⟩,⟨(R u103 Z1797 103),(R (R Z5845 u62 62) u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6600,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4056,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1221,Z5098,Z1221,Z1221⟩,⟨(R u103 Z2064 103),Z6114,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2883,(R (R Z7072 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z560,(R (R Z4463 u62 62) u126 126),Z560,Z560⟩,⟨Z1362,(R (R Z5296 u62 62) u126 126),Z1362,Z1362⟩,⟨(R u45 Z2297 45),Z6284,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3309 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,(R (R Z7419 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z565,Z4487,Z565,Z565⟩,⟨Z1369,(R (R Z5305 u62 62) u126 126),Z1369,Z1369⟩,⟨(R u109 Z2313 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z141,Z3536,(R Z7517 u92 92),Z141⟩,⟨(R Z904 u20 20),(R (R Z4766 u62 62) u126 126),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1555 29),Z5577,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),Z6444,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z308,Z3767,Z308,Z308⟩,⟨Z1111,Z4954,Z1111,Z1111⟩,⟨(R u103 Z1809 103),Z5954,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2708 113),Z6620,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z466,Z4096,Z466,Z466⟩,⟨Z1230,Z5110,Z1230,Z1230⟩,⟨(R u102 Z2070 102),Z6124,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2889,(R (R Z7078 u16 16) u80 80),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,(R (R (R Z7438 u16 16) u80 80) u92 92),(R u65 Z29 65)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z4564 u36 36),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R Z1411 u92 92),(R (R Z5441 u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6328 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨Z180,Z3594,Z7560,Z180⟩,⟨Z936,Z4808,Z936,Z936⟩,⟨Z1606,(R (R Z5636 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z6484,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3830,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1143,Z4984,Z1143,Z1143⟩,⟨(R Z1868 u108 108),Z5992,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2796 63),Z6766,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z496,Z4202,Z496,Z496⟩,⟨(R u84 Z1246 84),(R Z5151 u36 36),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u44 Z2150 44),Z6164,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z2986 124),(R (R Z7194 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3422,(R (R Z7459 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z715,(R (R Z4685 u62 62) u126 126),Z715,Z715⟩,⟨(R u93 Z1484 93),Z5490,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2452 44),(R Z6358 u92 92),(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R Z244 u101 101),Z3642,Z7684,(R Z244 u101 101)⟩,⟨(R u84 Z1021 84),(R Z4839 u36 36),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5693,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),Z6534,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z369,Z3884,Z369,Z369⟩,⟨Z1171,(R Z5015 u36 36),Z1171,Z1171⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6038,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2845,(R (R Z6932 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z512,(R Z4330 u36 36),Z512,Z512⟩,⟨Z1307,Z5216,Z1307,Z1307⟩,⟨Z2189,Z6204,Z2189,Z2189⟩,⟨(R Z3051 u127 127),Z7307,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,(R (R Z7485 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z773 u80 80),Z4739,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1500,(R Z5532 u36 36),Z1500,Z1500⟩,⟨(R u49 Z2499 49),(R Z6406 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z284,Z3725,Z284,Z284⟩,⟨(R u29 Z1051 29),(R (R Z4892 u62 62) u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u102 Z1755 102),Z5743,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2651 u20 20) u36 36),Z6578,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨(R Z403 u80 80),Z4028,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1200,Z5067,Z1200,Z1200⟩,⟨Z2030,Z6082,Z2030,Z2030⟩,⟨Z2871,Z6953,Z2871,Z2871⟩⟩,⟨⟨Z546,(R (R Z4414 u62 62) u126 126),Z546,Z546⟩,⟨Z1350,Z5254,Z1350,Z1350⟩,⟨(R Z2238 u108 108),Z6254,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 (R Z3233 u61 61) 63),(R (R Z7401 u16 16) u80 80),(R u63 (R Z3233 u61 61) 63),(R u63 (R Z3233 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3324,(R (R (R Z7423 u16 16) u80 80) u92 92),(R u1 Z16 1)⟩,⟨(R u44 Z574 44),(R (R Z4508 u62 62) u126 126),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1376,(R Z5421 u36 36),Z1376,Z1376⟩,⟨(R u109 Z2318 109),(R (R Z6302 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3545,(R Z7521 u92 92),(R (R Z164 u20 20) u36 36)⟩,⟨Z908,Z4772,Z908,Z908⟩,⟨(R u29 Z1565 29),Z5593,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),Z6456,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3795,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1117,Z4961,Z1117,Z1117⟩,⟨Z1847,Z5964,Z1847,Z1847⟩,⟨(R Z2756 u62 62),Z6660,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z476,(R (R Z4115 u62 62) u126 126),Z476,Z476⟩,⟨(R u84 Z1234 84),Z5120,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2075,Z6134,Z2075,Z2075⟩,⟨(R u49 Z2895 49),Z7082,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u65 Z34 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4582 u36 36) u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1419,(R (R Z5452 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u45 Z2383 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3614,(R Z7639 u92 92),(R u84 Z184 84)⟩,⟨(R Z960 u20 20),Z4815,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1629 u16 16),(R (R Z5645 u62 62) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2557 113),(R Z6494 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3854,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1147,Z4991,Z1147,Z1147⟩,⟨(R u102 Z1961 102),Z6006,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u103 Z2816 103),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z500,Z4227,Z500,Z500⟩,⟨(R u29 Z1255 29),Z5174,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2161,Z6180,Z2161,Z2161⟩,⟨(R Z2997 u126 126),(R (R Z7201 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R (R Z7464 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z721 u80 80),(R (R Z4701 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6366,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z261,Z3649,Z7775,Z261⟩,⟨(R u84 Z1028 84),Z4845,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5700 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2604 113),Z6546,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3975,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1180,Z5038,Z1180,Z1180⟩,⟨(R u103 Z2009 103),Z6050,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2850,(R (R Z6936 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z522,(R (R Z4362 u62 62) u126 126),Z522,Z522⟩,⟨Z1316,Z5228,Z1316,Z1316⟩,⟨(R u44 Z2198 44),Z6220,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3089 124),Z7314,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R Z7490 u92 92),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4747,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),Z5538,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z6414,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3732,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1076 93),Z4907,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1765,(R (R (R Z5772 u36 36) u62 62) u126 126),Z1765,Z1765⟩,⟨(R u124 Z2659 124),Z6588,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4041 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1205,Z5089,Z1205,Z1205⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6094,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z2876,Z6957,Z2876,Z2876⟩⟩,⟨⟨Z551,Z4426,Z551,Z551⟩,⟨(R Z1354 u92 92),Z5263,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2243 44),Z6262,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3264,(R (R Z7406 u16 16) u80 80),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R (R Z7429 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u44 Z581 44),Z4527,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1383,Z5427,Z1383,Z1383⟩,⟨(R u109 Z2324 109),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z172,Z3572,Z7530,Z172⟩,⟨(R u84 Z923 84),Z4778,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5606 u62 62) u126 126),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2529 49),Z6464,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3813,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1125,Z4968,Z1125,Z1125⟩,⟨Z1854,Z5974,Z1854,Z1854⟩,⟨(R u102 Z2770 102),Z6680,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z481,Z4146,Z481,Z481⟩,⟨(R u84 Z1238 84),Z5133,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2110 109),Z6148,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),(R Z7127 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3388,(R (R Z7447 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4652,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5459,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2395 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z189,Z3618,Z7659,Z189⟩,⟨(R u84 Z970 84),Z4822,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1641,Z5658,Z1641,Z1641⟩,⟨(R u49 Z2576 49),(R Z6502 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z354,Z3861,Z354,Z354⟩,⟨Z1155,(R (R Z5000 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u102 Z1965 102),Z6016,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u103 Z2823 103),(R (R Z6792 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z504,Z4240,Z504,Z504⟩,⟨(R u29 Z1267 29),(R (R Z5185 u62 62) u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2180,Z6188,Z2180,Z2180⟩,⟨(R u63 Z3017 63),Z7209,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R (R Z7475 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z746 u16 16),(R (R Z4714 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1492 93),Z5514,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6386,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z270 u38 38),Z3670,Z7808,(R Z270 u38 38)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4854,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5715 u36 36) u62 62) u126 126),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2614 113),Z6556,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z383,Z3996,Z383,Z383⟩,⟨Z1186,(R (R Z5045 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u103 Z2021 103),(R Z6060 u92 92),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2857,(R (R Z6941 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨Z536,Z4378,Z536,Z536⟩,⟨Z1327,Z5235,Z1327,Z1327⟩,⟨Z2215,Z6238,Z2215,Z2215⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z7318,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3503,Z7496,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4754,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),(R (R (R Z5549 u36 36) u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),Z6426,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3741,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1091,Z4916,Z1091,Z1091⟩,⟨(R Z1789 u36 36),Z5839,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u84 Z2667 84),Z6596,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z440 65),Z4050,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1215,Z5095,Z1215,Z1215⟩,⟨(R u103 Z2061 103),Z6108,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2880,(R (R Z7069 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z557,Z4443,Z557,Z557⟩,⟨Z1358,(R Z5273 u36 36),Z1358,Z1358⟩,⟨(R (R u44 Z2265 44) u60 60),Z6276,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3284,(R (R Z7410 u16 16) u80 80),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R (R Z7433 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z4545 u62 62) u126 126),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R Z1407 u92 92),Z5436,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2333 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z176,Z3585,Z7537,Z176⟩,⟨Z927,Z4801,Z927,Z927⟩,⟨(R u93 Z1590 93),(R (R (R Z5615 u36 36) u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),Z6476,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z334,Z3822,Z334,Z334⟩,⟨Z1135,Z4974,Z1135,Z1135⟩,⟨Z1863,Z5982,Z1863,Z1863⟩,⟨(R u102 Z2779 102),Z6704,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z489,(R (R Z4183 u62 62) u126 126),Z489,Z489⟩,⟨Z1242,Z5142,Z1242,Z1242⟩,⟨(R u109 Z2122 109),Z6156,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7189 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R (R Z7453 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z694 u16 16),(R (R Z4666 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5467 u36 36),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6350,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3633,Z7666,(R u1 Z213 1)⟩,⟨Z988,(R Z4828 u36 36),Z988,Z988⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z5668 u36 36),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2586 49),(R Z6520 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z360,Z3880,Z360,Z360⟩,⟨Z1165,Z5007,Z1165,Z1165⟩,⟨(R u102 Z1969 102),Z6026,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2840,(R (R Z6902 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z508,Z4314,Z508,Z508⟩,⟨(R u93 Z1292 93),Z5210,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2185 u108 108),Z6196,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3029 124),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,(R (R Z7479 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z750,Z4734,Z750,Z750⟩,⟨(R u93 Z1496 93),(R Z5522 u36 36),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2494 49),Z6396,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3694,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z4864 u36 36),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u102 Z1749 102),(R (R Z5736 u62 62) u126 126),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2626,Z6564,Z2626,Z2626⟩⟩,⟨⟨Z398,(R Z4010 u36 36),Z398,Z398⟩,⟨Z1196,Z5059,Z1196,Z1196⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6068,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2867,Z6946,Z2867,Z2867⟩⟩,⟨⟨Z542,(R Z4383 u36 36),Z542,Z542⟩,⟨Z1332,Z5243,Z1332,Z1332⟩,⟨Z2232,Z6246,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7362,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3527,(R Z7501 u92 92),(R u65 Z128 65)⟩,⟨Z883,(R Z4758 u36 36),Z883,Z883⟩,⟨(R u93 Z1534 93),(R (R Z5570 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2516 113),Z6436,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z302,Z3762,Z302,Z302⟩,⟨Z1101,Z4932,Z1101,Z1101⟩,⟨(R u103 Z1798 103),(R (R Z5848 u62 62) u126 126),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u84 Z2673 84),Z6608,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z455,Z4062,Z455,Z455⟩,⟨(R Z1224 u20 20),(R (R Z5100 u62 62) u126 126),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 Z2065 103),Z6116,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2884,(R (R Z7073 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨Z561,(R (R Z4464 u62 62) u126 126),Z561,Z561⟩,⟨Z1363,Z5298,Z1363,Z1363⟩,⟨(R u45 Z2298 45),Z6286,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3310,(R (R Z7414 u16 16) u80 80),Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3320,(R (R Z7420 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z567,Z4499,Z567,Z567⟩,⟨Z1370,(R (R Z5308 u62 62) u126 126),Z1370,Z1370⟩,⟨(R u109 Z2314 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z146,Z3538,(R Z7518 u92 92),Z146⟩,⟨(R Z905 u20 20),Z4769,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1556 29),(R (R Z5579 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2522,Z6446,Z2522,Z2522⟩⟩,⟨⟨Z314,Z3773,Z314,Z314⟩,⟨Z1113,Z4955,Z1113,Z1113⟩,⟨(R u103 Z1810 103),Z5958,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2714 113),Z6624,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z471,Z4099,Z471,Z471⟩,⟨Z1231,(R (R Z5113 u62 62) u126 126),Z1231,Z1231⟩,⟨(R u102 Z2071 102),(R Z6128 u92 92),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2890,(R (R Z7079 u16 16) u80 80),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R (R (R Z7439 u16 16) u80 80) u92 92),(R u65 Z30 65)⟩,⟨Z618,(R Z4568 u36 36),Z618,Z618⟩,⟨Z1412,Z5447,Z1412,Z1412⟩,⟨(R u109 Z2362 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3595,(R Z7587 u92 92),(R u84 Z181 84)⟩,⟨(R Z957 u20 20),Z4809,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1624,Z5639,Z1624,Z1624⟩,⟨(R u113 Z2554 113),Z6486,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3843,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1144,Z4985,Z1144,Z1144⟩,⟨(R Z1869 u108 108),Z5994,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u63 Z2802 63),Z6770,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z497,Z4210,Z497,Z497⟩,⟨Z1247,(R Z5153 u36 36),Z1247,Z1247⟩,⟨(R u44 Z2151 44),(R (R Z6174 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2987 124),(R (R Z7196 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3427,(R (R Z7460 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z718 u80 80),(R (R Z4686 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2459 u16 16),(R Z6360 u92 92),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z247,Z3644,(R Z7704 u92 92),Z247⟩,⟨(R u84 Z1022 84),Z4842,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5694,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),Z6536,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z372,Z3885,Z372,Z372⟩,⟨Z1172,(R Z5016 u36 36),Z1172,Z1172⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z6042 u16 16) u80 80),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨Z2846,(R (R Z6933 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z517,(R Z4332 u36 36),Z517,Z517⟩,⟨Z1309,Z5218,Z1309,Z1309⟩,⟨(R u44 Z2191 44),Z6210,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3079 124),(R Z7309 u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3491,(R (R Z7486 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z774 u80 80),(R Z4741 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1501 29),Z5535,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2502 49),(R Z6408 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z285,Z3726,Z285,Z285⟩,⟨(R u29 Z1056 29),Z4894,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u102 Z1756 102),(R (R Z5745 u62 62) u126 126),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6580,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R Z404 u80 80),Z4034,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1201,Z5068,Z1201,Z1201⟩,⟨Z2050,Z6084,Z2050,Z2050⟩,⟨Z2872,Z6954,Z2872,Z2872⟩⟩,⟨⟨Z547,(R (R Z4415 u62 62) u126 126),Z547,Z547⟩,⟨Z1351,(R (R Z5256 u62 62) u126 126),Z1351,Z1351⟩,⟨(R Z2239 u108 108),Z6256,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u63 (R Z3234 u61 61) 63),(R (R Z7402 u16 16) u80 80),(R u63 (R Z3234 u61 61) 63),(R u63 (R Z3234 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,(R (R Z7424 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u44 Z575 44),(R Z4514 u36 36),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1380,Z5424,Z1380,Z1380⟩,⟨(R u109 Z2320 109),(R (R Z6304 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3547,Z7522,(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z920 84),Z4773,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5601,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2526 49),Z6458,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3797,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1118,Z4962,Z1118,Z1118⟩,⟨Z1848,Z5968,Z1848,Z1848⟩,⟨(R Z2757 u38 38),Z6664,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z477,(R (R Z4116 u62 62) u126 126),Z477,Z477⟩,⟨Z1235,Z5122,Z1235,Z1235⟩,⟨Z2076,Z6136,Z2076,Z2076⟩,⟨(R u113 Z2921 113),(R Z7084 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z35,Z3382,(R (R (R Z7443 u16 16) u80 80) u92 92),Z35⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4583 u36 36) u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1425,(R Z5454 u36 36),Z1425,Z1425⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6338 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z185,Z3615,(R Z7640 u92 92),Z185⟩,⟨(R u84 Z967 84),(R Z4816 u36 36),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1630 u16 16),(R (R Z5648 u62 62) u126 126),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2558 113),(R Z6496 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3855,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1148,Z4996,Z1148,Z1148⟩,⟨(R u102 Z1962 102),Z6008,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2817,(R (R Z6785 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z501,Z4230,Z501,Z501⟩,⟨(R u29 Z1260 29),(R (R Z5176 u62 62) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2170,Z6182,Z2170,Z2170⟩,⟨Z2999,Z7202,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,(R (R Z7466 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z722,(R (R Z4702 u62 62) u126 126),Z722,Z722⟩,⟨(R u93 Z1489 93),Z5499,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6368,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z264,Z3651,Z7803,Z264⟩,⟨(R u84 Z1031 84),(R (R Z4847 u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5703 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),Z6548,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3976,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1181,(R (R Z5040 u62 62) u126 126),Z1181,Z1181⟩,⟨(R u103 Z2010 103),Z6052,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2852,(R (R Z6937 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z524,(R (R Z4363 u62 62) u126 126),Z524,Z524⟩,⟨Z1321,Z5230,Z1321,Z1321⟩,⟨(R u44 Z2199 44),Z6224,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7315,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,Z7491,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4749 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),(R (R Z5540 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2509 113),Z6416,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3733,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1077 93),Z4909,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R (R Z5777 u36 36) u62 62) u126 126),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨Z2660,Z6590,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4042 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1209,Z5090,Z1209,Z1209⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6096,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2877,(R Z6991 u92 92),Z2877,Z2877⟩⟩,⟨⟨Z554,(R Z4429 u36 36),Z554,Z554⟩,⟨(R Z1355 u92 92),Z5264,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2246 44),Z6264,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3272 63),(R (R Z7407 u16 16) u80 80),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,(R (R Z7430 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u44 Z585 44),Z4531,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1386,(R (R Z5429 u62 62) u126 126),Z1386,Z1386⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R Z6310 u16 16) u80 80),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3575,Z7533,(R u84 Z173 84)⟩,⟨(R u84 Z924 84),(R (R Z4782 u62 62) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1580 93),(R Z5610 u36 36),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2530 49),Z6470,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z331,Z3818,Z331,Z331⟩,⟨Z1128,(R Z4969 u36 36),Z1128,Z1128⟩,⟨Z1856,Z5976,Z1856,Z1856⟩,⟨(R u102 Z2772 102),Z6690,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z483,Z4164,Z483,Z483⟩,⟨(R u84 Z1239 84),(R (R Z5136 u62 62) u126 126),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2115 109),Z6150,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2939 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3390,(R (R Z7448 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z671,Z4656,Z671,Z671⟩,⟨(R u29 Z1468 29),Z5460,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6344 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z194,Z3619,Z7661,Z194⟩,⟨(R u84 Z971 84),(R (R Z4824 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1647,Z5659,Z1647,Z1647⟩,⟨(R u49 Z2577 49),(R Z6504 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z356,Z3866,Z356,Z356⟩,⟨Z1158,(R Z5002 u36 36),Z1158,Z1158⟩,⟨(R u102 Z1966 102),Z6018,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u103 Z2829 103),Z6809,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z505,(R (R Z4246 u62 62) u126 126),Z505,Z505⟩,⟨(R u93 Z1281 93),(R (R Z5188 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,(R Z6190 u92 92),Z2182,Z2182⟩,⟨(R u63 Z3018 63),(R (R Z7293 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R (R Z7476 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z747 u16 16),(R (R Z4715 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),Z5516,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),Z6390,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3689,Z7833,(R Z272 u38 38)⟩,⟨(R u84 Z1038 84),Z4855,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5732,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2615 113),Z6558,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z385,Z4003,Z385,Z385⟩,⟨Z1191,Z5047,Z1191,Z1191⟩,⟨(R u103 Z2022 103),Z6062,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2859,(R (R Z6943 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z537,Z4379,Z537,Z537⟩,⟨Z1328,(R Z5237 u36 36),Z1328,Z1328⟩,⟨Z2229,Z6240,Z2229,Z2229⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z7319,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3505,Z7498,(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4755,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1529 93),Z5566,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2513 113),Z6428,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3756,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1095,Z4917,Z1095,Z1095⟩,⟨(R Z1791 u39 39),(R (R Z5841 u62 62) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6597,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4054,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1216,Z5096,Z1216,Z1216⟩,⟨(R u103 Z2062 103),(R (R Z6110 u16 16) u80 80),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2881,(R (R Z7070 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨Z558,Z4445,Z558,Z558⟩,⟨(R Z1359 u92 92),(R (R (R Z5275 u36 36) u62 62) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),Z6278,(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R u124 Z3307 124),(R (R Z7411 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R (R (R Z7434 u16 16) u80 80) u92 92),(R u65 Z26 65)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z4546 u62 62) u126 126),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R Z1408 u92 92),Z5437,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2336 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 Z177 84),Z3589,Z7538,(R u84 Z177 84)⟩,⟨Z928,Z4802,Z928,Z928⟩,⟨(R u93 Z1591 93),Z5632,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),Z6478,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3823,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1139,Z4975,Z1139,Z1139⟩,⟨(R Z1865 u108 108),(R Z5986 u92 92),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2782 u126 126),(R (R Z6716 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z491,(R (R Z4184 u62 62) u126 126),Z491,Z491⟩,⟨Z1243,Z5143,Z1243,Z1243⟩,⟨(R u109 Z2128 109),Z6158,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2970 u60 60),(R (R Z7190 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3408,(R (R Z7455 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z695 u16 16),(R (R Z4667 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1474 29),(R Z5469 u36 36),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2421 109),Z6352,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,Z7673,(R u65 Z221 65)⟩,⟨(R u84 Z1016 84),Z4831,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1656 u80 80),(R (R (R Z5670 u36 36) u62 62) u126 126),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2587 49),(R Z6524 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z363,Z3881,Z363,Z363⟩,⟨Z1167,Z5008,Z1167,Z1167⟩,⟨(R u102 Z1970 102),Z6030,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2841,Z6903,Z2841,Z2841⟩⟩,⟨⟨Z509,Z4316,Z509,Z509⟩,⟨(R u93 Z1293 93),Z5211,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2186 u108 108),Z6198,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3033 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R (R Z7481 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z768,Z4736,Z768,Z768⟩,⟨(R u93 Z1497 93),Z5526,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2495 49),Z6398,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z281,Z3710,Z281,Z281⟩,⟨Z1042,(R (R (R Z4866 u36 36) u62 62) u126 126),Z1042,Z1042⟩,⟨(R u102 Z1750 102),Z5738,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2628,Z6566,Z2628,Z2628⟩⟩,⟨⟨(R Z400 u80 80),(R Z4012 u36 36),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1197,Z5062,Z1197,Z1197⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6070,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2868,(R Z6948 u92 92),Z2868,Z2868⟩⟩,⟨⟨Z543,Z4398,Z543,Z543⟩,⟨Z1341,(R (R Z5245 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2235,Z6248,Z2235,Z2235⟩,⟨(R u63 Z3216 63),(R (R Z7398 u16 16) u80 80),(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3528,(R Z7512 u92 92),(R u65 Z129 65)⟩,⟨Z900,Z4761,Z900,Z900⟩,⟨(R Z1552 u126 126),Z5572,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2517 113),Z6438,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z303,Z3763,Z303,Z303⟩,⟨Z1102,(R (R Z4935 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1799,(R (R Z5855 u62 62) u126 126),Z1799,Z1799⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6612,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z459,Z4079,Z459,Z459⟩,⟨(R Z1227 u20 20),Z5104,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u103 Z2066 103),Z6118,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2886,(R (R Z7074 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z562,Z4471,Z562,Z562⟩,⟨Z1364,Z5299,Z1364,Z1364⟩,⟨(R u45 Z2301 45),Z6288,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7415 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40170 ok40170)
