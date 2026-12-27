import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s39591 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 1130533264412213352) (lf 77978150488493595035746308)) (node (lf 3825541129) (lf 1008913531129298998) (lf 140753864687732) (lf 3825541129)) (node (lf 1663171) (lf 8264952085320225423400) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 9298167925027583557696) (lf 7449927751) (lf 7449927751))) (node (node (lf 4899282953) (lf 3342691) (lf 972885280778911752) (lf 4899282953)) (node (lf 3154485289) (lf 1144052852273938499) (lf 3154485289) (lf 3154485289)) (node (lf 12249124504285601153036) (lf 8855247897879028072492) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007368016167116) (lf 747682759421771784) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 98966046916740) (lf 117658683621404) (lf 1153030365788028942) (lf 98966046916740)) (node (lf 93694038668630720082395158) (lf 100061195714588) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 9297978763947629002798) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138554908754148) (lf 138003205963790) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1368227) (lf 819749701120606252) (lf 9002902910864219226148) (lf 1368227)) (node (lf 1564843) (lf 7527082316872943042590) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 9371864822732938641460) (lf 14967038111) (lf 14967038111)) (node (lf 115457101795695841518534718) (lf 138003206160422) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1089541) (lf 3522875) (lf 140754334679156) (lf 1089541)) (node (lf 1044928033423917192) (lf 1144021520621748288) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12027736550504451858498) (lf 7896071247040891846696) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7584161865) (lf 9298167929425630068808) (lf 7584161865) (lf 7584161865))) (node (node (lf 1946263563) (lf 3375481) (lf 1153051256106614792) (lf 1946263563)) (node (lf 7583834153) (lf 783718697226534940) (lf 7583834153) (lf 7583834153)) (node (lf 1826959) (lf 8265006130714777223212) (lf 1826959) (lf 1826959)) (node (lf 132507192058031) (lf 1098963530357309448) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 819742003734659206) (lf 756694358199435294) (lf 7305739396888977145876) (lf 819742003734659206)) (node (lf 135801968320663) (lf 963880277192015900) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 9371846805035894243374) (lf 778323) (lf 778323)) (node (lf 140204310323415) (lf 1130512368053829652) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99517413499013) (lf 1080971124496269356) (lf 1108004266729979942) (lf 99517413499013)) (node (lf 4094074909) (lf 7896107270340352737310) (lf 4094074909) (lf 4094074909)) (node (lf 17248821465) (lf 7379562420672666271798) (lf 17248821465) (lf 17248821465)) (node (lf 141304224555201) (lf 1130533261190987832) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221601413) (lf 3408201) (lf 6051198663690790535176) (lf 13221601413)) (node (lf 7315234829) (lf 1080976073842098252) (lf 7315234829) (lf 7315234829)) (node (lf 13490512069) (lf 9371864816135868874792) (lf 13490512069) (lf 13490512069)) (node (lf 1080992018976014504) (lf 9371954907919625748556) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3154370575) (lf 3408255) (lf 1153003977374351372) (lf 3154370575)) (node (lf 64325255864357) (lf 900814488306286620) (lf 64325255864357) (lf 64325255864357)) (node (lf 131956429390024) (lf 9371864818334892130348) (lf 131956429390024) (lf 131956429390024)) (node (lf 1657386792662171752) (lf 747682759690207244) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 221203) (lf 1080971123556745246) (lf 1153052356423565332) (lf 221203)) (node (lf 466999) (lf 1008923970718318620) (lf 466999) (lf 466999)) (node (lf 2056403) (lf 8855446057362144362542) (lf 2056403) (lf 2056403)) (node (lf 1693418338862825528) (lf 138003206029334) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 88859811120682653817520134) (lf 1008901984982138926) (lf 140751985377336) (lf 88859811120682653817520134)) (node (lf 4228309039) (lf 9298167906335885885470) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 1135007169977679926) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 1130531062973005892) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 8781388844198808289288) (lf 9597689991)) (node (lf 7449468971) (lf 1080981569252753494) (lf 7449468971) (lf 7449468971)) (node (lf 8560262138234951729288) (lf 6715398563727063498796) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016824881924623630630956) (lf 9372026971011221946454) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161191059) (lf 98960543219740) (lf 1153051256375050252) (lf 14161191059)) (node (lf 134702859460757) (lf 1080959575597105180) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 6715425586424339398702) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 1130537656284774412) (lf 16443662547) (lf 16443662547))) (node (node (lf 12819095703) (lf 918826688060915747) (lf 1062968269382451222) (lf 12819095703)) (node (lf 105565532881064) (lf 8264898036627138740254) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101305037) (lf 864790090139303988) (lf 15101305037) (lf 15101305037)) (node (lf 114852565098911132447113276) (lf 1130531060825522212) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2751782949) (lf 1008913530995081268) (lf 1044953874094161990) (lf 2751782949)) (node (lf 1581121) (lf 6715398561528040243240) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 9298059838636526469184) (lf 16443580645) (lf 16443580645)) (node (lf 3473693) (lf 1130537660177088582) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1108013062084804712) (lf 1335429)) (node (lf 101716168335525) (lf 1135014320695902262) (lf 1153052362329145452) (lf 101716168335525)) (node (lf 97926681079912863791333380) (lf 7084369471799921393704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 918844280784126024) (lf 6912794663) (lf 6912794663))) (node (node (lf 109960357789828) (lf 3178861) (lf 8781541966586139164680) (lf 109960357789828)) (node (lf 385065) (lf 810734797835190300) (lf 385065) (lf 385065)) (node (lf 15906611405) (lf 7379517379178834346028) (lf 15906611405) (lf 15906611405)) (node (lf 9298226494919463764140) (lf 882790748243132424) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3691175955) (lf 123156241842204) (lf 140751985033230) (lf 3691175955)) (node (lf 93696104730989123407757334) (lf 1135007169977434140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 864786791604420654) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513980596) (lf 1071941932995690510) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 29140078370853) (lf 900827139401121836) (lf 1108004266595762212) (lf 29140078370853)) (node (lf 1466523) (lf 9297969747952281223198) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 1135006070466052148) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106302) (lf 1130533259983028262) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 8707493781512778776584) (lf 1409392645)) (node (lf 1400875) (lf 963880284506996808) (lf 1400875) (lf 1400875)) (node (lf 14430052551) (lf 7527172394363048755240) (lf 14430052551) (lf 14430052551)) (node (lf 108807456308923179341512744) (lf 9372081006510169096264) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5167620109) (lf 3539321) (lf 1153056753664835592) (lf 5167620109)) (node (lf 1466419) (lf 900812289282998300) (lf 1466419) (lf 1466419)) (node (lf 16040648847) (lf 7527172396562072010796) (lf 16040648847) (lf 16040648847)) (node (lf 17114718443) (lf 140747891343368) (lf 17114718443) (lf 17114718443))) (node (node (lf 963870386419851398) (lf 810737553727979550) (lf 9002839851673342902292) (lf 963870386419851398)) (node (lf 9076626847213796245654) (lf 1144024264971190300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 614427) (lf 8855355985369596788782) (lf 614427) (lf 614427)) (node (lf 1144050111280365782) (lf 1130531059751780372) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 6641602578041397330052) (lf 1144008871808360492) (lf 1153052357631524902) (lf 6641602578041397330052)) (node (lf 8389107741) (lf 918821191039942686) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 7896107283534492270646) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564759124213952) (lf 1107986671322202139) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 7231862348606289805445) (lf 3293515) (lf 8559955857719852957704) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 117658683621460) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490512009) (lf 1144006672785244200) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 1008923970718318676) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911367) (lf 89620801110044) (lf 1153012773467504652) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 1008900880973791260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102158438002440724053245970) (lf 1135001672419541036) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419363561) (lf 882790748511567884) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269899) (lf 1144003926154002462) (lf 1153011674626949142) (lf 1269899)) (node (lf 3825639465) (lf 1080987063388209180) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956932425629850) (lf 9372026949020989390894) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 1130534358420930582) (lf 1024123) (lf 1024123))) (node (node (lf 127005338443943) (lf 1080971124630487086) (lf 1153051259327840312) (lf 127005338443943)) (node (lf 8523341871) (lf 6641602578033813061672) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 9298122883533751631926) (lf 1876069) (lf 1876069)) (node (lf 3490059) (lf 1130537660042870852) (lf 3490059) (lf 3490059)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 7305658325498614562824) (lf 10134610055)) (node (lf 25841409253391) (lf 1080987068958376032) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679563) (lf 783720898799976492) (lf 1679563) (lf 1679563)) (node (lf 139104127639757) (lf 9372081019704308629600) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220629) (lf 107214597963804) (lf 6789077437138304417806) (lf 1220629)) (node (lf 9002857885867424759956) (lf 864790088797028380) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248573974) (lf 810743596075876398) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16309182643) (lf 140754333827084) (lf 16309182643) (lf 16309182643))) (node (node (lf 15101075615) (lf 1008913530189774888) (lf 1153052356557783062) (lf 15101075615)) (node (lf 1007677) (lf 7379472335485979164702) (lf 1007677) (lf 1007677)) (node (lf 6510338135) (lf 9371810779537410097204) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131228) (lf 1130534359360454692) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3825541159) (lf 1135014320561684532) (lf 140751985492038) (lf 3825541159)) (node (lf 141300197744825) (lf 783718699776720936) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 8265060184905422045248) (lf 15906676933) (lf 15906676933)) (node (lf 3408159) (lf 140754334302278) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1071986464089030764) (lf 1335431)) (node (lf 128105521160359) (lf 918839882200670272) (lf 1153056760509939822) (lf 128105521160359)) (node (lf 125907571875973) (lf 7896026211044618059816) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257831) (lf 1008916274136907848) (lf 15638257831) (lf 15638257831))) (node (node (lf 109962438189188) (lf 3162479) (lf 1044953869933412360) (lf 109962438189188)) (node (lf 925743) (lf 918821190502694940) (lf 925743) (lf 925743)) (node (lf 8707854107422429315212) (lf 8264961094718503436332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324271) (lf 118757658787848) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5838921751) (lf 131948912074780) (lf 1153056754067488782) (lf 5838921751)) (node (lf 101717107859607) (lf 105558753935388) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564376776) (lf 9298023799943902789678) (lf 14564376776) (lf 14564376776)) (node (lf 8523800663) (lf 140747891392526) (lf 8523800663) (lf 8523800663))) (node (node (lf 88255274414891845003001860) (lf 94568939421740) (lf 1153052357497307172) (lf 88255274414891845003001860)) (node (lf 2056347) (lf 8264961087021922041886) (lf 2056347) (lf 2056347)) (node (lf 193520556818524) (lf 9298122882434240004148) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304359002353) (lf 1130538757541249062) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 6124958618387998687240) (lf 4630683653)) (node (lf 15772000427) (lf 1144024269602144328) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 8855337967672552390696) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 1135019264605585484) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112711552835717) (lf 3391869) (lf 6051198665889813790732) (lf 112711552835717)) (node (lf 12148170899) (lf 1008898681950502940) (lf 12148170899) (lf 12148170899)) (node (lf 1974477) (lf 8855337969871575646252) (lf 1974477) (lf 1974477)) (node (lf 16040911023) (lf 639588121155059724) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825377289) (lf 900827138461597726) (lf 1062968269248233492) (lf 3825377289)) (node (lf 35737953558581) (lf 1080976068271767580) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 1008901980485746734) (lf 1810635) (lf 1810635)) (node (lf 1144050110474928310) (lf 1130538756333289492) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8412526040113556504708) (lf 819750800632234030) (lf 1153029269094957112) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 9371864810638310735902) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 9371846809433940754486) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 140749837393976) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3490125) (lf 6124994647185017716744) (lf 2617319431)) (node (lf 846771849111306380) (lf 123158389325908) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14564270277) (lf 9371909852132142661672) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023324234301610) (lf 1135030259721961556) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783713206178758790) (lf 107213658325020) (lf 972885281047347212) (lf 783713206178758790)) (node (lf 134702591025331) (lf 810743593928343580) (lf 134702591025331) (lf 134702591025331)) (node (lf 1089988771729391762) (lf 9298122878036193493036) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175177961) (lf 138003205947404) (lf 16175177961) (lf 16175177961))) (node (node (lf 10478164998020038606860) (lf 783718705078321192) (lf 9076545764274534137878) (lf 10478164998020038606860)) (node (lf 466985) (lf 1144046255204073500) (lf 466985) (lf 466985)) (node (lf 8389402717) (lf 819754093865517108) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 747687708499165220) (lf 2056435) (lf 2056435))) (node (node (lf 100617059360903) (lf 1144021519413788718) (lf 1153030369411907652) (lf 100617059360903)) (node (lf 12953575583) (lf 7527046293573482151976) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 9371954895824997842998) (lf 7047258149) (lf 7047258149)) (node (lf 3375385) (lf 140750642700356) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 1153012773199069192) (lf 13355901063)) (node (lf 131403384971407) (lf 1144037463741677664) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663115) (lf 9297942734051098345516) (lf 1663115) (lf 1663115)) (node (lf 132507057823917) (lf 698134917183275016) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3557007381) (lf 109955995164700) (lf 972868788506902542) (lf 3557007381)) (node (lf 1499191) (lf 963869282075574300) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 9297969756748374245422) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852679253) (lf 738675560569667598) (lf 7852679253) (lf 7852679253))) (node (node (lf 15033958558) (lf 1134999476013858856) (lf 972868789983297572) (lf 15033958558)) (node (lf 417835) (lf 8264916051025648255006) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 8265042163909842763828) (lf 6376054815) (lf 6376054815)) (node (lf 9335178535360133824700) (lf 140754334023716) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57728185999399) (lf 900827140072210486) (lf 1153052359779008582) (lf 57728185999399)) (node (lf 17248559289) (lf 9297942731852075089960) (lf 17248559289) (lf 17248559289)) (node (lf 15369543845) (lf 963875879145603136) (lf 15369543845) (lf 15369543845)) (node (lf 3195173) (lf 138004548747372) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597579) (lf 3359035) (lf 1130538762373087342) (lf 1597579)) (node (lf 128104447385737) (lf 1008913531800387648) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026930679425286276) (lf 9371765736944066543656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 8855401035659521736776) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624254603) (lf 3342703) (lf 140751984984072) (lf 13624254603)) (node (lf 532525) (lf 1080950779503951900) (lf 532525) (lf 532525)) (node (lf 1827015) (lf 7379562415175108132908) (lf 1827015) (lf 1827015)) (node (lf 16175194347) (lf 1062934733338279944) (lf 16175194347) (lf 16175194347))) (node (node (lf 118208171532435) (lf 138551552344092) (lf 9002749779680795328532) (lf 118208171532435)) (node (lf 135801968418983) (lf 1135012667535654940) (lf 135801968418983) (lf 135801968418983)) (node (lf 761939) (lf 7896107279136445759534) (lf 761939) (lf 761939)) (node (lf 69826975031351) (lf 747682760227078164) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125905692598437) (lf 1008900885470511148) (lf 1153022670817132582) (lf 125905692598437)) (node (lf 4362575917) (lf 864777995511398430) (lf 4362575917) (lf 4362575917)) (node (lf 15101305049) (lf 9371954894725486215220) (lf 15101305049) (lf 15101305049)) (node (lf 141304358904001) (lf 1130512370469748792) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11074084997) (lf 3162439) (lf 8781289765007005958152) (lf 11074084997)) (node (lf 1417261) (lf 112163272949836) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 7896125290236420390952) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461608) (lf 9298122895628379537484) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112161729912970) (lf 3506557) (lf 9002677717688710758412) (lf 112161729912970)) (node (lf 16308920467) (lf 783720896249823260) (lf 16308920467) (lf 16308920467)) (node (lf 15101173961) (lf 7896125292435443646508) (lf 15101173961) (lf 15101173961)) (node (lf 62129856946281) (lf 1130484879725854732) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 153935386165256) (lf 1008895937332641822) (lf 140751985082388) (lf 153935386165256)) (node (lf 4362543159) (lf 123151745450012) (lf 4362543159) (lf 4362543159)) (node (lf 1827019) (lf 8265105211006091182126) (lf 1827019) (lf 1827019)) (node (lf 7986815033) (lf 1130504671606538262) (lf 7986815033) (lf 7986815033))) (node (node (lf 56628540203047) (lf 900827139535339566) (lf 1062968271664152632) (lf 56628540203047)) (node (lf 4362592311) (lf 1144001175227105310) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 9298077847537477845046) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 1130512371275055172) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764852231) (lf 3424597) (lf 6789140484234552836104) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 138551552344148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638143177) (lf 9298239969427482083368) (lf 15638143177) (lf 15638143177)) (node (lf 68727060930637) (lf 8855446079352376918102) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 106505) (lf 95668450738204) (lf 1071975467966119948) (lf 106505)) (node (lf 103916265447589) (lf 918829986595848220) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544200348022960848916) (lf 9371954890327439704108) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1990771) (lf 1130533258238197772) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777399830) (lf 864783498371137576) (lf 1153022669743390742) (lf 10551960982613777399830)) (node (lf 106115288703145) (lf 6715371534432717832222) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820701) (lf 9297978767246163886132) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366077) (lf 891802896575283236) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8486285992611741450374) (lf 107214463991860) (lf 1153049061109858372) (lf 8486285992611741450374)) (node (lf 17114325175) (lf 8855211866882985787432) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 900825484228100160) (lf 7852564549) (lf 7852564549)) (node (lf 3522841) (lf 1130531063107223622) (lf 3522841) (lf 3522841)))) (node (node (node (lf 73733) (lf 3162467) (lf 8560117987306438590472) (lf 73733)) (node (lf 1071952929991475342) (lf 1144046257687216240) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928551661581) (lf 7527082324569524437036) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 698139315229851656) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801187861) (lf 112163272884252) (lf 1153022669206519822) (lf 46732801187861)) (node (lf 30239992635415) (lf 1144013269854748700) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 819750795330633774) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852433461) (lf 882790748645785614) (lf 7852433461) (lf 7852433461))) (node (node (lf 319523) (lf 783720904101576748) (lf 8560118002699601379364) (lf 319523)) (node (lf 1548459) (lf 7527055295275178770462) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 7896125296833490157620) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902529118) (lf 1130511269750145062) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7046766629) (lf 100066497560630) (lf 1108015265201700972) (lf 7046766629)) (node (lf 614467) (lf 7379508369780556333096) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1144019866924777536) (lf 7986815079) (lf 7986815079)) (node (lf 3162407) (lf 138005219836022) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 1106053) (lf 3375405) (lf 1071984265065775208) (lf 1106053)) (node (lf 7046897705) (lf 1080963977066709046) (lf 140753998905462) (lf 7046897705)) (node (lf 1728707) (lf 8855247895680004816936) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 9298239982621621616704) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261111943) (lf 3178857) (lf 1153029265873731592) (lf 110512261111943)) (node (lf 4362461229) (lf 1144052856904466556) (lf 4362461229) (lf 4362461229)) (node (lf 12249124504285601103884) (lf 9297969755648862617644) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9298240007368016167084) (lf 1130494775062216712) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 98966046916740) (lf 117653516083228) (lf 1044953870336065550) (lf 98966046916740)) (node (lf 93696104730989123407855654) (lf 963870381587218460) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 9371765740242601426990) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 1044920335231418382) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1400995) (lf 878301994438541356) (lf 1153030367264423972) (lf 1400995)) (node (lf 1564827) (lf 810734799982854174) (lf 1564827) (lf 1564827)) (node (lf 2089183) (lf 963869282075836468) (lf 2089183) (lf 2089183)) (node (lf 141304358953199) (lf 1044926383417786406) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 140754334695542) (lf 1409359877)) (node (lf 8560118005452542083208) (lf 918844280247222339) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027736542807803314182) (lf 8265006128515753967656) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584161833) (lf 9371954905720602493000) (lf 7584161833) (lf 7584161833))) (node (node (lf 1946263557) (lf 3408249) (lf 9003083039456151584776) (lf 1946263557)) (node (lf 925737) (lf 810740295393411100) (lf 925737) (lf 925737)) (node (lf 1958031) (lf 8855301941074556616748) (lf 1958031) (lf 1958031)) (node (lf 17114734831) (lf 1130537656016338952) (lf 17114734831) (lf 17114734831))) (node (node (lf 963857191810515078) (lf 774708756708950046) (lf 972878684514353172) (lf 963857191810515078)) (node (lf 7010591510958326464662) (lf 1008916274136809500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 918829987132964910) (lf 778315) (lf 778315)) (node (lf 140204310323383) (lf 118757658886164) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 125906229502117) (lf 1135001675037114412) (lf 140751985229862) (lf 125906229502117)) (node (lf 8389107765) (lf 8265042151815214858270) (lf 8389107765) (lf 8389107765)) (node (lf 1843417) (lf 7527136373262611120182) (lf 1843417) (lf 1843417)) (node (lf 141303419248833) (lf 1071957876786708536) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 6124985639985762959368) (lf 11074183301)) (node (lf 59926403915789) (lf 1135019264605519939) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125765) (lf 1008898681950863400) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 9298239989218691383372) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911371) (lf 3441023) (lf 9076536751577721241612) (lf 96217938911371)) (node (lf 64325255864341) (lf 918828887084204060) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 963864884029325356) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 1130494775330652172) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 221195) (lf 1134996726899245086) (lf 1153055654958497812) (lf 221195)) (node (lf 4362543157) (lf 1080981565829988380) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 9298167915131978907694) (lf 1728667) (lf 1728667)) (node (lf 206716105719864) (lf 1044920335768289302) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 88859811120685952352403462) (lf 1008913530592428078) (lf 9076843020541638803512) (lf 88859811120685952352403462)) (node (lf 4228309023) (lf 9298239963929923944478) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 1144014369366638646) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 1130533261996294212) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 9002749773083725561864) (lf 10134560903)) (node (lf 3154436111) (lf 1135024764781297750) (lf 3154436111) (lf 3154436111)) (node (lf 1663051) (lf 7084333445201925619756) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 9372081014206750490710) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 107214463729692) (lf 1153052355886694412) (lf 12013723795)) (node (lf 134702322458773) (lf 1135002771930857500) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 7084360467899201519662) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 1107970729880502284) (lf 16443662515) (lf 16443662515))) (node (node (lf 14966579351) (lf 107213658685480) (lf 1108004265656238102) (lf 14966579351)) (node (lf 516157) (lf 8855193846986918133790) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 8265006135112823734324) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719085) (lf 1062939682415673380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31338833174565) (lf 1080962877555081268) (lf 1062968272603676742) (lf 31338833174565)) (node (lf 4362575929) (lf 7084333443002902364200) (lf 4362575929) (lf 4362575929)) (node (lf 15638241477) (lf 9371846814931498893376) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 1107994370387132486) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1130538761970434152) (lf 1597573)) (node (lf 92919941079177) (lf 1144014371850010678) (lf 1153055660864077932) (lf 92919941079177)) (node (lf 97926681115941660810297348) (lf 7379517376979811090472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 8265060189303468556360) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812293645844612) (lf 3244397) (lf 9002902895471056437256) (lf 900812293645844612)) (node (lf 7583686697) (lf 819741997224149020) (lf 7583686697) (lf 7583686697)) (node (lf 15906480269) (lf 7527091331768779194412) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007367613317292) (lf 1130511267736879112) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3691241495) (lf 123151745310748) (lf 9076861011850404134926) (lf 3691241495)) (node (lf 101717107957927) (lf 1144014369366392860) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 7896071250339426730030) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138554908639412) (lf 1130534357884059662) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 29140078338053) (lf 918828887084204067) (lf 140751985213476) (lf 29140078338053)) (node (lf 2056371) (lf 7084369466302363254814) (lf 2056371) (lf 2056371)) (node (lf 193520556818524) (lf 1144013269855010868) (lf 193520556818524) (lf 193520556818524)) (node (lf 9445881521099733975230) (lf 1071947981182058534) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 1152998479547695112) (lf 2483134469)) (node (lf 3154485291) (lf 1135017065582231619) (lf 3154485291) (lf 3154485291)) (node (lf 15503909063) (lf 900812290088566824) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404873) (lf 963882476215369804) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5167751181) (lf 3187075) (lf 6789041407241773760524) (lf 5167751181)) (node (lf 3691421747) (lf 918826688060915740) (lf 3691421747) (lf 3691421747)) (node (lf 1071978770662473870) (lf 900814489111822380) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040943791) (lf 140754333794312) (lf 16040943791) (lf 16040943791))) (node (node (lf 1543675913) (lf 819744752982736926) (lf 9076626827968315326484) (lf 1543675913)) (node (lf 9076653869361651826838) (lf 112155823800348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 9298077843139431333934) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365750) (lf 1130533258775068692) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8412526040113757855906) (lf 1144021519279570988) (lf 1153055656166457382) (lf 8412526040113757855906)) (node (lf 12953559221) (lf 7896125284738862252062) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 8265042165009354391606) (lf 1892581) (lf 1892581)) (node (lf 9482770506746634698944) (lf 1107986673805738040) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1105927) (lf 3391821) (lf 8707529810309797806088) (lf 1105927)) (node (lf 130303739125901) (lf 117653516222531) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668906183) (lf 8265105207707556298792) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726059) (lf 1080981565829988436) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480967) (lf 86865915133980) (lf 972878683977482252) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 1080958476085461020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 1144008871808499756) (lf 16309215443) (lf 16309215443)) (node (lf 16175194345) (lf 891797947766325260) (lf 16175194345) (lf 16175194345))) (node (node (lf 10478020865789331144716) (lf 1144021518340046878) (lf 6789149499130388987926) (lf 10478020865789331144716)) (node (lf 466997) (lf 1135030259721961500) (lf 466997) (lf 466997)) (node (lf 1810525) (lf 9372080992216517935150) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 1130537656955863062) (lf 1040507) (lf 1040507))) (node (node (lf 100616656707719) (lf 1135002774548742190) (lf 9076870042139403075640) (lf 100616656707719)) (node (lf 8523341855) (lf 6715389554328785485864) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 9371909859828724056118) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 1130538759554515012) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 972868788104249352) (lf 11208351879)) (node (lf 61026049810471) (lf 1135030262339436640) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 7895990184446622285868) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 9372081028500401651824) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1946329107) (lf 105564055535644) (lf 972859992413749262) (lf 1946329107)) (node (lf 9002839869819446395028) (lf 900818886352863260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 7896017207143898185774) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056519836713138) (lf 698139315632504846) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1573022) (lf 1080956280485314600) (lf 1153055655092715542) (lf 1573022)) (node (lf 516147) (lf 7527046288075924013086) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 7527172400960118521908) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345131196) (lf 1130537657895387172) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2751782921) (lf 1144013272338382900) (lf 1153049061244076102) (lf 2751782921)) (node (lf 17248559295) (lf 7895990182247599030312) (lf 17248559295) (lf 17248559295)) (node (lf 15906676901) (lf 8855355995265201438784) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 127557845606504) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1130534364192292972) (lf 1597575)) (node (lf 128104447402121) (lf 918841539252813888) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026932878649893058) (lf 8264961092519480180776) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16577847527) (lf 1135017065582329928) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 3211631) (lf 1062968268442927112) (lf 1006739467)) (node (lf 4362444841) (lf 86867055984668) (lf 4362444841) (lf 4362444841)) (node (lf 1663175) (lf 8855256905078282829868) (lf 1663175) (lf 1663175)) (node (lf 69826438291503) (lf 138003205914632) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 47832447049751) (lf 131954482479132) (lf 972859992816402452) (lf 47832447049751)) (node (lf 135802102669479) (lf 963875879145439260) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687688) (lf 9371810776238875213870) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523800631) (lf 140754333843470) (lf 8523800631) (lf 8523800631))) (node (node (lf 88255274414894044026257412) (lf 107213927120940) (lf 972878685722312742) (lf 88255274414894044026257412)) (node (lf 9224227824150015983770) (lf 8855256897381701435422) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 23623114846) (lf 9371909858729212428340) (lf 23623114846) (lf 23623114846)) (node (lf 141304359002337) (lf 140754334040102) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 7305550239107557474312) (lf 4630814725)) (node (lf 11745452171) (lf 112155823800355) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 9298059825442386935848) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474212521) (lf 1144026463994544204) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 94567463469188) (lf 3416479) (lf 6124985642184786214924) (lf 94567463469188)) (node (lf 16308936883) (lf 1080956277062172700) (lf 16308936883) (lf 16308936883)) (node (lf 1843401) (lf 9298059827641410191404) (lf 1843401) (lf 1843401)) (node (lf 17114718383) (lf 666609712476880908) (lf 17114718383) (lf 17114718383))) (node (node (lf 1261038683465875464) (lf 918841536971112478) (lf 1071975468502990868) (lf 1261038683465875464)) (node (lf 3825655861) (lf 1135019264605519900) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 1080959575597416494) (lf 2056413) (lf 2056413)) (node (lf 9372058511608756486326) (lf 140754333892628) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1368103) (lf 878301994572759086) (lf 8560181064089500958776) (lf 1368103)) (node (lf 16980091061) (lf 1008893184392724510) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 7896125297933001785398) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 140754334187576) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3539277) (lf 7305586267904576503816) (lf 4764803079)) (node (lf 1062952877763674276) (lf 131952334995540) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638012101) (lf 8855446054063609479208) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 1144037459110920276) (lf 1941613) (lf 1941613))) (node (node (lf 1006739465) (lf 94568939094044) (lf 972886380558991372) (lf 1006739465)) (node (lf 99517816152213) (lf 819750793317302300) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158341) (lf 9371909854331165917228) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248952557) (lf 1044920335097200652) (lf 17248952557) (lf 17248952557))) (node (node (lf 85837127663780156267462668) (lf 878297596123529256) (lf 1153012774138593302) (lf 85837127663780156267462668)) (node (lf 106115288719541) (lf 1144052852273938460) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321693) (lf 7896026217641687826484) (lf 6510321693) (lf 6510321693)) (node (lf 2056427) (lf 1130494776941264932) (lf 2056427) (lf 2056427))) (node (node (lf 127005875364007) (lf 819754099167117364) (lf 1044953873959944260) (lf 127005875364007)) (node (lf 17114341567) (lf 774711500521963560) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 9298239977124063477814) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 140754334285892) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 7231952413996934955016) (lf 13356032135)) (node (lf 131403384938639) (lf 1135039058432458864) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 9371729710346070769708) (lf 1679437) (lf 1679437)) (node (lf 139104396091597) (lf 1130480481410842632) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5704491029) (lf 109964249595932) (lf 1153012773601722382) (lf 5704491029)) (node (lf 31339772698647) (lf 1008905279020367900) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 9371756733043346669614) (lf 122610110881943) (lf 122610110881943)) (node (lf 68727329415253) (lf 747682759824424974) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15033958558) (lf 1144006672784883747) (lf 8560036937906308562980) (lf 15033958558)) (node (lf 94905178124558540946620442) (lf 9297933719155262193694) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523603999) (lf 9298059832039456702516) (lf 8523603999) (lf 8523603999)) (node (lf 2089087) (lf 828753601303609382) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241161) (lf 918834384642424867) (lf 1153055658313941062) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 9371729708147047514152) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 1008911876090396736) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227941) (lf 130856380489838) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 140753461534830) (lf 1335443)) (node (lf 128105521160329) (lf 1080969474624847936) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026932878448541828) (lf 7379562412976084877352) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 9298122893429356281928) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3457393) (lf 1153049057083326472) (lf 11476787339)) (node (lf 7583834157) (lf 1134993975837704220) (lf 7583834157) (lf 7583834157)) (node (lf 1958087) (lf 7527136367765052981292) (lf 1958087) (lf 1958087)) (node (lf 132507192090799) (lf 1130533257969762312) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985488007) (lf 139648916504604) (lf 6789149498030877360148) (lf 100615985488007)) (node (lf 135801968418967) (lf 1144019866924613660) (lf 135801968418967) (lf 135801968418967)) (node (lf 761931) (lf 8265042160611307880494) (lf 761931) (lf 761931)) (node (lf 140204310421719) (lf 1130494775867523092) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99517145063557) (lf 1008913530458210348) (lf 1153029267886997542) (lf 99517145063557)) (node (lf 4362575901) (lf 8855301933377975222302) (lf 4362575901) (lf 4362575901)) (node (lf 141302345474265) (lf 9298239976024551850036) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358772929) (lf 138003206307896) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13221568645) (lf 3211591) (lf 9002650693891923230728) (lf 13221568645)) (node (lf 3020251173) (lf 963882481382768716) (lf 3020251173) (lf 3020251173)) (node (lf 1477220814650114056) (lf 8265060171711282511912) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 8855486620552901755048) (lf 9371909871923351961676) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 918828891447050372) (lf 3539325) (lf 9076464693983683182604) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 810742494416699420) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174915785) (lf 8265060173910305767468) (lf 16174915785) (lf 16174915785)) (node (lf 7584211053) (lf 698140415009931276) (lf 7584211053) (lf 7584211053))) (node (node (lf 153935386148872) (lf 1008913529518686238) (lf 9003056024455457079316) (lf 153935386148872)) (node (lf 4362543159) (lf 131948912214044) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 8855401021365870575662) (lf 2056415) (lf 2056415)) (node (lf 7852597305) (lf 882790749182656534) (lf 7852597305) (lf 7852597305))) (node (node (lf 88858040197222780681601030) (lf 918841538044854318) (lf 1071975470918910008) (lf 88858040197222780681601030)) (node (lf 4362592303) (lf 8855401012569777553438) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 9371864823832450269238) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 118760410406980) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3539285) (lf 7305649318299359805448) (lf 2617434119)) (node (lf 1062952877763625100) (lf 139648916504660) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14564270217) (lf 9372026945722454507560) (lf 14564270217) (lf 14564270217)) (node (lf 68727060930605) (lf 9298167937122211463254) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 149534520999944) (lf 95662008287260) (lf 1108004264985149452) (lf 149534520999944)) (node (lf 101716973625493) (lf 95663149137948) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879316) (lf 9298239971626505338924) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913395) (lf 1071941932861472780) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399822) (lf 878307491728326696) (lf 972885281718435862) (lf 10551960982613777399822)) (node (lf 105565532897460) (lf 7379454321087469649950) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369933) (lf 9371765743541136310324) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 1130512369127571492) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8486322021408760414342) (lf 963869287243235380) (lf 9076861041537218084932) (lf 8486322021408760414342)) (node (lf 12819226783) (lf 9297933724652820332584) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 7896107289032050409536) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 1130533262130511942) (lf 3375389) (lf 3375389)))) (node (node (node (lf 335881) (lf 3195235) (lf 9002839845076273135624) (lf 335881)) (node (lf 1071961176664260750) (lf 1144046255204073539) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12249124504285601153092) (lf 810742496564248620) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127590573) (lf 1130484879457419272) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 98966046916740) (lf 10939432988) (lf 972885281181564942) (lf 98966046916740)) (node (lf 65424633258007) (lf 864791188308672540) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 7896026214343152943150) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329169461) (lf 891797947900542990) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 352291) (lf 878297596391964716) (lf 9076626836764408348708) (lf 352291)) (node (lf 1548443) (lf 783713202218582046) (lf 1548443) (lf 1548443)) (node (lf 15101321375) (lf 8265060178308352278580) (lf 15101321375) (lf 15101321375)) (node (lf 14093884496544902529086) (lf 891803996086911014) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 31338833158153) (lf 963870386754863158) (lf 140753327816812) (lf 31338833158153)) (node (lf 680003) (lf 7527082322370501181480) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 8855401031261475225664) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 17181638811) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1138821) (lf 3244337) (lf 1130534363923857512) (lf 1138821)) (node (lf 7046766601) (lf 1080971125167358006) (lf 9076861061328427384936) (lf 7046766601)) (node (lf 1613893) (lf 9297969753449839362088) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 9372026958916594040896) (lf 7986798663) (lf 7986798663))) (node (node (lf 110512261111941) (lf 3211625) (lf 972886380290555912) (lf 110512261111941)) (node (lf 385069) (lf 756691601501437980) (lf 385069) (lf 385069)) (node (lf 15906480325) (lf 9371756731943835041836) (lf 15906480325) (lf 15906480325)) (node (lf 8855504637150434525356) (lf 828747552714588168) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12080816260) (lf 117660831105052) (lf 1071975468100337678) (lf 12080816260)) (node (lf 93696104730989123407855638) (lf 1008906378532012060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 7379562416274619760686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138554908754100) (lf 1130531059349127182) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1466531) (lf 864785697394393132) (lf 1044953871812460580) (lf 1466531)) (node (lf 2056383) (lf 8264952079822667284510) (lf 2056383) (lf 2056383)) (node (lf 1826975) (lf 1008905279020630068) (lf 1826975) (lf 1826975)) (node (lf 141304358887647) (lf 1130531060959739942) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 6789032397843495747592) (lf 2483101701)) (node (lf 1044936279962468488) (lf 109956800512067) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 98531217821732469624815622) (lf 8855301938875533361192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 9298239987019668127816) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5167489029) (lf 3424633) (lf 1153052355618258952) (lf 5167489029)) (node (lf 925761) (lf 819747494782369820) (lf 925761) (lf 925761)) (node (lf 13624729743) (lf 9298023798844391161900) (lf 13624729743) (lf 13624729743)) (node (lf 140203907735727) (lf 1107970729612066824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963870386419851410) (lf 878296495940796446) (lf 8560117993903508357140) (lf 963870386419851410)) (node (lf 9076653869361651925158) (lf 1080973869248479260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 7896125293534955274286) (lf 778267) (lf 778267)) (node (lf 140204310192311) (lf 138003206012948) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125905692565637) (lf 1135014320024813612) (lf 9076861025044543668262) (lf 125905692565637)) (node (lf 4094009373) (lf 9298059819944828796958) (lf 4094009373) (lf 4094009373)) (node (lf 17248821465) (lf 8855301946572114755638) (lf 17248821465) (lf 17248821465)) (node (lf 1157564759124345056) (lf 1130534360702631992) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 6789068426640514777096) (lf 13221666949)) (node (lf 90673421238057828838834188) (lf 1135019269370642508) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270279) (lf 1080956277062533160) (lf 14564270279) (lf 14564270279)) (node (lf 7449976939) (lf 9372026965513663807564) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671480971) (lf 3506559) (lf 1153011673955860492) (lf 10671480971)) (node (lf 64324987297813) (lf 94563637493788) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 1008900880974118956) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363565) (lf 828747552983023628) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1302683) (lf 1134993975838007326) (lf 972867689532129302) (lf 1302683)) (node (lf 4362543157) (lf 1135024762163740700) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 9371954891426951331886) (lf 2056395) (lf 2056395)) (node (lf 206715971502136) (lf 1130531059885998102) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 100617059377319) (lf 1080959579020197934) (lf 9003074058645175894072) (lf 100617059377319)) (node (lf 8523341879) (lf 9372080983420424912926) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 8265105215404137693238) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 1071964473856475204) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 1153011673687425032) (lf 11208302727)) (node (lf 7449468967) (lf 1144031966183538774) (lf 7449468967) (lf 7449468967)) (node (lf 7181279307) (lf 7379481350381815316524) (lf 7181279307) (lf 7181279307)) (node (lf 139104396091627) (lf 9298240000213807661152) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161207443) (lf 100066497314844) (lf 1153056753933271052) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 1144009971319816220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12617996332616565440534) (lf 7379508373079091216430) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880275) (lf 140747891376140) (lf 16577880275) (lf 16577880275))) (node (node (lf 12819095695) (lf 1008898681950502947) (lf 140751985098774) (lf 12819095695)) (node (lf 499763) (lf 9297915704756752678942) (lf 499763) (lf 499763)) (node (lf 16980353229) (lf 8855301945472603127860) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719069) (lf 1130533259848810532) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 22542605918217) (lf 1080971125033140276) (lf 1071975471858434118) (lf 22542605918217)) (node (lf 1441187619047702584) (lf 7379481348182792060968) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 918839882737614912) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 1130538759688732742) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 140753058881640) (lf 1138823)) (node (lf 128104447402149) (lf 1144021519950659638) (lf 1153056760375722092) (lf 128104447402149)) (node (lf 97926681115943859833552900) (lf 7527091329569755938856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 9298077857433082495048) (lf 16577798375) (lf 16577798375))) (node (node (lf 900812293645844612) (lf 3309933) (lf 9076689871766028861448) (lf 900812293645844612)) (node (lf 532527) (lf 864777994168942620) (lf 532527) (lf 532527)) (node (lf 130305886822541) (lf 819749695819005996) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 891797947497889800) (lf 1957999) (lf 1957999))) (node (node (lf 5838725143) (lf 123158389325852) (lf 1153051256509267982) (lf 5838725143)) (node (lf 135802102669491) (lf 900825483422728220) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622509769) (lf 8265006131814288850990) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023543) (lf 1130537656418992142) (lf 2023543) (lf 2023543))) (node (node (lf 88255274414894044227608610) (lf 918828892922937388) (lf 9076861023945032040484) (lf 88255274414894044227608610)) (node (lf 1400987) (lf 7527091324072197799966) (lf 1400987) (lf 1400987)) (node (lf 193520556818524) (lf 8265105214304626065460) (lf 193520556818524) (lf 193520556818524)) (node (lf 9445881521099197104318) (lf 1130534359494672422) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 5460875831733246869512) (lf 4630618117)) (node (lf 11745468587) (lf 1135017070347386952) (lf 11745468587) (lf 11745468587)) (node (lf 14430036103) (lf 7896107275837910876200) (lf 14430036103) (lf 14430036103)) (node (lf 132506789404841) (lf 1008918473160163404) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217805837) (lf 3219847) (lf 972855594232954892) (lf 42334217805837)) (node (lf 3557187603) (lf 92364614205468) (lf 3557187603) (lf 3557187603)) (node (lf 1679561) (lf 7896107278036934131756) (lf 1679561) (lf 1679561)) (node (lf 17114718439) (lf 639588114712608780) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825393685) (lf 900806791724818462) (lf 1153022669609173012) (lf 3825393685)) (node (lf 9076653868811560468630) (lf 963882476215304220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 9371864819434403758126) (lf 1827037) (lf 1827037)) (node (lf 1144050111280234678) (lf 1071941933398343700) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8412490009117514285188) (lf 810743601377476654) (lf 7305793459875714990136) (lf 8412490009117514285188)) (node (lf 12953559213) (lf 8855355976573503766558) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 8855337975369133785142) (lf 1925349) (lf 1925349)) (node (lf 1157564758318907584) (lf 1130538758749208632) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1006706695) (lf 3440973) (lf 8781316786604770230280) (lf 1006706695)) (node (lf 130304812884133) (lf 123156241842260) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125705) (lf 8855401018067335692328) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 1144031961552699476) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222791) (lf 107212987154460) (lf 9076626823570268815372) (lf 11745222791)) (node (lf 93091568025198314593222676) (lf 1135001672419213340) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 8265105209906579554348) (lf 14430134419) (lf 14430134419)) (node (lf 17248952559) (lf 1130512367516958732) (lf 17248952559) (lf 17248952559))) (node (node (lf 10478164980977407000588) (lf 774711505823563816) (lf 7305658333195195957270) (lf 10478164980977407000588)) (node (lf 4362543145) (lf 1144037459110920220) (lf 4362543145) (lf 4362543145)) (node (lf 6510321749) (lf 7084369478396991160372) (lf 6510321749) (lf 6510321749)) (node (lf 2072827) (lf 1107970730551590934) (lf 2072827) (lf 2072827))) (node (node (lf 127005875314855) (lf 1135014320159031342) (lf 1153052358839484472) (lf 127005875314855)) (node (lf 12953575607) (lf 7084324435803647606824) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 8855446061760190873654) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 140750642249755) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 8560036922513145774088) (lf 13355835527)) (node (lf 61026049777679) (lf 1135030264486920288) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 8264925065921484406828) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 138004279394331) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5704425491) (lf 105557613084700) (lf 1153003977508569102) (lf 5704425491)) (node (lf 9002857884217955877012) (lf 918833285130780700) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 8264952088618760306734) (lf 135804250415315) (lf 135804250415315)) (node (lf 2007157) (lf 1130484879860072462) (lf 2007157) (lf 2007157))) (node (node (lf 1835166) (lf 1080971124227833896) (lf 1153056754604359702) (lf 1835166)) (node (lf 516123) (lf 774706002963824670) (lf 516123) (lf 516123)) (node (lf 6510338079) (lf 900818887158333492) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513900345000124) (lf 1130538757407031332) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7046766631) (lf 1144021519816441908) (lf 9076861042636729712710) (lf 7046766631)) (node (lf 12953559225) (lf 8264925063722461151272) (lf 12953559225) (lf 12953559225)) (node (lf 16443547845) (lf 9298077853035035983936) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 138004280311912) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1130537662727225452) (lf 1204363)) (node (lf 101716168319113) (lf 105564055699520) (lf 101716168319113) (lf 101716168319113)) (node (lf 918844288368394372) (lf 8855256902879259574312) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911047) (lf 1144024264971288648) (lf 16040911047) (lf 16040911047))) (node (node (lf 80396297311661228071944203) (lf 3244399) (lf 1071975467697684488) (lf 80396297311661228071944203)) (node (lf 368681) (lf 963857187447488540) (lf 368681) (lf 368681)) (node (lf 1958091) (lf 9297978762848117375020) (lf 1958091) (lf 1958091)) (node (lf 13503521126143666995246) (lf 1044920334828765192) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 84023517546408279781031942) (lf 138549404860444) (lf 8781325800401094754324) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 1008911876090232860) (lf 135802102669463) (lf 135802102669463)) (node (lf 15034163400) (lf 7527172397661583638574) (lf 15034163400) (lf 15034163400)) (node (lf 7986667575) (lf 1130485979774369812) (lf 7986667575) (lf 7986667575))) (node (node (lf 99517413531813) (lf 963864889196724268) (lf 8560118003799113007142) (lf 99517413531813)) (node (lf 1548349) (lf 7379562407478526738462) (lf 1548349) (lf 1548349)) (node (lf 23623114844) (lf 8855446060660679245876) (lf 23623114844) (lf 23623114844)) (node (lf 141304359002305) (lf 882806692436803640) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 9463472261) (lf 3293509) (lf 972855593964519432) (lf 9463472261)) (node (lf 15772016811) (lf 112161125466188) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 9371846801737359360040) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789159081) (lf 8265105227498765598796) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112159649513604) (lf 3441021) (lf 6789068428839538032652) (lf 112159649513604)) (node (lf 12282388627) (lf 1134999473395925020) (lf 12282388627) (lf 12282388627)) (node (lf 1974473) (lf 9371846803936382615596) (lf 1974473) (lf 1974473)) (node (lf 9372026984762366017710) (lf 698139315498287116) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 153933104447496) (lf 89620801552414) (lf 1098997066267262996) (lf 153933104447496)) (node (lf 3825655861) (lf 1144026463994478620) (lf 3825655861) (lf 3825655861)) (node (lf 1810587) (lf 1135002771931168814) (lf 1810587) (lf 1810587)) (node (lf 7986913385) (lf 738675561106538518) (lf 7986913385) (lf 7986913385))) (node (node (lf 30239724216359) (lf 864786796906020910) (lf 1153030368606601272) (lf 30239724216359)) (node (lf 16980091053) (lf 1080950779504394270) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 8265060179407863906358) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 891820483057057819) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543626759) (lf 3162451) (lf 1153003977105915912) (lf 1543626759)) (node (lf 1062944631225090188) (lf 138549404860500) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502109321) (lf 9298167911833444024360) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930667) (lf 1135039055815114836) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 122893) (lf 94562496643100) (lf 1044953870201847820) (lf 122893)) (node (lf 134702322573477) (lf 864786790262095900) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 8855446056262632734764) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952553) (lf 1130531059214909452) (lf 17248952553) (lf 17248952553))) (node (node (lf 1302559) (lf 810740302842593320) (lf 972878684648570902) (lf 1302559)) (node (lf 101717107974313) (lf 6420223629252828135454) (lf 101717107974313) (lf 101717107974313)) (node (lf 6241820749) (lf 8264961099116549947444) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 828752501791981604) (lf 2072701) (lf 2072701))) (node (node (lf 6715398561535624495238) (lf 864790095440904244) (lf 1108004268743245892) (lf 6715398561535624495238)) (node (lf 12819292335) (lf 7895981175048344272936) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 9372026953419035902006) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 138003206422598) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3514795) (lf 7305739390291907379208) (lf 1122313)) (node (lf 855780147877691534) (lf 1135039055815114819) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928551710789) (lf 7084360466799689891884) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091565) (lf 698136016694919176) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5704687637) (lf 112161125400604) (lf 972878684111699982) (lf 5704687637)) (node (lf 65424767508519) (lf 1080962874132037660) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 7379517380278345973806) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566549) (lf 1130494775464869902) (lf 8389566549) (lf 8389566549))) (node (node (lf 1835200) (lf 1144006675268616232) (lf 1153012775078117412) (lf 1835200)) (node (lf 1564861) (lf 6715398556030482104350) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 9371846808334429126708) (lf 15101321431) (lf 15101321431)) (node (lf 69826975227999) (lf 1130504672680280102) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3825541157) (lf 918834390481076278) (lf 140753059381352) (lf 3825541157)) (node (lf 565315) (lf 6715425583125804515368) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1080969471202066496) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 138004682965102) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597587) (lf 3440955) (lf 140754334629998) (lf 1597587)) (node (lf 828755251310133384) (lf 1135012670153392192) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1630279) (lf 7527136365566029725736) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 9371909869724328706120) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 9003074032256896827400) (lf 7453250302387237781643)) (node (lf 925741) (lf 1144001175226662940) (lf 925741) (lf 925741)) (node (lf 1630351) (lf 864785692092792876) (lf 1630351) (lf 1630351)) (node (lf 140203907735783) (lf 1071941932593037320) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118208171532423) (lf 139646432993308) (lf 9002758786880050085908) (lf 118208171532423)) (node (lf 105015642742935) (lf 918844280247222300) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007709) (lf 8855337970971087274030) (lf 1007709) (lf 1007709)) (node (lf 140204310421687) (lf 828747553519894548) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125906229469349) (lf 1080958476085461027) (lf 972886382303821862) (lf 125906229469349)) (node (lf 8389140541) (lf 7527172388865490616350) (lf 8389140541) (lf 8389140541)) (node (lf 15101305049) (lf 9372026952319524274228) (lf 15101305049) (lf 15101305049)) (node (lf 141304224686305) (lf 1044936279022436408) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 1152999579059339272) (lf 10000375941)) (node (lf 3020201997) (lf 1008918477656555596) (lf 3020201997) (lf 3020201997)) (node (lf 1477237857281687560) (lf 8855355982071061905448) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1049465172316979368) (lf 8855446073854818779212) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112161729912964) (lf 3359103) (lf 1153002877862707212) (lf 112161729912964)) (node (lf 1482805) (lf 819749693805658140) (lf 1482805) (lf 1482805)) (node (lf 16175079629) (lf 8855355984270085161004) (lf 16175079629) (lf 16175079629)) (node (lf 7584211049) (lf 738675560435449868) (lf 7584211049) (lf 7584211049))) (node (node (lf 237595) (lf 1080953531370700830) (lf 1153049057888632852) (lf 237595)) (node (lf 3825655849) (lf 138546787287068) (lf 3825655849) (lf 3825655849)) (node (lf 1826971) (lf 9298122879135705120814) (lf 1826971) (lf 1826971)) (node (lf 206716105818216) (lf 1130511268676403222) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 88859811120685952419553314) (lf 95668451049518) (lf 1098997068683182136) (lf 88859811120685952419553314)) (node (lf 4362592287) (lf 9298122870339612098590) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 1008906378532257846) (lf 1990891) (lf 1990891)) (node (lf 3416479) (lf 138003206406212) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 972867688592605192) (lf 4764917767)) (node (lf 1433647) (lf 139646433132611) (lf 1433647) (lf 1433647)) (node (lf 15638012041) (lf 9372080988917983051816) (lf 15638012041) (lf 15638012041)) (node (lf 62129722466349) (lf 9371954913417183887446) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10134659219) (lf 107214061027356) (lf 140751985016844) (lf 10134659219)) (node (lf 134702591025317) (lf 963865983540641820) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308434414017740820) (lf 9372026947921477763116) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986896979) (lf 1130534357749841932) (lf 7986896979) (lf 7986896979))) (node (node (lf 86441664369572064459407374) (lf 900812289282998307) (lf 972886381230080022) (lf 86441664369572064459407374)) (node (lf 101717040857256) (lf 7527028273677414498334) (lf 101717040857256) (lf 101717040857256)) (node (lf 6241755165) (lf 7379562419573154644020) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675216444) (lf 138003206144036) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8486322024707295297670) (lf 1008905283517022260) (lf 1153051260133146692) (lf 8486322024707295297670)) (node (lf 17114325167) (lf 9371720700947792756776) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 8265042170506912530496) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 1071965573368102982) (lf 3391773) (lf 3391773)))) (node (node (node (lf 598025) (lf 3228003) (lf 9076626821371245559816) (lf 598025)) (node (lf 1071961176664227982) (lf 1144046259834699888) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12249052438445024641036) (lf 7896017206044386557996) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 130307497500845) (lf 1130485978969063432) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10000416900) (lf 5637693468) (lf 1153029266276384782) (lf 10000416900)) (node (lf 34638307581975) (lf 900819985864507420) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116164759) (lf 8264961095818015064110) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664576181) (lf 1130512367651176462) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 417827) (lf 810742501865848876) (lf 1153022670682914852) (lf 417827)) (node (lf 2056381) (lf 8264925058224903012382) (lf 2056381) (lf 2056381)) (node (lf 1827031) (lf 8855355988668131672116) (lf 1827031) (lf 1827031)) (node (lf 14093884496544902398014) (lf 1130512369261789222) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57728185999397) (lf 963877534855512118) (lf 1108016364713328750) (lf 57728185999397)) (node (lf 1614019) (lf 810740297540993064) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 9298122889031309770816) (lf 7047274535) (lf 7047274535)) (node (lf 3227943) (lf 17181638779) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 1204357) (lf 3375413) (lf 1130537662458789992) (lf 1204357)) (node (lf 57728185999369) (lf 1135007172595253302) (lf 9076870070726705397868) (lf 57728185999369)) (node (lf 46734412161093) (lf 9371756729744811786280) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 9372081002112122585152) (lf 7986798631) (lf 7986798631))) (node (node (lf 92368171745412) (lf 3228009) (lf 8707754990291166740488) (lf 92368171745412)) (node (lf 7583686701) (lf 774706000279355420) (lf 7583686701) (lf 7583686701)) (node (lf 13758931085) (lf 7084369473998944649260) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007368015970476) (lf 1130504670667014152) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1237015) (lf 123151745048604) (lf 1108004265119367182) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 1080963973643681820) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076770979996205891734) (lf 7527136368864564609070) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134706416615604) (lf 1062934733740933134) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1351717) (lf 878307491996762156) (lf 1071975469576732708) (lf 1351717)) (node (lf 1466539) (lf 8855247890182446678046) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 1080962874132299828) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106334) (lf 1062940781927301158) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 972854494452875272) (lf 4630585349)) (node (lf 1044936279962452104) (lf 109964249694280) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12027736550504384708614) (lf 9298023796645367906344) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047028777) (lf 9372026963314640552008) (lf 7047028777) (lf 7047028777))) (node (node (lf 3020136461) (lf 3449251) (lf 1153055654153191432) (lf 3020136461)) (node (lf 11216124835161132335144) (lf 864783491727163420) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 14966907023) (lf 9371810775139363586092) (lf 14966907023) (lf 14966907023)) (node (lf 16175194287) (lf 1130538755527983112) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870385950048390) (lf 783715955963707422) (lf 8781478922788425629716) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 1135017065582231580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 8265060175009817395246) (lf 680011) (lf 680011)) (node (lf 135805189939383) (lf 1044920335634071572) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 125906229436549) (lf 1144008874291871788) (lf 1153051258119880742) (lf 125906229436549)) (node (lf 8389107757) (lf 9371846796239801221150) (lf 8389107757) (lf 8389107757)) (node (lf 2105569) (lf 900819986669961270) (lf 2105569) (lf 2105569)) (node (lf 1157564759124345024) (lf 1130537659237564472) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 7305577260705321746440) (lf 13221798021)) (node (lf 95119232770189) (lf 1144026468625399884) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012103) (lf 1134999473396285480) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 9372081008709192351820) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222795) (lf 3539327) (lf 972868788372684812) (lf 11745222795)) (node (lf 93089501971846011145191444) (lf 963864884028997660) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7718215763) (lf 1080958476085788716) (lf 7718215763) (lf 7718215763)) (node (lf 16175194349) (lf 1130504670935449612) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269907) (lf 1135014319085289502) (lf 9076536757075279380502) (lf 1269907)) (node (lf 3825639465) (lf 1144031961552699420) (lf 3825639465) (lf 3825639465)) (node (lf 1663131) (lf 9298239972726016966702) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 1130533258909286422) (lf 2056315) (lf 2056315))) (node (node (lf 96218610196615) (lf 1080959575597277230) (lf 9076861034940148318264) (lf 96218610196615)) (node (lf 4228243487) (lf 6420241649148895789096) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 8855401025763917086774) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3383707) (lf 1130534361507938372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 3473755) (lf 6789149491433807593480) (lf 13355786375)) (node (lf 7449468943) (lf 1080987066810892384) (lf 7449468943) (lf 7449468943)) (node (lf 12175328511995280900106) (lf 7527055302971760164908) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057873069) (lf 9372026976508780085344) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7748434236364146507923) (lf 100060054863900) (lf 6789068429939049660430) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 819754091852234780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672278) (lf 7527082325669036064814) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880243) (lf 140746884603916) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140077751713934) (lf 1008898686447255592) (lf 9076861016248450646038) (lf 8191210140077751713934)) (node (lf 499739) (lf 9371702681051725103134) (lf 499739) (lf 499739)) (node (lf 138553499295948) (lf 9298023803242437673012) (lf 138553499295948) (lf 138553499295948)) (node (lf 141304224653533) (lf 1071946881670430756) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 57727112241189) (lf 1135006073083625524) (lf 1108004268877463622) (lf 57727112241189)) (node (lf 12953575609) (lf 7527055300772736909352) (lf 12953575609) (lf 12953575609)) (node (lf 16443613413) (lf 7896125303430559924288) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 140750776918086) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 140754334580840) (lf 1204359)) (node (lf 101716168335497) (lf 900825483422752832) (lf 1153055660998295662) (lf 101716168335497)) (node (lf 125907840344261) (lf 819747496795750440) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 9371864833728054919240) (lf 15638257863) (lf 15638257863))) (node (node (lf 109962438189190) (lf 3342701) (lf 1153030365385375752) (lf 109962438189190)) (node (lf 7583834159) (lf 900806791724777500) (lf 7583834159) (lf 7583834159)) (node (lf 130306960629901) (lf 7896026213243641315372) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574767) (lf 1130512367248523272) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3691175943) (lf 131952334995484) (lf 1153052356020912142) (lf 3691175943)) (node (lf 135802505339063) (lf 918839882200645660) (lf 135802505339063) (lf 135802505339063)) (node (lf 15034163414) (lf 8855301942174068244526) (lf 15034163414) (lf 15034163414)) (node (lf 8523800691) (lf 1130538755930636302) (lf 8523800691) (lf 8523800691))) (node (node (lf 88255274378863047984037892) (lf 918841537910636588) (lf 1153051257985663012) (lf 88255274378863047984037892)) (node (lf 2056363) (lf 819741999237611550) (lf 2056363) (lf 2056363)) (node (lf 193520556818524) (lf 8855401024664405458996) (lf 193520556818524) (lf 193520556818524)) (node (lf 9408965512754617893054) (lf 1130537658029604902) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 6051171642093026263048) (lf 2483200005)) (node (lf 11611234443) (lf 1144024264971190339) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 8265042157312772997160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608430249) (lf 1080976068271833164) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112711552835723) (lf 3375485) (lf 1152999579327774732) (lf 112711552835723)) (node (lf 12282405043) (lf 963862685005709340) (lf 12282405043) (lf 12282405043)) (node (lf 1843405) (lf 8265042159511796252716) (lf 1843405) (lf 1843405)) (node (lf 140203773452463) (lf 698136016963354636) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825393673) (lf 900806791725080606) (lf 1153030366190682132) (lf 3825393673)) (node (lf 1515577) (lf 1008918473160097820) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 963865983540953134) (lf 1810643) (lf 1810643)) (node (lf 1112522164304265398) (lf 1107970730417373204) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8412526037914533249156) (lf 878300895061114926) (lf 8560172056890246201400) (lf 8412526037914533249156)) (node (lf 16980123837) (lf 9298077834343338311710) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 9298059833138968330294) (lf 1990885) (lf 1990885)) (node (lf 1157563658807279808) (lf 140749837656120) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1543577607) (lf 3457357) (lf 1153002877594271752) (lf 1543577607)) (node (lf 130303739076749) (lf 123151745450051) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 9298122875837170237480) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 1080987063388209236) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745353871) (lf 92369915805724) (lf 1153022669072302092) (lf 11745353871)) (node (lf 101716973740197) (lf 1144008871808172060) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309182611) (lf 8855401020266358947884) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347177) (lf 118757658820620) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10478164998020038606868) (lf 878296496611885096) (lf 972868789043773462) (lf 10478164998020038606868)) (node (lf 532537) (lf 1135039055815114780) (lf 532537) (lf 532537)) (node (lf 6510321741) (lf 7527091336166825705524) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 1130538756467507222) (lf 2089211) (lf 2089211))) (node (node (lf 127004935774343) (lf 1144009973803499566) (lf 972886384317087812) (lf 127004935774343)) (node (lf 12953575599) (lf 7379472340983537303592) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 9298167919530025418806) (lf 7047258181) (lf 7047258181)) (node (lf 3162391) (lf 140750642962500) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 9002758780282980319240) (lf 11208417415)) (node (lf 96218744414351) (lf 1144037461594194016) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925323) (lf 8855220876281263800364) (lf 1925323) (lf 1925323)) (node (lf 139104396091621) (lf 630578716434595848) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 29139004465171) (lf 107215269134364) (lf 1153011674090078222) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 98961684070428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 8855247898978539700270) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566579) (lf 1130485979371716622) (lf 8389566579) (lf 8389566579))) (node (node (lf 15033958558) (lf 1134999473395925027) (lf 6789149506826970382372) (lf 15033958558)) (node (lf 1007679) (lf 7895981169550786134046) (lf 1007679) (lf 1007679)) (node (lf 8523604055) (lf 7896107282434980642868) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513899808129212) (lf 140748495478820) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31338833174537) (lf 864791194952532022) (lf 1153051260267364422) (lf 31338833174537)) (node (lf 17248559293) (lf 8855220874082240544808) (lf 17248559293) (lf 17248559293)) (node (lf 16443547813) (lf 9371864829330008408128) (lf 16443547813) (lf 16443547813)) (node (lf 3178789) (lf 129756868862060) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3522871) (lf 1130537662861443182) (lf 1335435)) (node (lf 128105521160357) (lf 105558753960000) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412634141899923931268) (lf 9297978760649094119464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 8265105225299742343240) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3309935) (lf 1108004264716713992) (lf 9597722763)) (node (lf 7583670313) (lf 1008893184392282140) (lf 7583670313) (lf 7583670313)) (node (lf 1663119) (lf 9371765739143089799212) (lf 1663119) (lf 1663119)) (node (lf 140203907735787) (lf 1130531058946473992) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 100615985488019) (lf 138546787147804) (lf 9002686729286012026900) (lf 100615985488019)) (node (lf 100617327796375) (lf 1080969471201902620) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 900815588623450158) (lf 778333) (lf 778333)) (node (lf 69826975260759) (lf 738671711003901972) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 95119098552453) (lf 963877534184423468) (lf 9076626837863919976486) (lf 95119098552453)) (node (lf 4362575925) (lf 7527136360068471586846) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 9298167918430513791028) (lf 1843423) (lf 1843423)) (node (lf 141304358904033) (lf 1130511270958104632) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 10000343173) (lf 3342661) (lf 8707502788712033533960) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 112155823800387) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 918826688598081576) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 8855401037858544992332) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918828891447050372) (lf 3473789) (lf 972858892767887372) (lf 918828891447050372)) (node (lf 16308953267) (lf 1144006672784883740) (lf 16308953267) (lf 16308953267)) (node (lf 1974497) (lf 918828887621337132) (lf 1974497) (lf 1974497)) (node (lf 1974385) (lf 666609718919331852) (lf 1974385) (lf 1974385))) (node (node (lf 153935386165268) (lf 107212987596830) (lf 1108004265522020372) (lf 153935386165268)) (node (lf 35737953558569) (lf 117653516222492) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827027) (lf 1144009971320127534) (lf 1827027) (lf 1827027)) (node (lf 7986913337) (lf 1130494776001740822) (lf 7986913337) (lf 7986913337))) (node (node (lf 30239724199943) (lf 878307492130979886) (lf 1044953873154637880) (lf 30239724199943)) (node (lf 1564735) (lf 1134993975838146590) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 8855355989767643299894) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 891820488761327684) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 6125057697579801018376) (lf 2617368583)) (node (lf 1062952877763674252) (lf 138546787287107) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595131529) (lf 9371954888128416448552) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478765) (lf 1144046255204073556) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 122889) (lf 107213926793244) (lf 1062968268711362572) (lf 122889)) (node (lf 134702322573461) (lf 900815587817930780) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544308438262509879364) (lf 9298167914032467279916) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153054011731837160) (lf 1062934733606715404) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10551816850382935736334) (lf 819747502097350696) (lf 8560117995003019984918) (lf 10551816850382935736334)) (node (lf 106115288719529) (lf 6641584558137745408030) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369941) (lf 8855256909476329340980) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366109) (lf 882795697320525860) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8486322024707362447522) (lf 98966985932852) (lf 140751985475652) (lf 8486322024707362447522)) (node (lf 12819292319) (lf 8264916056523206393896) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 9372080996614564446262) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 1044943975603830854) (lf 3490073) (lf 3490073)))) (node (node (node (lf 73735) (lf 3539297) (lf 972878683709046792) (lf 73735)) (node (lf 1071961176664260774) (lf 1135039060579942512) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 42336231399437) (lf 7379508371979579588652) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057627309) (lf 1130481580922486792) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 29139004465157) (lf 112155286855708) (lf 9076626824669780443150) (lf 29139004465157)) (node (lf 65424767508503) (lf 1135006070465789980) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 7527091332868290822190) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 1130504671069667342) (lf 8389566517) (lf 8389566517))) (node (node (lf 303139) (lf 1144021519011135528) (lf 972878685588095012) (lf 303139)) (node (lf 1548467) (lf 7379481342685233922078) (lf 1548467) (lf 1548467)) (node (lf 1843423) (lf 918833285667848244) (lf 1843423) (lf 1843423)) (node (lf 69826975227967) (lf 882796796832153638) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 2751766537) (lf 918841538581725238) (lf 1099008065946943596) (lf 2751766537)) (node (lf 581699) (lf 7084360464600666636328) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 1135012667535818816) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 138005085618292) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 1130538762775740532) (lf 7158066364012550996100)) (node (lf 1044936279962468516) (lf 1135014321366990912) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 56630687899719) (lf 864783493069537320) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 8855446071655795523656) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3252619) (lf 9076861008551869251592) (lf 1155085)) (node (lf 532521) (lf 774711497837576220) (lf 532521) (lf 532521)) (node (lf 1958111) (lf 7896071249239915102252) (lf 1958111) (lf 1958111)) (node (lf 16175194343) (lf 1130534357481406472) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782210711) (lf 139651063988252) (lf 1153012774004375572) (lf 118209782210711)) (node (lf 135802505322663) (lf 109956800512028) (lf 135802505322663) (lf 135802505322663)) (node (lf 761883) (lf 9298059828740921819182) (lf 761883) (lf 761883)) (node (lf 135805995245751) (lf 882790749048438804) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125905424130181) (lf 1080958479508570156) (lf 1071975469710950438) (lf 125905424130181)) (node (lf 4094074925) (lf 900806792530427934) (lf 4094074925) (lf 4094074925)) (node (lf 1843421) (lf 9372080995515052818484) (lf 1843421) (lf 1843421)) (node (lf 141304224686273) (lf 1130531062167699512) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 5534689829625983565832) (lf 11074117765)) (node (lf 7315234853) (lf 1008918479804039244) (lf 7315234853) (lf 7315234853)) (node (lf 1477237857281671176) (lf 9298077839840896450600) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1080992019110232232) (lf 9298167931624653324364) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1171471) (lf 3383707) (lf 972859992279531532) (lf 1171471)) (node (lf 31339638464533) (lf 864785690750451740) (lf 31339638464533) (lf 31339638464533)) (node (lf 16175079625) (lf 9298077842039919706156) (lf 16175079625) (lf 16175079625)) (node (lf 7584194665) (lf 1130493675819008012) (lf 7584194665) (lf 7584194665))) (node (node (lf 253979) (lf 1080950779504255006) (lf 9076861015148939018260) (lf 253979)) (node (lf 3825655849) (lf 139646433132572) (lf 3825655849) (lf 3825655849)) (node (lf 1728715) (lf 9371909855430677545006) (lf 1728715) (lf 1728715)) (node (lf 206716105818168) (lf 1130512368188047382) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 88859811084653856798556166) (lf 107214061338670) (lf 1108004267937939512) (lf 88859811084653856798556166)) (node (lf 8523358271) (lf 8855446048566051340318) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 1080963973643927606) (lf 1925315) (lf 1925315)) (node (lf 3449251) (lf 1044942876092203076) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 8560027915313891016712) (lf 4765048839)) (node (lf 3154468903) (lf 139651063988308) (lf 3154468903) (lf 3154468903)) (node (lf 128107668906121) (lf 6641611587432091074604) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 9298239994716249522262) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 98966985670684) (lf 9076861010750892507148) (lf 12013707411)) (node (lf 134702591025301) (lf 1008901980485435420) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509764628) (lf 9372080991117006307372) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577896691) (lf 1098963530625744908) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546511) (lf 900827139132686376) (lf 1153030366324899862) (lf 10671546511)) (node (lf 105565532897448) (lf 756691604454309918) (lf 105565532897448) (lf 105565532897448)) (node (lf 8389369885) (lf 7527136372163099492404) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050138345532) (lf 1044925283906158628) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1384489) (lf 1008905279020490804) (lf 1153052359644790852) (lf 1384489)) (node (lf 17114325151) (lf 6641611585233067819048) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 8855337980866691924032) (lf 15906709733) (lf 15906709733)) (node (lf 3440925) (lf 1130534361642156102) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4899282953) (lf 3309923) (lf 1153022668803866632) (lf 4899282953)) (node (lf 8781505959233624260750) (lf 1144052854756982908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124496039062568972) (lf 8264952087519248678956) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104127393965) (lf 738675560167014408) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12080816274) (lf 13086916636) (lf 972886380693209102) (lf 12080816274)) (node (lf 65424633159703) (lf 918834384642424860) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 8855256906177794457646) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 118757658837006) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1351843) (lf 810742495423397932) (lf 972886382169604132) (lf 1351843)) (node (lf 1564851) (lf 7379508364282998194206) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 9298077846437966217268) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544365527102) (lf 118758397141030) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57727112224777) (lf 1008906383028650038) (lf 140753462034542) (lf 57727112224777)) (node (lf 1630403) (lf 7896017203845363302440) (lf 1630403) (lf 1630403)) (node (lf 7986864231) (lf 8855446067257749012544) (lf 7986864231) (lf 7986864231)) (node (lf 3309863) (lf 17181925592) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p39591 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180434a53838c02108a9c0c03d016914262848800a6ff014c211537d8dc60e4a18fc5830f1d0c6618c831f07254dee456887b0b51076e0c081daa6f320ec98753138c0e4c4a9bbc31303b54dd61fa802708154d469a88763045a4914343534da69a1a029b9c6df0ec61c029b8c7dd0fd14dbe11a8392a6db05e430481c0a58f1844963536b85e213843975369907a4d6c0df5367904620fc9875365807a4b929b1c5a50a294d8693d883aa6bf000c9aec00f01f94d6e43487fea6b3184c3c1932326af16f435a44f389e613bc2a4535588464bd4441535384ca06fa9a8c763269f1a0c9a6c5bd0e011426411883f0845141e28385370a1111562f68454a4530ff4914534b807a4c629a4c2ff0e154d1e30284e308494d16031808c86571864033842e86530ca41bf832aa687178431e52e982ee4ba2385c1790e154d0601c806701194cfe27b842ea517001c0018120a4f3000c091470b8bfa016c0e042ef8436117c04742eb85de0ddc17547058afa10a4280468b80e649e2094c3dd25150496094800f02491a1e38585af0e0916b634585ad0d0d37de37b86f91bed4cf62f881b0a677025c05953398dbe17b43815337861e0c341c9533587aa0c8a999c0dd02454cc60558b2e907322ac41c8422831f05dc0158243031d4cbe36f9322a65b0374080532b812e0342994c097016d45b6088916ca64f025c00f47318e9e1d343d4472d8e5a16dc398528f8302077630d81dc918f0f3c9474821918e0dcc4178820a64b0c144618815914e2052991c6130f061caa990c3fd0be2106a98fc25304b608bc05a531d8e561ca41908502a6370c542815319812e02d298bc14901694c560c1822f003d4c4e17a81c0a62300442e3530f8c12108e1fb8422a61b0fdc02f8424a617014402f908aa6130abc1c953078302185c2e35305841e185c03281d8910f221c402c89f10094c0e31481bf0ff2220a980c22d04e94bfe45a8859914e216222ac3fd08aa00ec20c52fd8b8e1d443728548a5f7182c31c52f986820d3c6d047bd8f7a21b42c748a5916a1cfc3dfc7bf11494bde2a8875a88130fd4204442187ee108297ac8ab10714bce17a8c0aa5e305dc0c752ef80c60222976c21f044e071c044475b8e921d6a975c7510dc21522974c2bf0ba200bc0c852e7845a026c06852e581ba03f205ec58707be1e3205cc0b9000a02f2971c74f0afe1c943c552e1827e0f0c0858158a5bf1d2c3888778a5bb0e9c32f875e8edf21cc43a882a8a371d3c1e985790f361e2c30983af0ac61dbc3238104890715e496e447f88fe146c24152dd8e9e1e6c96dc3d30f194b66273885f0fd54b5e2b2876e820b1d343b6876f0dbe179c2e340ff81fe001c082409182fe00e42f782dd042a06ba047c0910006023a96ac04508291ed6266849d0a051ece00087b50f654b4e2c8877f25a3486c43552cf90de1f5645387d4a59b0f743c752cb8bc6104a964c5e5041a18ea963c181062208440ed52c58ba2063a3fbc3ff0fed4b0e27a842ea5830c8495452bf856e0e4a95ec2af06494aee0af80d1002a048a3c7c74f0f1d4ad61fe92b4a5730ff40bf8047003d4ade2dc85ab256b106c2568418a56708b412848919156224224cc49309324ac627d85489e133c2c7848548a55f1fc444252ad8be2011c20b483590d220d2955c15f0242005406847f1915a1fc2954c6df0e5d1fde27b8445085d1eee3dd87f6813b052404e52a7815202ac56552a5832e007a951c49d25451f9e346827a8f8f1f9c3e3886b0b214a8e24d827aa5431d3c0ee86170c361e3a94fc61b03b54a760c081dca537038c0905299845a4a5e3599295819e09ea949c3930dce1cba948c0cf251f08b413d528da4ea1642945c74f0b061acc3c65289830218740ee52878f221e647005285a50a1e6c3cb8deaa50b38f43cc8de8a5074a0c3c987971c854a0e71e87911c7d222e44f888aa50305a45d6480f901e399433b8cd6901f19cc33f8cd48f8b1f14407527f8ac60ecc93ec74d0edd49ee4568832a4f318740ed485d917e217293bc7dd10d949d6911886c90c321d4430485f8f7e217a939c83510d21fd2938c565092149be1d69252a4db202c45387de8f131d3c3c4526b906622b4442526985223412933c6f707461d72932c80b114e22d245ec8bd117e201a931c22d04ed49863068636a4bf08b433e819904a519062d5872a8c7f18fc2d58640a4bb1f0c45c525b813e194c929489b8c261caa3e0c7c1113548ee1d2923aa4b3486c457524b8742492a92bc32d070e09fa92ac183030a0e4a929c22d04ad494615282991961493e3a683b50cfe1dc2915c749245549363e388110609492e3a4855f0dee1d72924d23107c9491e41387dd91661f72922c19524870ec4128480991662022920c4010806152291fc4c509b548f626284e6a477157c32d875ea4730abc91a5237873a0e6c59348b1916222cc3e95235845a0ec41c95233827a157c0a75231a446209a917c4c30a9148b63e3885d09cd48ae2af875ca45317b420c48798fde1fe645587f8905b1f1441647b18f6221e42d4522780ea0892912c19b0445488e45988b0a443209490fc8bf0fcd487646287ed90ea1fb290dc8bf117948661d88252a42f22f445f88248f871f0c3f15215827a154c1cd814e8b2b04fc2b683bd02b1164e2ca85170b25484e328838d0a91) (ReplayFast.packedGroup 6 0x511e2708426a88b016c17981c0a88701949d054418bde06baa1fc3b124a550f62f281aca8771fc44428628a873017c3049352a86f01849ca53e78c164f9aa1ac039011150ce01c8254a86317749789273081550be2f881aea85b116c047542b8afa1402a14c039010d47b624e91eca84f17f40f981bea84b182402f826525bd508e13994218c2e4a72962c27325894b0630d92c0a83f0f341f9541d8b1e2074436541b891a106aa0cc2af05c9505e30d81d8a82b08d42e3541384ce1a52a08c5b50d01503e2c28166a81b16240b7540b8c16177c3618638a73317849cc540987b20e4aa03c58902d950160318086a807158c3b454018bd2106a9c9c05b27254ffe36f93c0a7fb4bd498753fb8bb2102a9adc1c126b610929fcc11108494fde2c283d702cd4fd613181bea7e700ec2f18416a7e30abc17353ef843e023a9f6c60d0c794fae0868426a7d300ec0338088a7cf1b2431b53e584264f8e032808aa5bb4b748bc81ed22dd4d869b08424a7c3161c0b3446d88da02729efcf591eb6152292bc3d524ad4ed61c3832ca75b4e2c2e78031110a49ec20553a380ae098c2fe81bea717173c3145369a61e4d469ad936ca68f177c31b532180b24c0a96fd2df261d4c762f48416a6074c3c304826325bf20fc40081bea5bb080c0f49172a58b185c0ec52bb8c3a10ba955c5e726a14a862a9858e81cb490407252878c364c72933c5fd260548ee2e593b4a42718049b448bf808e4c82459c069255522ae03492ba914f0604950489d8ea6484a440c3fd27bd0c86037832090ff1aec9d6487d80be4e2a43ac3f7268d21ce02f93a290d305dc96248678e924b7228dc51b090521962b792de90c71e5c943414f827a053a0abc13f02ad056e09f815a8ec31d243b0418d82ee06320c9c177032506460bb819082a304f40a84153827a054a0a5c13d0295053609e814c881b0fd4206415d827e05720acc13f02b1070e0bc81c2837705e40dd442587ee10920dfc179037d06f60bc81bc8ef71d2c3bd47818e961e023bec74b0ef91de63a5877890ab1d2491d482f8e92499a3aec7490eb9109e1fb84268ebf1d243af477f8e961dfa40bc82f102d1f9641787e48fb320bc3ec47cd905e1f3204ac8750129214643a8872904721d442847d790ea1f5a3dcc8230f71206e434881a800321a4000483d90d220f2427c89d109d211644e88448f9722743e54843914e210a405c8a710152076459881c8f6f22cc3db484b9166212a40fc8bf103d204645f8810899322ac26444679156119a2d4c8810b51212643f85a8908f21f42d4452b90ce14aa40fc8630a552076432852a899321542644467908e119a40dc84908cd0dce40f83728f9320741b947b790360dca04ac7c9012900063db80008f731ee4000534f8ec6179c9a7538380b24e0a9b6c05f26d94cf60bf933ca60b0604982418f8bae063a987c05f261d4b5e3a692d6a5d307f497452d587fa4b5296dc74f25b54b2e1fe92ca8fef01c43fb52c98c224b22073c14701cd1bae3a886ea846f060c11b47878e9e1e1a3c5c74f0f151e363a7878c83b306040ec41d78302075a0d8c17f036106be0bf81ae835705fc0d541ad82fe06b20eac18103a910561fe841488370ff420d46518ea619423b6c74d0ed91dae3a6876a8ed31d343b4442f87fe10ba15dc1850575134620184d0835305fc0d44167828a059a3b8c74d0ee148ae1d4922a882f0ff420b441387fa104a94fc06f253d4b362c192cc915b186445652c780de4b1a971c3d925c502f63a780bca51301cc94452ad87fa4ab2927c565249d4f7e2438416a7bb0e1c1c08324a7b7007c2dc81d884b70b5c1c9425584aa0de412d530383da4c0a195c44d07fe13d419553d98c8e1a029c4c5e9271148e61ea92388fc71f8c1b98875103d0c8606e8320a7af138428753d580ca083c9bb4801904620029dac20327694e4e0f8939286430c8409353d3806e4bba9e8c06101114f0630993c0a60705e413286bd260514262fd8508a79f049c0038086a79b184c32385c6a53f0604190929ea7974d5431453c98a7e142a9e3c1810626186c0eb537783024dda9e2c86d10af22cc42b40e5a5d6152407284d0a78705e413681be88170fd420541c182f207029c9c1790bfa4e4a9b4c179270609b49b453c18f061ca20eec06f03020c840ee53738bce4dca9dfc5fb08454ef6063801ea6a705e49a9436187e20d8204cc0990a914eee2e785f727731af431447bd8f7a215a9dbc5fb26a94dde30d9376a59b1acc96653b58d7e18a2225c0710895129e2538548915b0ffc03884ff085d21ee34a85a9112622b443d53b38e3e171a969c56b25a54ec61e68326a75f055444fc3e102d5225644f8894a75b09042ea8479271d4eae34a88999002208c44c53a982be048a40cc8bf10320dca9d3c3b105d94e9636f8728a7470bcc9b6468b83021a2a9d0c03701114d9e02f936726254e7e1d68250a73b086c047441987fa10629cdc037010d4e663068638a6f314fc29c8500906720cc456805f26f14e5e01a8086a72b00d404447cf91561f3a9c9c2f303814e4629f8500a7130ff40209388a62705e4989538f8c8a198a99fc6e70e55112e30783ff08964cfa9c6c5b90b76007a9c5c3f705fe4d1c9b6935ba6b620f29c4c48d082d4e1e2be8548a6cf4d9c40052c387fe183422592c2a70b)) (q (ReplayFast.packedGroup 6 0x56164c795838152235aac0c1471d7a06b4104820b1d8a39c409880fd1d6926261bd838d04ae3b5c0a381491db655fc0c08989003e077c0fc85b1035a3af2abfcedb1dae172c1bd838d04ae051c1c181491d8209dc1329579047e3af40bf92b9003e3b241ff8ecb2afb017c2199266aaf3051c0a4897b12f2007a4c4c5f70b961adc0a381490302007c1fe83ff1d923b2c219862911064bd4abc89892af708fc75e55798302051c0a4957903be08147388039003e16c40d655798292051c95c8ec90bee0604abb801f07fe16c476581ad0866082c9bf8e70aaef05240a392b91d9200e40218e711d6a10e49d684d51dbe17bc0988ec5041206aaabac49d1d9526261ff8ecb086612d44c441ab85ba06aaab9c0ad02a155c620183ff0a0555be0c1818104e955b62a994acaad7046408e801eaad315ac3a5813d0aa62072ab3c5150a0d5596119827aaac719bc33285c6aac31bf437f85c6aabf15aca4a92d10b1d55762db85ab0e0d556e3398490aab3154caa75495878a5252aabc5532a9e555693b85908f9b1f3443b55538f8e056aaa8d21b243e0f2ca94815b0d1a02fc25553c98afa4f24255554f874a029c0a8554d838a09e2a86c55b116e5432aa5c6b304f109f62bf878a84f309f41c08278aa93187c11348678a9e4a344335547838a0ca2aa2c7972a7b1a94a9e5543838a55069ee8276aa7f1c4491e553d87ba1e32a9dc6f70df2384aa90c5632a4154e61e78276aa6f186c0eb55358aa220baa99c6fb059554c626680e6aa5f0ebc93e552d80d60752a81d503116954ae3479529879615cc3bf54e1866a5382a93c57f25b55496238809caa4717ac0d654c581d25312a32c7a10eda49f42f394650d0954863d0927ca6af16dc9ab551f8ab61d7a410c74b0e260aac410877caa3b071c0e8835caa37229491555198e7e527c3be415d8f0248740ae47e7817e1f9aa8bc58325b554562f581aaaa2720543e455118d1e1deaa87c54d0b1552562b59494aa1b197c2ad8760aa17156c43342c986e208ec16455098df64992a83c1c7003d541637a873eaa07216426d5501820e139aa7fc1d1266953f60008848a9f719c433385c6a9a715bca6954f9877e1df2a7bc8bb294553d61d186fb0eb953ce43084e6a9af158c1da85790f260f6493e878b0f1a19aca6b54bb876a52eaa78c19505c953be3088636a9db1a3c3bf54eb832a0872a74c2af05d1216e3e2885aa9cf072c19154e58ae6525aa46c5570e7e52343ae54e38ac61db2411c82308f553861559265874649943ae54df878615c4089871502ba0c14a6ec8150fd552ee2b194baa9b7185c0eb54d98d4a0f7413b806b04f5535e3098104a9ab1f9442d54bb8f3a52eaa69c7110ef9534612885eb035d533e1d4855f0ca61d7aa66c1952992532e3b18252a993065417354c7905e2baaa62c6ed05d1530e07482eaa98301ac00f54bf8dea1bdc6b654bd84be0c0aa5dc67524f952e61e483cb16ed52de1e5877d296b48740ad54b3a5d61c1aa58c09f0ca6095aa57c8af020e4932a56c0f1029d499693282caa9570e1c12954a98702094aa53c5570dea1d72a52c5230901528e37a922aa9431cfca4fc7bf1185527620391d4a9371c643be549982220c12a4bc3c5292b1c4c3be549385562062a44d48908f9524607c8152a91f06cc13b548d8f7e22d2a45d4830265522642787e090c321844624823904622e2a43c5ef0355521637a91f6916f22dc4278480a9071f743e954818bd251fe128947d84621a0298ec045263951ee02181a8a29b041c3868326a0a7071413a50518bca06aa027c04f20a6017c02e9050a0a7013c834805b20a5013e027805100a64532a3cc5dd005551de01c81aca8eb07d401554738bc251baa38c03d0205508e30481bea1bf01aca11509fa13e128c86f546f8c161b2431c546d8af21e2aa35c6cb0c754fee26a93faa6b71384178935aa8d317c42288880a58b01ac9625467900e0b2aa32c5bd0e0d51660219458a8c70e4ca30c6e3057551760ec923903b54836037831103b5442e0208414a13f4834885909ea8a3174401553b98c9a08da903c5d10bee1af4a1d802aa40b037416d8100a3b717c48ed51ed80a24d4a89fc4f708864aea86fd20d213e44fc06c90de883317c420c51db88a21066023841889e3124c275c4f109d6152289fd45d240a483484f913f086210e48ed804128a144fe906909f221644fc8f651f98882220289fd20d213e014c903945d240a17dc89f91f90082476c2e793cb28ba481435e9206a217035c88551f9a772476c8fc845128a14ee6a2e92050b9e483484f8053240e17dc89f935527715176a2e845923f120e641c87eea8bf178c2298880a4530114914488180822202253c481109e14aa252c4a5094d4d4e3019352a8bb47e4a2dc5a30a29516610b85e528ab0b6c0d751a5858246928e3c5e10c6d46962ed8190a31b10d4211446b88d619428b3c2af064d44fea2a9459240a483484f81eb040207dc8d291c7231a4b1c021913f22cd51669068205213d515e30e81d8a8ab483484f945503ee4632a2ad20d213e515c8e3945503d64692a2bd20d0402427aa2ac1df241a427c10292050bca4b1c0d7916705b644fe095913ea8a701949cb5451890e1052a27c4e1289b168c289544b8f9e1fba906d20d23f21684a24c45b0a2900ae015823d25e1) (q (ReplayFast.packedGroup 6 0x7e40fa888f08f23b4c75a845d0c224d0c760cedf05da13541628c7a911f17543228ac30cc62224446888f112220d43dd8695081a064c2fa85ff01f2076c78e83131e5d263674e8ec103f207d48018fa305de3fca44bc18f1312008444b898d12fe08fc2eb92f10fde22447718e9d00763f12771c25d071a0e0c32286bb0d2a180476b803b25463eda76bc38d07064a8c746498d86f60e3412b825d070609ec2a38535080a12444c68ec10c8a1aec76b8e7110fe22249518891270a3a3276bc5350a8e1014248814500723d8c75e8479197a12dc0b64ec19d3a00e47b3498d8baa008411f92f10fde1fcc3fa8891111620d44c68edb1d3a11e401b8ac31e0e10324c6c6450d761a5443f86012ae925fe4bf8047007639fa4bfce8900723d5a44bc18f1312008444b8f6312fe175c97887ef11220e341c1825d01b23b6c95186450d761a543008eca912f0e341c1818f04f609740a381492572036476d898d2546191435d8ecb0c02014c34a8423107a225a74ccf3b1f2a0c44945498d9d9210d4aba497f81b23af2402c147028a04c40958f551e6a0c4409046d98ada554a0c7c6d9031e05240a280d5100a034473a480581b21b660c7837b071a095c4c4898d1dae3d8c29a853d0a8e150c44e80211d7a39c42eb81f725e21fbc3fc88050db247b476046d98c8a1aec75e85d7004207dc97887f1110a1fbc0bb800900160dec1c48e991da61844108929d1d8a25fc76483f51dc61ec436c85c70bc218c476f82e705823202771c5ff0c023b8c76592c31d9d25fe7628ebd02ee0024005837b071201142f18eb505ca171c15f86d912fe317c3d885ff0d263b8c38e8c849d3317dc3148439086e3b247658ecf008a44fc75a812b1d7520161bd838d04ae05240a2957b178d063e1bd838d04ae26244c68ed71ec6063c75e880503be07e40f08ed31d323b02402c5d70d7600840a292f10fe620149818eaf04ce227c153418f8a6a151c4c4803b09220dec1c68257131a3b5c7b18149028a3c64796818f0fe6222c43f80d501a23be2796c03b029205147ab847918ce099c0688ef09e3300ec7968f5708f23c62796c1df007607e40f08f1908f23efc74c8f769e330a246334ed79ec6151c29a8edb1ece3c647968e9d007612447e2847917a207e40f08ed69e5b036476d4f198bae3b6c0ef818f0fea20d478c803b01b23a7278ccedb0042151c29a84911f8a11e4561840d01b23a7401b8f0781e63cb24c6c98906f60e3412b8547028e14d40a492b90072010c248898d1f8a3b6c74e8f2d08f209045618f07033603c463c4f0797a207ac1028ed79f16400c74cc61103b1263629a85470292051c95c8491131200e41bd838d04ae191435d8e991dae39c44c68ec103b217d43088ed3040a55da4c6c1eb13193b5e120958908f2319c1448bd09d33010c01c8149028e4ae4010819b1d323b5cac44ee589ea0c9a76bc24108f2175443f8c67158631e44468265106a102420680f91e3239e410684391e4d3a660ef86bb0c8a00e4738898d1d82083476985f72aed2636132860300a24eac0df498986f60e3412b8547028e0e0c29a81491e0e26240bf81872572564400f849107fe263474c82412b023b6c7648ecb1d8255fc13b86bb04ca3b4c4e482190c6a39c421a89b89d3314d42a38491071a0e0c76b90111d3209dc7c38265137602b446e498d86f60e3412b89890292051c0bf801f0a6a151c95c8491131a235caca837b071a095c29a85470292051c4c492b9092205fc00f81871e0e0e0cac0827728792626783837b071a095c0a38383029251bc7b1898d2b2609dc0c0801f2b2e560c76d86bb1342262476986d51dc9565e7b188d72b2b02a476b55939ec650f6abc93030a8e051c29e8149287a060400f958d87fe12aaabdc26701a23aba7b1cf632af63b5aa37cf0706f60e3412b8547028e0e0c29a814909220ff400f818104ee4c0ca1e95791ec6564c76b4f63847a09047b1543da87a099c1318f8aa87b151c29e85350a863bcc1328f08a60705240a280d09e0f0dec1c682570a8e051c1c18535029251bc78384a304ea50f4ac6817f2572564400f849107fe56547608eaf1d923b2c02b9303086610d476982191ce1565612095952af156361c1837b071a095ca3784a304ea3c1c2a381470a6a0524ac982412b1a55e400f83fd092256564c684791eee098c77c55939d823abc75e8263047e55e2ac6c38306f60e3412b946f094609d478382412af2564c258958cab27090446980a913195636148899ea87b51bc0a3814903be50f4120957905165644ac69593003e1b2c4cf55938d962682ac8c14702925642a1ec1df1d8207840f68ebd287a3b4aac8c1ad02fe16c400f558f877a0f924c6c147029226344c7801e9ea33d440f081f71d013d467a881eb1cfd5636ac681f903da3d42ac6cf5f03c23e0aac3c0a913193c1e76b84a301aa3c1aa37c547028e14d40a48181003e0ff42d8849128de3b5cac38f63035a3a6610580d91d31561e11e9584a8df14d42a383fd09220ffcac0823f0bae263ca378ec91d9600ccac38ed30d7e17ec219958b83f250eea1d8868ab0f14d42a383fd092208fc4c7946f0c2e0dec36589a10cb226943b891c708b23b3aa37c5b107fa11e4ac38fbf1f9e51bc109958981b23a22ac3c23f07fa1afc4d086cd1f9d56062d895810482) (ReplayFast.packedGroup 6 0x11cc7b7c5cf08113d4632387830d8a1ad273fc4411cfd3abe946875e9cff12149564e79912e077c73c8e7f1d5e3dbc754817700e6077c73c8e7f1ede3aa40bb8eaf00d63d427b7c20503ee3d7a7a8ce7f0a8e14f47a884aa9cff39e47bf81df0c863a5475481f91cfd3d4673c81df1d5e185c229920d040a07dc7a18f5f0bd63aa40bb8003035e0b6c0958f2688a708142294e799cf2077c3218ea9807e3eea73ccf7f03be3d443088f6f1cf23aa27b7cf7f1ea2077c0fb86111ede39e62ef8e789d033dcc74a8e8103e23a127c1c72506593dce7c18f9d03e63dca7c1c20703de3e0a7ddc5eb049e06b27d1c48b262d3dfe7bf8f95806a000c0bb4f7f83be023c043845b08ba01947bf81ed1fd5042608487b29f1721e497844878082121c98b4f87871a0dec0a480b5017200fc1294f4d806a022a79dc14702920604039801e9e0f15cc0ad4edf8b9607cc3144ed78abe0ea43af4ed382261c647a64ec1a4420f9275ec4391f753ad603994569d5f07ac1028f829d4315cca72921d25c111de23b881e9d3b05140b64e8d903221aa31dc5df0c75190e3218f949d1318242134643931a05dc0308ecf01aa3bfa0bbc1770c86063c744838d06f60e0c29a814502d605b425f84b90b4e0fcc10a835904a23a72321c643031e0dec1c681771d1a00e41288e89070614d40a2816b02da169c1f98359096e3a76a3285ac9d1b02240bb4e8982ee05140b684b3011d39e636786389ceb1a9c13b4e71871a0e0c0a4814501a2223e2548276906b0944342416f828a05ba3fac573296d1bce24e8f0282ef223c0bb8ed288a708047ce41778de63ad42a3853d02ee183c25541778de60e3475a837b02ee09440c786d10bbe114c0bf814702920ffc223801f032e18ea379c14906f60e340bb8251031e1b4475a8383028a034413b8edf259105de0bb8643828a12bc0b644538a8e14f42554177831e1b442ef8eb50a8e0e3429e83830d0a16d40bb86390c6e08442238277260612aa0bbc18f0da2177c22981771d6a0e341c186431d7a09dc9818eae8c870dec1c4864305ce063c2298149028e1b442ef86850b7e170400f80ff0091190e0c786d10bbe1a142da85ad1d6a0e341bd8383028a1d8c32186f3260609dc3fa83f31e0d1fd610886388de7063c2298eaf02ed190e0c786d10bbe1a142da863688a7177c2428453082505de75a818f0bbe1b447388e790b5a1a0c32185b502ee3b04256863b031e4aac75441779d123a741c683831e7605dc73a827b04ce3e2a0bbc473093a3a34300817704223b5a0bbc177041a3e1a0bbce851d42176401683f506f60e2473f82e702ee08f4160947519061fbc3fa87b1106a1bcc2064f8b9d420dec1c481d9041a084473f8e8505ce08f41608c5e9e770e341c182771d834c0c7604e799d123a7436885df071a0e0c79d8ebd1d0209dc1328f8b042e06aca2c8ea11cf213546348d33052e2fa27c5c5df0da23af474082651d521d8c742817f1d123a847c38f8b0086066c73c84d5058633a27c5c6d1028e052400f9579053a27227c3c37b07124144ac8804305d13af63088ebc9e773a7479d8ec51d213cee73f85f50c22183c7408f511d1a099402f947910f206fa769ced301b23a52791c00b0b8d3b2e1c683830d6a3b2625182749d6b3ad42518eae9d6b223c0c78eb51d293af610686389d6b3a443058ec4911f223c218818f1e4610e421b8ebd1d9e3b247658485263a3ad275ecf3b093a3af406a8ef89e773af47db4f23911e10c40c78e7101aa39d424e8e8d08663a2475ec5e91e45223e7c38ebd01b2223c0a4814725723b2410285f727763e2c4418ecb1db74bd49bf4ebd9f0e3af435e8f3b111f223c76d4f3b81b23e1a75ecf8701b2081475e85d11f163b2c2fd805327953aee78f8f1d02563cea75aceb502563c7475d4f959f0e263406c8ece9f171274757c0d701b23aba7c3c98d1d213dde02f92669ec707e4a284f5580a6109279ac647260d3cb61fe83ff08c13c8e24284129e3b051c0a284f702453c662f48451090a105a783c4b302e13b8e0a3814927193b7e259816c9daf12b431d4ec58bbe1b4422c863693130bd45fa489d958202a4654418f831e225e4c68fee831f26241bd838d04ae063c44b898d1d8a14d401d80370a8e124444e82411dae11e465b8f2301e62b0a76bc03b1f753b164c688971d213b0606a8e74931b05144bfc5a302d922760108e71007600e401b8ec91ec63af444e8ed312fe182c22e86cb238d25fe75a8ebd1d920dec1c48ec0913b175435f81f910d21fc4442849b1d9610cc2fd8628912f03640c7888f8946035c757418f93120024005837b071a095c2a3853d070614d42a1889d031e09dc44b81df111e07dc1028201131a0e242a18ebd1da63b142f2861126ee25fa4c6c0d9111d22364468835081125fe2e381ab0dd5223e44b81df071a0e0c0c782770a6a14f42a38543113a2624004800b0712223c4c6840512fe07e40fa8e951d0a18442f193770b8e1bac2299342931b223c7388989031e225c4c686bb0c8a0974744887f111222449c28ed6911f262401d8897131a223c4bf81f903ea3efc7ca82ef1f75223e1c68383031e262401c8f630a6a151c01d8491006e1aec322889704ee0974010837b04ae14f42a1888f1d7a21fc44488910d2a180495193de911f1aec0ef837b0712)))) (q (q (ReplayFast.packedGroup 6 0x56c6061801eab1b1004ac655af85661baaad6c2e705d2010c0d655ab9332266c2e34a6794ce29a42e355a987ba4a42ad3c46f0ca15696158801eab470ec491a92550566171a7eec0651fb93c0e1d3855f1e0617caad0c2951845567e37682ecab3b1f5409c546f8e4651baacdc233003d56660e380c904f1565e13b959104f55656119827ea82b4954a0a8392ab27041c0d98306ab2301ac0ed5589853e0a645eb55838fb222a2ac0c289184555fea6e8306aaf70acc1c955798182056aabbcb391df238b2abac5af0b561cba9f9d3f305d955ce1c992550462171aa5bc3b1296d556e61d8ef9156154869209314aa3f005409354f5853e0a345f654ed8b061e1aa64c09b046d5316152829919a953060d08254a96f094ca56c2cf0725526e2c383df0f1d51be38e85c6a8af08c4235545187724922a1ec57102b550ee3ee8ef89e3f030478f543187ae0e4aa13c1951eb20b92a11c57102b1506e1d881951eb20bb29fdc6592a3d4fde0ce82268be7157caa7440f881e17ca9fac8550abe4974aa753f3870e09629f0c07b02714f7e34c869f0b8d4f361d881a3279708b412953ab8d361a842e352d38e964b4a76fc5fd1dbd4ea62a684da85930e7c16453a3879253b22edc56924790b162ed82c4a31b014c8c6538d8aca556a9c2c3a129594dfe1d894c8a40f07e4903534d80d24ea299ec03328614cd602b93f489930fec26440958286025240dc3f91035119e1fc8466a6670e94955513f8ae644fa801c3c520053c9e1d48f269d7b019c75e4f518c263d4298ec05f284506ae2f781aaa623155ca7a530380624fea974c06326654b7e27c92c09fdf07b49d1487580ba21d2765c5851fdd0b5e16b8ecaa5b30ebca90445788ae4fca95dc07325754b0e023933ca5730f4c96d93cd0f154abe1ee86af0392498a955c55d2ae54a862ae83e5248e55ca939c55324270e842c792772ad947e6956938904a147b62d384c0a38f099ca94513f87961df2829c3a90abe1f74911814f298a48aa828c55701e60ea40a75011838a4cd2801c56f29353fce2ac954e9df3157477c4fef87b6033c0b34feb8ad6163a7eec06104f13f167e285c70ea20acc91a4fd785623d5a7e2c1c90d42498a7dfc79925b53eee2b492a09d9f3b4476785489f6f047c9fb4fa3a5b205627cec571021a05627cac469249e19fc93882550bda011c95a4f7f8b1e4b443be4f7b87aa414a7b3c58707be1e2a7afc6a301793d661c38377032a094a7abc27704f6025ca604f43876252ac1734f3b873a529a793c55f02a13c7e08581569e3b0544781c7e511761d7a77fc06b251d3bee33f92d69df302a40a84ef3832a089a778cef1051a0a446ef4ef19a3a0a946824eeb87be4f82184c5e71e690c1e184836b060d14ae1b483670a553b2e06f94609d8b0144a134ebd88923d32243c1470292121a75dc4f50e593a662f3934c9d231d8c4c6c5a10f490b1616281908047008c4c68e911d32190a2a3c5dd0a8d3a667ca8ef09cf30c9c944483980be20e22a3c0330a8d39c602f9212900b00cc2ee92f08d8719dc05a402380463bc4321463b80264c42300c4ad0d01151e204927325e1008e44b80230a8e18441bd8383028a1b440b6816b0966169c31d821107e5151e2a3889700461804001880501ae3bca2a3c0030046225c0d985470c02201406b8efe8c031b4400181770c8e182c76586b30d85151e0d98601112e151c01148398c124b7a2a3c0030a8e14f4762860b095620161c6838304ee4c0a300c0230c02225a361c0090016177c1bd85350c8e1b0c2e386b51efe1a0405886828de703c40a546018c1e177c36884470c6d008e44b8643004610c49c48601086e10e475e8fb71de2000c01e8eba8c03008c321889708624e247df8fa31fd610d47eb8003007a3c9c0958f1d1e85121e0bf803f003d008e0118643090e035c3794487912e3f5c2438f5f007e3e8a243c053090e3efc0138e79112e177406b8f030916128c05c90030472180441c92f0890f225c026c5e90082506a011c64300ea225c02683ff100a0084013802500463cec77d8486900b013424d8643009a20141ff8e791ce23cec020803d007e3f1435e8e989ce3190c02688051dd6225c77d8e7101ae3be277dc5e923f13bae7758896900b190c44b88051dd7000c7d14805809a126c40285cf1dd60132778cfa3112d3bae73880d71de63bc40289266900b01341ff86431e7600f406b8805093a3baa402c49b07fe3cec01f80730b9e39e406b8ef11df617dc35e8885275a1fc44024efba7763bc62a3853d0a6a150c24e8f08900b3d644024e99828a3d5c78f85d11f8a17dc31488850fe24ba40958e98890f3d5c78f85eb1d52093c0d882db044901363218487009a00840138025112e052424580bb049e50047ab404d912e3e8c44b804d091602e2026c03f000639e411c804d0fe221a406b84a31de10136026883b01ae4efc2518efa809b05240a2805300a201347bd8efb04e603427acc0f50321121e3218e79112e121c02985fb1eb2122c7d180b9004200fc11c8f67107221a27acc5fb1cf2225c35e8f5909164c5c05c8021008200fc11c8f570ba250ea7acc5fb00a639e49aa93ba890f39e444b8fdd09163e8c24380b9004200fc7db82391eb24eec95788689eff3dfc7a881049eff14f41c183890a861bac3b1878a9ee7) (q (ReplayFast.packedGroup 6 0x452e1d883f305220a246298c1315621e641e08c5706821c4c8a5906700fa12d4617514b875204f43a4825f04ca1dec460905305521eda874d681011e59f4031806121d22fb467e8b7d067a042c8a581ed08ba455a874c289182653645b0810b068243a2b40d67d2cff018cb16567d87624e6c9cb808703420b94b3dc38704a158c60ca83b1006e00d4b185623ac4641c2b3cc5810e5959de0d185e105cd59d62af905101e6599ab39c61b00d60762b38c60d0e5559be1d4923329ef1f94a7b566d800a0342b35c5710796400c08995f6acd30f1cb235667a9aa48fab32c3c929a5522e1d4948b246557b61d4955b24ba57b2b31d48d1885598662188b90f864142b2fc3270c360764035940eacb70754a9695e580de503aabfd1c122ca04bc84c537780c6049a34dc3a92bc90636b208e01031a0f9c34d96411c0206341ac83531b9e3154197965b1782042c1e182a31cca4ddc73496452c561c4c0d9957eacbb2054183565b8d3608b4b208e01031a0d6462a82a32c6b4a5473255a3819e09d234dd6411c0206341ac95a2831b063462a8a6d14d6590470083b12c6a0f341f9869b2b0607440e9965b0e9e1d443a985c7279a1e92b2dd2392ba605240118643003e194c0588f868d370ec4b208e012c6a0f341f982af0d362f04192965d2cb6350ab2ec70d045a498c13a8783017e1fd4734565b831a0a2462a564b80d24b9ab22c22d04ea498c05f868d2c8a3c1ab1ac3b12c8238040c6869b1782568c1e783f3045a373cb1a8e690f4a1c4c3fa80bf0d4e09eab1acc5507620f3c1f987992c954f3e0d18f42a6e7018c9e7469bac8238041e88145031a29b453583b126e658d415795e32b4608b491c874f0ea21e949e6869b0b8e074c13b5635ac8238040c693732b4658d4350c22d252a1e9234dd3cd0d361a8418493aaac6b3154ad1822d2c6a592e1518e64ab473154ac1c2891a854dce1e883b107e506360c6816c86131d44ad1418d832a59047008a6d14d60ec40a283d107e60634157937f05ca578c18487a526e6087411381cd0c621b3c2e3960b0dbe4d94193537394d629b40a287a5032a0ec415782e529ce4dfc01b80890c6a087c0e69659262a045c193937309764c7a184c14507a20ec41f9874f0f3248e4b25418d831a0d046e7418d8762590470083d107e605140c695830f4a1d3c18492391a85560eb208e0107a206340ca9583044e18d4710851500fa41daac1ca6b14da051415794e7032a0ec417280e926fe1bb403a8037011218d410f81cd2cb24c5408b83270e1a1cfcac1813aacb3094c1c9875129f50c2670083d107620fcc3cc964c831b38041e883b107e605140ca8a6d14d60c240c6822d04a61e94b2bd3cd0cce3f12b29d2e51d951fce3468661902a230c3bd418d9cd2373c1e883b107e6065411c82bd1a86592c3899653031a089c83e863500fa38820c6c18d0d92084c8e58265232d06368bd86b703be087c8e194210ba2472c0c686910fe6222c33086d3213d594e0ca96532cab089cb28821eaca7065431686cf0e561b7c7a1565180ca4a3ab26c2911cc950860329420861338041e883b107e605140ca8a6d0e9e1e64b25822d246a094c92282b32c9a00d401e821d05d60c24b27c0cf118d593611692450e9e574c5368a6b0d663d5ab25ce650522350ab24c03705d5591e34795792c8b4874a9454e78236539ab21c8110fa159061f08174ac7f55ac765563da5165012b1dc22d252958e61ed9234a79b19c49e65637845a05cc94ac3db252958d61ed86a50d5e565ab19c10b060958c6922838705c958be03e813aac5b0184a07562b8ae64b82b14c06f2791589ea9b928903aa01bc283562580f601f46175623a0ca079c84d562187720ce41f2561fa46648acacfc0e92b3d437e2c383df21bd587625a808eac370e1c1765619873a1d72b0bc7250f1d5856292877cac272dc4abc8c6cac230b7412952958d4e4a52a88c7132a2109ae135877aac1f1594b03560d8e1a1a343c0560b832a0952b04c67704a9581e2348491095a1062b02c7712ac208d4ad356038fd250f2a80c70d2a0158069208104ab77066c17246af87ba1abc13b861b2935437eadd90df293557fe3b182eaa6ef08b49bb55d98d465762afec67325ad57ee1cd8ef8a9b32fb40608b60a6ef1a9ca6c83dd259a4ddc93155e1abc232427ebc37f070e3f5aafcd13f2bef48740ac514da27e45340ac55f5883257ce297853f092157c60c295a4abdf1a9405e55ed98a64fec61d47e7aa521f9c78355eb813e3c72ad4c6b32b5157a61bf82e4abcf19dc9a555e5a4461f741d8855f20a63c9c3af94b1870e52c2af1c75304620e4aaf0d4e516e155e62b99578abbf018404555dd85660b92aedc3b107260b940d09314abb3160c3c655d798da17cc56f55bd819656f2aeac55f0ebd4ef6154881884d70dc4135830282b70f1c0ad40cd819a4ef2ae9c147056248d2ad8c55f0752573c0a740c9819256c2ae8c725064d523637a948ca87b03041e3943cab9f497491555cd8dde4deaae5cb051df236d2ae4cadf1df2349aae3c70105cd571638082e8ab870ef41a78ec11f395706323825285a70ec41c382d304a156fe2688548ab7b031400f55bb83ba229c0358eeaa1bf437c453806f02cd56e60888136ab6f0a941468d40ab6b0e1c1bc838d282956ce1c3837905cd) (ReplayFast.packedGroup 6 0x53661d48ef8a7db080410281eb23294c1e3469528a53356743f5516d875248ca0c6c175031a45ae1e8816ca07f53ecad385c6831b06340ba4e95879615ccafb952884fb01ec84d81f920c906360b6827d207e06341ac83530612185cb274309828a08b4906959103b6565c0b3801322a60c2429d8647296d06360c6816c9d0b1c446e2445388a63a541018e848d430a8c5df430986124c1a0c6c3b104fa0fcc81f8181045a06340a286a1032a57ac129890d2cae4a643d246af80f60d4474346a1876209f41f9903f0d420514116874f0d5e48e4a2e959100de3baa81fd03f02d9454e001800d0762068c12982510cfa02d28a4c2a31ccd445e1e59644a15312a428350a7a0e207b484d5055855e0c8a81fc27d089f08b4ad1427d889e09f40ba835906a64f1ca6d965b207e33f45be8ea11a8a0fc43c4503f87e240fc3c4828918ad40fe1448f1f96c23a846094ee980fa04e213ec27d02e91f661d4961e84fb113c0c6835906a60fc477487d904fa58c403d828916fa042c78f82dd1a621bd48b58063214d3c7eb31806322a607848a4427d865e2fb460994d916c20f040858f1f0fd21fac3f69223102a2314a728c5704fa0d94b3e427da9be0c14625870d04f91f661f8835306b240fcb18903f222e01ec001828922da598c1d8832f03461f6403d907120aa07b417f909b213242a422c93eca2db018c03081671dd616046a28d390e5a1c4c8b6511787620e1c1679116a07f2ac4b3f903f01b23c9c3f288bb1562528c621503f97da032cb2f4ee9889e0d4c0c6903f2c620634227903f1dd20fc41448b7d05463504aec8ea11a894d769738392a07f0d641a98ee917da304c5b083c11e3e1fb446294e518ae0fc41ac95d921d13ba61f8835306b240fc774935d00f60a241518d412cb2598e83881e120c9596656f855f07520ec49cd939705da095437686530cee1d8492e95c8a6bb3ba481f83b126b958c61448cfca6bb0e1c88bc251013e094c329828915be3c761d4855f1e393ba681f832f07622fb46098ab126ba445cb188ee92cb20bb437690e92bb2315c889c7132a353ba61d8832f222e2fb44b38969028a43a48898111189616040b396631dd20e4ca989314acc7157c1d4813d17da0f043a483b101d2053c3ed95e70452206417d9662abcf094caf38250a227259c4b4814507625a3c7748393262a039c266850f188603cc889568f8abe0ea4074814f2d1b1f7cb30c7d5026d58c6558855f07520ec49cd939705da095437686532cc21d829aecab11826051419783b102be445c9ae9581072608bcb18965905da1bb4b2f80d92cef573c793565fa07a098c83856598abe0ea4074803d029e095462187e50ca61bd445d8760ac63259c4b4832f003e55ac06e8c4b05da1c54376951aa6bb041c5588075291603cc62151178abe0ea41c3825326ba094281fc145065e0ec40bf81a105ba0b3c16d80870fb2445c14489c319fa2b7c03d8eab07264c5407384cd1a6234e40798111207d445e043896918262ac47748393262a039c2668c43189603cc37a8111222d3ba64b485412b02039c00f80971d56036477447d982fe0514083815f2c62270c5f68cfd00f63aac1c9822f2ad634e438a81390fa21f6440888a9060e07b43a156318512041c0bf814512d2304cac08393045e091cab58c4b0e2a58c406c80d7215d58c609c87d110220c1c131903cab033aac06b8f128d871b0c128444f889e05d2a10d5811a194c9eade940e889f05b40c683b12cbe57ac0ca844f030205144868adf264e0abc0e6937f2bc60b9437680e92842089cb3b85c70dbe0c9c9b28b39023e09542ab8b410ca6579691f92ff0eb550861d883f32bd606040a2890d032a0abc9bf81cd039658c4044942105222d243cc9659262a045c19381670dbe160439454218762051415795e3121a057c19386df0b8e179c98f829109762d22993c195264e089c30895e525394c9e944819503020ec403294212c624a7404485b70b5616d499385852d0612d4340931ea64f58c448693270e024dfa993c38705624c9c922565facbe05b2b45ce8704063a5ab44c52d0a6212aab43c6392cef0ec4b3b568585463502af2c06b2bc9597e227965b055e597c22783b12cb60abc0a28eb500de057c0b1811703b216dc2dc85ab0c2e57b41c993150342571ab41c469095557b62a284aaa1d30a441448c52889f0ec40c690e9032a087c0b681452bd624344848adf089e0abc192937f2bc6183436f85e10b8d57ae0ca83b1075257ac9bf82e50dda03a4915925d246557ae2af83a9070e3d64922935d8ca657aa22fc0630241113e8748195043a58c410f83b107e657b4b41937f05ca4d7407485e100ea0634044844f0c6a117c38086df0a0e0a446e68e5916920d04088948aad0705140c2838707160ac47ac92450d9e1e942c38eeb00c2025c98c801f091e4902af6c195043a58c410f80632297117404450e9831a43a4157832322962fb408382af07622b7c03d90530fa6576e1a88138a29743a40c6816d055e0c8c1928145022e047c08d828907620abcaf183f312d2259c5588c4b20a62304b328c570e9e1e64a3783932bb657b40d1867d262a00f412a50e9831a43a48a556818c1a1e3ab3ed4a71885455e973932b04ad452e1d883f322962fb467e8adf067a0ea41518d410f323514389948d1a61))) (q (ReplayFast.packedGroup 6 0x4cec005803d2bba171ab54c3cf075605fc16a85ef03364cec059827b00320524b5493aaad8b0f3c01a933b01661a9cab256c3ad82573c6e787131cd15b06582871316995afe73295cf169159de66b96771591444e0c6911317ae5adeb5b8c54a2270a541a88cd719b232448898ac8ad7b5af45eb829d18a55af614a82a319a95ae6b5c827aad774cec059800d04665594b5cc2750c2e076ab18c6f519894cc69988ac9015232ea9dcc09b27714b5e2b292d70cd23c8a998c0a7266106e60dc818d02ea0d64b1856b7ab9e2ac2b5ac6df0c821c02ae8c3df023e5742a4cc71529315ace2668548ad6315f4b415661acc21faab57c2e92d4e4bac38056ad8dda03a491f4a3d947a28fc00f56ab8ade1c6480184c5022253ca8a6c57307964532b54c7510725453690f921b22995a9e17285ef05d15a96386850aad470f5c19256a1896a1452a73c3d729cd50c61579430ad3f55ac0b3567d843e089c032929c837305d40c681b92c2659f2b4ec01501f95a6ea6988c50fda3e72b43d21b227d59f60c68c6d2cfe06e60dc83b302da575e3cf9686837306e40c6967ca9fb047c82a4b7d8682523459c41b982ea0634aeb8b7d2c2506de0dc81b729f95a5e034812096fb575c0c68b7d2d2b0a1466b4b7dabae0a141d58b7d2d2a0abcb4b82e8ad330d4403d813aad2f03a40c6966f19895a560c683ab19225a54af08cd8ad2b0d040c683a90e265a4ea468cc484d70f0490d881104d62062b48c061010d575e0c68d432bae1f9445d818d18da0e9ca538d30ad1f16040b3568787a20fca5becb7d02e95a06918922aacfb2b249d8c28515bd2df69d88b7d07a20eac0c6967d2d015a162ac80f309bd59f6b3e9612ad034ec45be83d107560634636967d2cff0a746a0567d8f3e0fcab2fc0f32cdd4ec6b2f818d27620a1456453b1acbe0a149d855218b02047c0b355178c321caa9d8c6ed031a335c91588b90f864144662521d87820f246e84b7da43a0a1490e89c1138634c45be87952a42545a5becadf1fe61f6c90d921f16fa35142b983cb02b2041c89f870d0e2633f415793b0a43b063463696130f3e4874b31c3d32bb148760c683ab0f3e31b45b883c707e60f3490e561385220a1466a55cfab9e17caaf0c3d30f320fca90eccd92c264874af0565f8dda0634b2ccd4315be573caeb564787a6591ab2bccd7014e2d2ab27d06720ae07f483656478f325762b18d631050a0a245eb563197da0a54636562daa4a55aab08c587248158063059680abf3491c1f255a7807a4c7aacbc7151f4713142b88fa2aa431aa4b1854f5ab22520ea41813aa38715648e15421a656000c98c416382c6046c08b9520a39715641cd91c381e6053a8b5c06100ca09d20c6c18d02e943de1c382d504a53c8e3a68f67017a161c30996009dc71c4c39f4309a9ea50820c6c18d07620c241ac81951dc60f3c11683f3299a491412982b30cf619fc3b182eb26964e0413d827500323cd2771c3b1031a0c241ac81950d421d348b583f30f2a3b8c157937f05ca533437e86ff0eca1d8c1c68183046209549b29055064e07342e38a670e52270c538924107921604b23893a9dc706341d8830906b245ac1f98795032a1a843a68e9d24aa3c8c33d866b0cfe1d8c9bf95b305d60acc922803d26964e0400680190b8e3b8cb2c928f0c22565c8e18d411cce0d0438991cb04ce43da791c18d0e9a0ec4184916b06b23a7492a83f30f2a06543508f591e86095417295e30dfa1bfc04f80e9007a03f400e800f0b8e3b8cb2c928f0c223c8cacbccfd29530a446e64f23844e01d479191c3a3860a446a251c386821c4c8e186bd23953c8e7278b490682156409d948302993b8e10f821d0c5e0222350c79f0cea18aea5483f286131a84184862a889f1d341d894b704a614d416e8770861305b41e783532c9e113c30b83088c571a841f88f23031a310c1d88efb18761554350835318262fb44b3832f02da2ac407980a9029a1f7c3ea813b026e01f40838111185e312c2c090e90cea18aca978ee30a5e1854309850aaa230f04a88462b8cea569c3158ee29e47565ca724ee3ac3e0ec43b58ee32bf21bf41188f22abf30ec477d876b05ba4c7aa02d4052c5a021aacbc6a106a606341d8879f0cea57f43b582dd04aa4c7c01a800303aa1e7c03d9662a2a703cc91f4f1f883622fc02082509dc70ec4b08876a8d4306343a683b12cae0f3c1f987951d3a48d492a923905521a8462b8c130e260d041e28f1f1dc61a343bd88c3102a45261828e81820e3b2a350c18d0762595c1e783f30f2a1e7c116874d1d02061415986a102da3b8c139861703b6004c037915302ce3cd4296914904a53b8e1d883cf07e61d34ae9822d118e565c2dc8ee2a2930acc1d881a305aa3cd43b846a1845a09d406786a09dc703240d0825104a602c49a595fe8d431a8488b91489d0308b41d883930046190c3298f8704a602c40d18ee31d0257e42294e81a4c64bec7404ee3acbe019477181daacbf08b47649262acaf0634b2b965f0f3e43a45f6565f8762596e8b583f2acaf06341d8816d07a2595ab2cc6170d69595e1f9879f29c959162c1878d0f161aa4a3756318d5a5582b0fc3b10dfe19ec3b555f98c225a1aafbc57307960abc19290552bd71c3408395f8ab4f1e7c33a86d6ab2302a40a654e585125a12a6fc5570eb5) (q (ReplayFast.packedGroup 6 0x3341448cecaa6703e4a9956eb852a2b22b74c55f27095b5e06696d6adbb4e143ed87df0fca206440588bb04525b72b73c3a10ab203e40a755098abe03e4a8456e59d964a7cb3b56e387720f9292dc3a90abe1f74911925a8fcf0f2c3f356e184524a52b6fc7df0fca202c45d96dd858e1d7c0c3865304a55b6e9888cc4adb3536492e93faadaf0a5463f56d58752157c3ed88af24b73c9c92d875eada708b4b68c3db21855b3e07182baad9b03345798c7f27ea3652a17c047285d53763ef880b058d044e0898571060a53740ac5461a8c2038c76556cb84522062b64c3cf07e55a1e93682caaca7157cadac8b90f864e12acac007001e021aab2c55f24c9539612b8253288300fca2050e9a1d253945f65507802e002405a54f5807e00f417254158f2257ba742d2971d0a374294bc7130e2a3972324d687104908d61ed9296838f12ac21484c083731c44a4e418d8c9212aa066c175031a53d406683592d7903360dc82352d8a06e411a818d038e0332976c3630ef92df69729506838f0abc0b694c507660f3c74e936f0e9a49545be92ed038e40440e2815f023e045caca8324a5db0ecc0059561204b0ba402182e696fb0abc0e99055064a057c3098278838f0ecc15796532a0d0336ada96c9046a3a74a7a81b9079e06340b6941525da0e1c15982b1038e1d9c1d9874d24aa033c2c2827504f6490479a8679033a177c05c82eb044e00dc06641c782da3a741d987710a5e159405c93312aca033c765827504f642ac0e38b7d01ae049c81291ed08b61c12ab2d565053a5b2a976d415046a06e41d992ecac0b036409d5415846a06e41e787630eca50541c383b30e9a49542c292412c09505611a87650dfe1bf41d9874d282a06e2b65c341192155961a08dcca82b4954067858524825594a0a55b5a9ea56d2b64c1b9079e08d41d983f2ad8f003400180b6ad8b1e5409456c38032002c059560587661dc437f86fd260e09dc0e49604aacb4c1cab256bf8ae60f2c0ac4f0787963c1aa7ac1b9079e08d43cf83b307e60d6419795fd031a53d4b12c4b52c4953d6a7a829518862ac407994831fe553d66628cbb159203cc2ac94f4ad77541c01c82e4ad6f4a2c04456a9a5164bbaacdc3e5244258aaacad5950b8a16ec3945595ab2a1ca42e1959b2af556562dc86132b2a007ab4fc51909cd5a4e2c380cf1d961acc9669683095a22b2a61c6ed2985444e03d8c52846b063411a911306a60d54b495677819e59da889d11302e95a4eac495a1ab423282b3cc68d017e09e2b3bc6a704f1444e11a835907e205b40c691132c6359dc66b5113831a5af48898295156212c461d94ff8cbe3c0a889c1b9031a5af4af796312225531608d94fe91535314650829d1bfd205e40b88a8acef0a5462a55f78306060413b55bb853a3992adac18d2d791e3e2bf878eab33537418054b5aa520f2c2b994b4aa4b17142d98700aa0f0b94b5381ac819b033413a95252a0d55be2f58682aacb072413c54e78e321e029b7c75326dd4c1e35586b10b8d0bee90d93070e960f0c09f921f24363c1c17d80bf103208a413d52ed85d20b9c0219652a5d3046c08b801ea187033c76596b900de09d211ac175037206341d58235055e430cb5e901125d20a74b5f86ed05d20b9c02192e4a5d30f3c15781c5064a40441d583f313361e943a787830e3a1c8c392827704f256d40af819d2d4e4ba410e50c3846a0abc1d581b9079e0fcc3cc9565052a430c5358a6d18aa39a40e290112bee2f0497694e702be045c17482e71ef6010cacd50c3875606e41e783f3055e05b497682e905ce010cacc956f218556661d582af05ce0ba402181b92d6e55be9729010a5db1bb4b5b81c520224bb4192811f27fd559615781b9079e0eac0c68cd719b22b2482988c102da5594ab7901125da047c3468865199955be0c68cd715920ea45eb83512d2555963868711064e047c66652eda022057caa64235846a4bb414e96bf1cca1bd472752ed83720f3c1d5823507e61e94359818d19ae2b241d48235192206e41e783ab07e61e940b6949b06821c34b49440f819e3b2cab2956a85f70f142b9913f05f6056211ac1b9081e1a9c11a4b7d8e5a4c8c2c085c3056655ec17482e70466010c2e282712d3d103e0c692ec846b2df414a8235075606e41e783f30f32103c321818d02da033c1e783ab2ade09ec13c9565070e0e3cad982e9008656ecacc81c9033a59dc2e18a7114021cac1a08713219959de00f941501ba03840b396790dd556ee62b8c132b5a1c4c1a085af0b561cac86650c38dea310a5bec18d2b7658c466b4235875606e41e783f30d9a063497681b902da103c06783ab03720f3c1f986ed0f3256ec14a96b72d8655bc13d8279046a07245be85af0bce0674395909f047e430a5becb7d14da373c2e383410dbe43325bec6ed2b9e0e9c5be8b04ab770634b3b92ed89624cc2207c3ab03720f3c0c6809f081e5784b5e95bb25da1bb4aee933b0d6609ea976d67708d70a74b5f440f831a02e41d581b9079e0fcc23595dd267602ccb5d956f0032052411995652af61e9436486c52756067420792ecaaf71d44abd55dd807a00fc175446b813e0eac0dc818d0dda444cb3b829d2d7e56ecb62846aab770e1c11980b3007a56ea235c0b907560f3c1f996a9044e0874367862d0c621b240c0827b08d6) (ReplayFast.packedGroup 6 0x4b5c1308e692ca65bea130c0f7074204f4b7780f104c21f6c77c84b11c7d09865368a6b07921d2c1e883ad06ae051490d94d31cb6548408f80cb2b2620641308199032e56f415a95e306460c9c0e693b284c308a41d682532bce1b141309126ab270aa4af18323064e073438f94fb0b8e06643188255044e12d49ca55418522399a919c0f12465544eb7396e91ca14ec61d0855f2dbe48ca235c0f707a20eb41f99705065e48742358b4b15be2d3458296c10e920e8c37b82ab29421df428b85250eba09ac457446b81ee0eb4b8283d107e60cbc23583a1027a4aac15592d726621f6c45796e724963942235c0f108d54cc63a5871304d54b5eb778d42a5575bbc6e748a98fb6201c77c814b058e38fc04f81872c1111ae1d08e692dae49b491940f788d64ec407b96c502521e4445440f781ee05d2737c3bf19230d141f24b71a436534a07bc16d019a03dc63f93b117ae2dc46488333159203c466c83c505560f3c3a583a1027a3b2c06781072e1e1f443ed813301b2052a5b8ccd9019a31fc56481c50fda2dc4078834b1d96033c083811f04f233343468865026e1f5c46246e587fa1004b61938c81ef05d42358e6f0f3e1b9407b50ab9182534a372c46b1cde1b943cf96bc8dcb11ac9d88e6f0dca05b2773c3351ba11b963ca879f019a1b9405c9541014e0e9437987df10163b9c1a5829d1cce37343a580f105560f14163823b2bdd3b9e1d280a70de61f7c3ea835701e20d2c76580cf020e42ac06b81328dcb1e7c06695410aca029c1d2813d0f2a1e7c3a6829d1cce1d2c078834b02961f6c3ef880b0dca373415596588dcb0d5c0a2858508d2152406783cf038a4f74a9082790dca1ac43944e6fa7620f3c23583af019a3b9c5588af32e0a05b41cf83f3160a0aac07b94152bfa2d34b60933101721d2c1e28e6e9d5b1b7c3954e6f865e033cb3b92ab1d5a083c06b8e6ea5574a54ac982292a253b9e0b683a508d60ebc9d880cd25ae5054b6495fd065e02e495583af2d920f3c3a6814524aa029c1d286f30fbe202cb128ee706d60cbc2c28ecb252a033c3539677070e56340e482110dae558c25a97130dda58d2b89c76d0a5e14c437588ad095558961d280a70de61f7c3ea832f01e23b2c083962502653b9e0538ee7075e0e9405386f30fbe1f543ed97052d920cbc09e8ecb252a041c1148819055612d46d580f12e2301f409952ab980235ec6cc9705255635543ed87131022564e76595932ced4b5e1d293b1079e11ac1d780cd25ae0a74b5e970507e6365471e8dcd065e4aac15587df01e2202c16586f91c9d5c3e4088819060208a40d98274a5af0f3c3a683af028a495405383a5019a159496b876d0dda0a74b5e970507e636547338dcd065e1d2c1e295ef01e20b24b86d26d02955c2eb43814aac2f0f64b0b5705879a0d5c1f956eb81f25b6e37c82caac27183c2e353b1a76205b2a47c7911ebd4ec60ba846b2c261e547af93b1291d522e078834b2915584e23583af07a203349d88ac917ae31fc6368cd9027a0e843a583c9291e1e7cafe83f319760cbc1ab8ef919221f6c1558713102252f440c548fac2631b29d8d48f2761575e36f955d0e55523e23583af291e1e7cafe80cd074a575c197828517da33b4ae483572d2b1f7c0788cfd101659fe15582cb0df234c2b2bc0f31b09575e23583af2bae523a3e4c80b0f91487690e8cfd078a3512af7c13d1b9a03c415595bb8fc6052aaa0c29d1b29523e142967ea91703fc85a5257838a495a3f6c3d5038a0d5ca4587ed118a44fca94870d0d1a5502a45c357079615cc7838159017e041c9dccf7b070e4042431c6a72a9911ae0b6846b02e909c613893b888d7522c06683e107a211acb2b8b4b1b2e04f41d096db1b9e0aac19a95bb2bde218c734874b0e260f14078814b0fb6486c408826b10321dec1818d4304521a34a4755ef819a365c19a82ab074204f466b80f102961f6c3ef880b058e5a546a195ef1cd21d2ca99c3c52a655b6eadd96952db6350aaddd5bb19ad59661e282c72a6708ec40c446ba91611aca99965901ee0a1456f96db838a59dab2cd533019a17cc3f288bb2dd65c2a9eec1c527ba551c0af8f7aaa672b240668c7f2dd21f9445d96da88d754cc23580cd2cb25c12b85d4a31b095966b2c846b88d654cea998c90ae13204440c82291d96033c083827503660c02a99c0cd18fe0aac56483a12dd20ccc3ef880b2a663312b83c0f5225152be1e28719264a400a07bc29d169103be07780f70f713c0e11d837288d7033478186f7295e04a43cc846aa95f0d2ca575705850a33b2b81c7991ebd59661429658ad9b1e64af754af819a52bc781caf32d9a3c0c32f84b11af552beb7596c1169a2c1415583c50dee5284a4b85171d9652bc41756ebadda17cab6bcdd105561bdcb1ac0f10595522ea45963198aa560e558855f019a30049c287e511764c44621548ba91658c4a4596eb29165bbcb6b548b82da560ca4582a3045a58d2a45d58302da0a8ca45570183a209d2b7fc31704e9522eb7f963b16920d1c740948aadff08b406696fda52a3652b7dd24b1b315be690f921b229a0e1c3f356f7845a496c46087e90fcd5bd607a8b38a91701ec078948aade7597c6c256f18bca0952b76c7e51176492ab2cc6f72cb1560eac196ed05122b7ab76d6ed2ddf157cada924aaddb))))) (q (q (q (ReplayFast.packedGroup 6 0x4ae2936d26d27091f8e15587e2a1870e8407894dd27093b9e1a583a1013e560c3ef87e5101622ec9258dcf01e20aacaa04e53a4aa0e4c12992330dce06642e3496792ce0334af38af292cf03344b38c23ade6365a5b0c3a92db1259e0e580f7075a5c1496b87992dde5932374c0b104a1072e0ba81cb02d911fe37484cd0575072e23f81cb01ee315c1d683cf12ce1d340668d99169a0e841168145297a0e4c77382a901e22d847208e531df12d861d0867f249e095c376809f2e15259e0668d9902da39a41d68b4d045a03c4a5e8dd105560ccc9d8447f81ee072c11680cd08fe2ac460083a12b36259c5b090c31846568caad87db0fba209c3f383d518260cc619896e2a187259c5b080f7019a300455883a1045a0f3cad1955b0fce1f6a4b3c3db019a300455883a101ee08b4ad1955b21860d2c0788966ab470ed433f94e5249d259e3a683db076a08b40a28393056e0aa41d0896912ce1f7c40582c7030e094c335867b0b8e074cad155cb8cea53943b555c9879e0eb4b7b559b88fe58c2ac9c3cb2b3555260e283d5222d544e0e283d524c54cf62248088a4cb38d40548b4088ff11fc0ba42b98ea20ae41c952338b86007415d5149802a001c05a47f3802a02d223fc47f02d91f9e90f921b0fcd11fe07b81cb019a11fc579834b297a2c14b6082ab078a3b2c0678107118e1fcc18248bd96721bce37d855701ea499223fc1cb01ee0eb40a283cf045a0334919874d07260aa4a8994bd08fe35546bd83410aba1c4c37987db2cae5642379c3c51022452223fc0cd01ee072c91983ad028a0f3c116874d072652f4a8982a907420d2c23f86f32b961c4c04f83c501e24e141288517030e1df445e82c688ff033407b81cb24660eb40a283cf045a1d341c994bd2a260aa43ed83ad06960e8409e83cf0e9655243ef880b0faa1f84427834b074208e46da80a901e20b1c16581870df24f2c329847f1d964cf40839710aa930f14b845513875a05141e7822d0e9a0e4c92f924f25571b8c3835233845a0334a8992331b2e35ec1d494d90fca22ec9fd96fca467544c09e83cf0e960e8491987db297a0d2c95583c505565c22919c3a11df248cc71f5513875a08b406695131b2e27844ee96d5243652f4aa48d5504a2400c0cb8d8d1d96033cb165549815e02c44ee89e1297a3554801963f1b19544eaa49512ab070e84379554989625522abbc68d0ef155263ef880b07420eb411687a52e0a0d2c95582ab01e24ec4aa0c2cb2a431be472854e786660b1aa5ec22d019e3deaa33c3a12dce55da998c56f29cd072e0e5816ca1d3128c36b4eadadce49749884d45868657e49c247cf82fe060410f42618946503a0e5c17501ee03341d681cb156230045f68c57027a0e841e4874b04c231543e78c1305560cd461d879f2662314c3ed95112ab6230433f924f0f6e08a4a724c3b87a20d741f947cf8396098462a815505e235141f880cd18022ac4078832f074203dc1d682391df630ecaad855d0fbe1f54405885921d219d43b586ed18860b2c1669685247e0ab409b813b100a01dc3f787cf022935160e580f7075a0f441308c5507e61e7c8744261ab06072e07b80cd04c2072c6768d451d5a1e7cb1a4ead819a36646aa871306822bcc1d68efb1af6157405495930cea54bc3b5852f1b0a03fcaae80f31d5a053489b87df0a1e14543ea8137020e14b4222850a9a8b0eb4b82879f2c49072e07b8261019a072c6a28adf28ce1e7c4545467ad820eb4a9086750ed62ce407f955d01ea3ab490ed6a1226d351607b81cb04c20d2c1d08d4528ce48747208dd11df20aac0788e538fbe202c16586f91ca548766a2946707424874b4a95c8a43b35141f880cd075a3514a3383a1243a19d4a97876b0a961bb4aae80f1270a1f7c405885905960b3415581871b6a36f412a931f2d0a000c01a8407253a088431a8daaa94b03e4b43521d8e960e8490e82911b9a38f415587131df202a43ed95ef102252f2a33c3ad07e23bea975c197016209526a2c585074248741e883ad028a03341f9879f28ce351467e8d4101e21c4c97595c91a4e1f6c3f0855d0152486c427877b0efa1aeca5252eba49e159423492eb01fe5574395912aa8cf0f441d683f30f3e55041e883ad07e61e7c1d0813d28ce0a446e68e3d05563be499887daa8cf1e7c1d0813d249e1bb41488dcd055603c499894668397098407b83ad2e0a1e7c0e5952191522b7a0e5c34b019a03dc1d6826106ae5c140e583a10f3e54846a095c91a4e03c43f087df0aba02a442788590f7e34c437c84db0e8a149c35f8480aa4303341e883ad06ae5c140e583a10f3e03c407f82911c9e38f48e186f9224602a43ef850f216a1efca9093190e8a065c01a9548839716140a2867f249e159423492eb0e0e06642f08255043e089c05881cb095a0222130c0cd04c2365c06696f315e558d61488d94ac4b0334ac9cd95052233b2130c0cd04c22d2c56f8b4d07460f241a586f72bce2c14b6082ab29421df428b85252b2620baaf3c35716961bdc1a58687167203fcb8354af806a02d2454c291169111ae2d586b484c311ac07b83ad027a0e84130921d0f4a52bc96b834b2dde373c15580f1266222a2ac9d331115d52be1d0813d1cd237443a4855f055603c419996dca7670444a57426186960982362c2b5064d098623580cd0f4a) (q (ReplayFast.packedGroup 6 0x2fc4a7f8be6899f5abc9f6838b25611286b9b8589096a5bd425886d521b212843cf81748943125c25085890f520eac113819b2652089403597070b1203862b381770a2a05b4062973d0a92490400f95f101c2133c87a50d9893a1b5436984b12e6e162425a96f52e32435c2c485150f520eac0b680b9019e032c0af90d903b216dcad650d9809e431a86bd2ad08264b542f682eaa18f45e406c90d921aa435c86890c70b9610e493351b7a36e08041019090a36f41dc10291b6ae7b3b4406c8e92ab5b01ac0ec952d0b560abc38095acae7718b494e57198f3e5c62b9cc5e10bca0b9ab9bc5892e6e0d640ba573787e25cda8bcd06b212a4214840917921215cde2c49718ae6b0d643d45733808a0baab98d2750eb95cbe8aa91bf05fe464ab96c5530a9e153459556fd808e5bf2b95c71316055ca63df8742a1ef0ec487b57278a9e153451c5725929a0a644ac5723819e05b2b90cb352e3f557c57f571d876655843b8571bab7e15ac2c7886b10da486c911971b2aae48ac5ed571b9542599455755bf956e3174ae78bdca7db0ac4b574f7f8ad63dfa836cc412abe3032833d3ed20da07b41019066a0db4fb483681e920f10ac6158838b056656fab8cc173019e2f1a0fbc1f720d6078482e41f783ee07ac8b8571783ba1402b83c17f2e0d5c5614c828d12f15c4e15783d906455c462d985c10d1151de2f59476882f00ec20b570fa9ea02d2002c00500060342b85d70b053e0a24682570b97ca0a3460d5573876255cab84c5510aa6153459e570783020872b27c5e90825527638a949caafb0dd417654ad806e0bb2a04cf8702ed45e62e7957ca2e715b43e38158a2df00e4aef42d985b252b282fc74f055e502282cc5690b1d079e82f916f20b2079c0ff964ea2df417c10381f12c9d416682c81f322dd417e82f917303c607ecb275173a32a079483c505fa2f245cc0f7905eae0717b438056fd8762010402293f2adf7006c00480fcac3717942f0931f04aa094c01e961aadf31bd497b56f780d201ac82a56f58f325bce2c48174adbf02a455f56dd8aa2153c5d756d58aa258625e3cbc72da95b6666884c519915b5e90f92e0ab4b4954ad28392adab5b54144828517995b56631829517c5467e1338263233d5b1e2db96c58b561c02ae3c17f030a17142d995c6ad873cec1ce9248ad8315b41de9552ad7b0f1c36c569f8aa2153c2a68e30ad3714fc255569790a2164a5e3c299051a0a7c5e3443b80fa10eaae2c39d291943d6b5395c4a19743d483b80d32195547e006951eaa1b197c1d3950c84d30f1c09f8268ad2b170c2d88706ad0f5a7c4175659828a59640b355998796042cacc55d587521f749118f272baa027c96b567f821a59847ce4c238df2308aab2c6f72ac959363ed8807074203c49c282cb0a961bb43b65599ab3258aa134d21f102220640ab826906010c2e1c9830b04e954861a08138a187430ca908d96a1871bdc8614c13982659342e3566d80c259b4044567d8bde1c22b2cc31b072558c6b29969686370c6cb185657806a4c62b29c015001e0342b26c63b00320342b1ac58309364b6ab18c0e32c2b1b9c15d41138786044aa48c3a10ab25242a4fd49f0e8503deb0a80cd01ee36541518c00a22701bc94d40f7a2260a8c07b5113ac2a314c1a391132c6258d477d8e3d169258fe1d080f129063be2b1ace652dde2d22998c3c5266155e61e49578ac6703c4b7a5631ac2a5af2b16c3d52df1545607f90bca90f521ca8a876aac4b192ca64561583be03daaf7c397059557ae1ed9708abcf047c765426ba4361d2cb0a826aab370e743af5583ad8e4e5297ec61925f9556e386873eaa831c4490154dd81ea48fa40ac815294952a6b1587eb102a1c4ca52c2ab066658caa49c5ab0bd659f2a33c3cb2d35071e2be81c6a5730ccc1654101800a00540804f2387aa07141e58573202257ac1924efb876a3bea374c1970dd13b9e1da83929ca709443238c438bd61a02611c3a1294a5b9a609c0170022034245ec7150e7d22a6335867b28dd072e1ef874f028a4954611927c81ef05d40b680f7115256a40e548a982da22f40e580f7019a3c8c2a588a918862ac460096e701f20e843ef880b10b2394c60982ab066a5b6a182c3330609394e3ca92e31896259e37c923e91531e547b383ad1df60334b8290df12ce2b7c45486751ca61dac11786df0e0e066495c4967819a259c67682912925259e3ca83ad07a60fcc197970521be3bec06683a128ce03c43ef880b1dce259cb3f8cfc9dcf0e843ca83ad07a60fcc19797051ece3bec33a8e530ed608bc37686df1dce1c1c0c392b98c620954a57822092cf0eb43ca970529520f0414889669e470eb41e9874f028a49543ca952f184719ac791496785560e843ca83ad07a60fcc197874f028a49547b385871df629a471e80f11df21f6c3ef8811101652641658e590dda1c6c3b5867b257122f6b1880f712ce308c0668af3160a2d2c19a82ab1179524eb818d94a5af194c12a52338782524a773c0f10599394e2c38fbf0d2e1e647b3869d075a0f4c3a7814524aa0e4c72992330ce24b5a611c0cd1dce308a861c6f51b093b9e1d683a106963b9cb778d431b9e03c41e082ab218608a4aa093b1874204f4403880d10321f0c28e9384a187373c155834b04a2061c86185591ca14b5e2c38f670dce) (ReplayFast.packedGroup 6 0xe2c1c2820b042a0c941c7888f11655dee19288b2aeef1ce47cd536791060854105821903be11547cf8f852eee3f649b382190416077c10a888308aa3e14bbb8fd91072086480597771fb2082c7c281df0ea21d3c132900526d20bc444d57798ea61d440bf83fd0be2171abbbc2192eee402c1958fecaeef0864105821507fe3e7c3a98751070a0e2c0bf870d064a3b242e385ef0e6e401abbac26309523c12764cf8505ea0e3c1c2861504ee40141328cf5089a3fb222ac7530a8a0e4429d853302fe3b241ff8f510be24bf422a4f518ea60e3c1c2874f1ea23dd47cb85fd27764e2c7d286b70c2a4a8c35a4f5187fe1d4c2a28751072214ec299817f1ea24bf42e386152eea1ce47e55775a7765dbe39c9018aed3404c9dd8fc29ea317ac2f78f510bfa1cec7c74f51a4761cec80a4ec9871e0e14bb4976f1d923d42bb9c5a70f493d46bb88f511f323dd425193211ded5dc62fd85fd1ef93d463a9874f24765dc430986b50d6e4e2c7e18f511fa55dc639d923b0e9e1ce484f901f1ff20b14811576f8ea61d440bf83fd0be2171c3098454aedb3dd4bb5c7391f211156bb58f9b1f5a115439a8fa6aed71cecbb587391ff15dae22a8739203d5da6bb48f991fbe4eec39d8fb91fc211547ea57698bf65da47d2923b0e76404c80b874f1fea0b1480e57698bf61af49dd86290b9a5da4a128f78aed350947c784551f014e0e9c18efd1dea3ddc7855383a5ea1fe47f78f8d27063df2bb3cfd91f8210d474b57658b9e17347e448798c12078499a887910095bf61d796fcaec708540475761847e4bc2bafc0650072082c04544eb8b3213aabaec8530fca4cca9f6c65927d95d6e305861704415d6602e84e3084d5bfe1c396feaeaf03ccb4691c2ac330efc2a89618aeab1a3c96955538182554aba9c3a70cb64fb2aa9c56d0aa2554aba8c0f322da5d3e93b8fbaae9b042c97083332cc15d2e01385d508153d3622d8f4ca8830b74a20530da3d2426421a91d6911b1824986487f88f200b4446887eae934bd421341938066064aba3c7dd22d95d162b6859125a244fa207c3ab081e0fcab9bc07d186118ae1d6862aaaab55540a65721875e1daa3dec54d0ad21ef491f571b82160f0c8b956fd8f421db2b72c3b1032a4fca9b8d16d26e205629d9c2ab276558661ce8feb1efe21b443b9223105a586439b83e4adb31bd42ad8749098a15a4a87886b10da215c91184d70eba1d6c1b38475103d3f5e15993071fad5b5e1d7879f2bf91e261ee8788ad374b442c94c91872e3242adfc79525c5540e98886fb2a0556361d0814eaadb0f247bf55698a9a1544623555186ae4f72948c55d2b213a461ed9290858b1b4c748402f805e0b12a86c3a12ad90e361c680230ca60dec12b54658ac651927abd5f71ead53362b9955090430f1441054c1876253329f6c5511d5d4f3e1cd93ec8573051c15c519f8bc24f3a863c4f7218d4416b6b886aa1e3467c8788265220952ae1d3875ca93b15ac2b68b66a7b706049ed4c87a666321a9f6d5f902a146ce47f86f5123103860709406a35f0ef47ce51798fba3c9c04f83b104ae0e1c829415b8182056a87accdf29b22b3a86bc57d0a0514de29b969aa18f01c421750ad8c3a171a813d027206a03648565075a53e1402839c5890a29038636680e0a07f41cc2199074899f46bc21a91b283af5bf420a41b98b8e08c481f40e18b1212d428a84b501c2161425881b9076205142c496f30f3e0f4446383f1281e435c2b384cf0956151423886d30daa52ac779825504ae06841c392e502c643d42db81d7218e01dc8bc44cf8b1203842c284b12de61e7c1e883f103720ec42b3940f028a1b4c24984cf26ca53049725267a39e46de84097372121409e06a80d7204d432e1d98770881f0dfc1ba82e683735abc2c2814501c25bd42c484b1096a1b3436a958d03725c1c112822703365bcc1d5879f07a2503c05c856725ca46dcaa69295081e0e1c9f6859308c621ac436921b24461f742c485152d3e435c86592672a1a527482996d92ad152763969721158e2b14560949d157954361a08c96a4cf553c93351b7a81e01bc2c2958d028a1ea4255854508de11c411b95a48f534a247db92ba837312c4b5784b521ae1b543668585028a0384b7a85892de60eac3cf83d12d3e503c2b385150f525b9494a8279070e0e3c5be90250dda54342c9886d236e1f740dc95beaa1b16147db868b27234e4425541b98dda0394231950d17aa2f3c5e981b917a15436aa78aab156a02aca8647a98b121454b4f859310d621b490d87dd244646dc3d482af1f6e2df4b8d86ed20495d0e00b80b281c31b34070573f82fe5cfab57c3f12de55a2e1df92d2a1b301ac86c54ab816a0684a5594f4a8630f2c5f947a9ad3e50c43d48bd117b6536454f47a9ad3e1ea49335431852a0a24630cc612abe31ca950c1452861256e1d292a092a75a2c10082051f3d12864ad828d12a50386258940709420ec4b79879f07e2571c25a8589028a161406280cb0ace1b4c24b96af04aa068407056af87624d2c05a95dd21ee5ababa0c39b02a1473e8e791d3086a4782b9fc18304a55cf68e790812e6f10cc84251cf886e10e48e757198a9e153469155ad8aa2153452c52d58bd61a22958c653004549ae9c5926b1edd499eb90950b161252545a950d9aa5a505c8b347a9850a))) (q (ReplayFast.packedGroup 6 0x584c3ff862d0c1a18bc192935b1b52140443e83f325f136a61be83850e9e511c1f9976d1b6236a43889022aedb1d3c19d8de30e26408aa23c74d0e9e1e943d3816902494d6e0bf85e52c2610649ad53eb8e9a1d3cbb9535b865621f44f8c4231fd11ffe0bf85e52c261ffc9b3804f0ea61d44bbc85c726b627c421886370daa3fa24f8c7510e9e27c4bbe872893e33df41c2838b064a3f9417a89f108b23f529adc38507164d6c21a9447064a4fac1c58385064a077c3a7976d2f0218d4518871313e15e067c9887d1f015db617a8a0d0e224d429f5c1df1f225db431a93eb284a4062bb6c34113e1511e9ad843503be1d443a787290e56138427c82f11f024d469a8888ca6b73ef47e993498daa21f23ffd34926ce013c0df817f1d2e1794b098e8f0ffe5de49ad47ff9d06182402f81df071e0e143a7838b0c1a182c1928ea704ee3a7c98982f504ca1ffc514883d288d4d6eb098e8f1d061d443a797811d4e4d6cbb6832aa6b7182402f81df0ea21d3c394935b0e555e067478e8303be0bd49b484310c6e5dfe36a8eaaac271d4c3a883ff2c255dee3a98545072214ec2998fcb1f720ffc97e577582623c92bb5c5f12eb31d443a68700ad8b183c11255178e9a1cd4b638fa6a6cf4d9c7cb977926923e7c31693fd9f3621f47d953f98e9a1d3c4c69776a6cf06fc11281bf1d0e4d9c7cc84351eea077c9fc860b27f94fe67ba81df27f24ff6a128fa4a7f3077c9f586c91f654fae3a9874f0d6a097441c53678ea61d440bf83ff26923e7c2f29612a69306fc30f82249e9f17f402888830ff24bd49fc936c9e8f04bc7a34f0f9faa3ef47fa86152ef13c2624d8e9e8e670ffc3a987510e9e05fc2e385ef1dde3c3c39984f51e113c3e39d901e9e131d4429d874f0a821cac2824eef825e3d12226c43708723ee2210c43308323a2a105c12f1d2d013e1c58385064606fc0ef853b0a82089410584210bea18b4305860f0a16013c7fc887d2045013e027838507160c8c2268f09071e0e1413b874f1efa3f7c17a8eee9e130e3c1c282770e9e3c2479b8f8d05ee138c5148dcb0d1e371a784c74f26260bd43ff883d2eb23d24777c265145333ec3888d02889b0e3c1c2827707160c8c7ba8f391f323e9417f84e31ddd108e7e984351d5510860bf838b070a0c8c0df82250bca082c3a987512ef2171c11284230a7615041ff850b07160e14191844d084228a47848ea71fca10d47e54f098e9e27f417a82ff1e7128a67418f7d086a3de2226c3ff07160e1419181df086218d4226887d1f2614ec2a083ff0a161d3c81182f513fb283438889fc90fb1d343a7898c889b3dd479c8f9910fa3eb2211c38b070a0c8c7cd8f8107fe14ec2a0850b1e821d3c1798a0d13fa1c447fc44218a7615041ff850b07160e14191874f13e228a451887191f5a3e441798f4e86573a4c7ea84351f79082e3a8874f2ce106fe3a883850e9e0e2c1058215037e108c22683230842545c195838b070a0c8c29d874f0a82140c396432b88620cac20c838b070a0c8c78484331f2e1d443a6874f0e761cacb628fc89e130e2c1c283230ea21d343a78f990e761cacb628fe08843113421181bf0a761504210850b1e1210c4a264f09886210644474eef84ca33ea764cfb30e72408a5bac4bd0e621b5a226c44d037d22ae2188418911f3f542198fbc88ab10647dc4423837e108c226c43100724bba211c21904163e1410a8f9f1e8a0bcc1c2838f03be00e40df843108423f641c5832310e64f4413a8f0504c614ec0b38b750ffe20f4304805f27d5108603381bf086250d20dfc215041608640ef838507164d9c3fc81bf1f3e3e142108f4508aa3f64211832b089a402c1928ec9218d11560df821926ce082c9fe8f84884708640df8fec8843016c43982f326a63f640dd9775200906fe9b392f50ff208540ef81bf084217f42118f41288a3e6a211cfef0bfa108c79c8eef08aa3d3c17a936d037a3cfc13284a91e911156195930f1e7d108e2fe944526923eb4195930f1f31108610581bf26ce4bd479b84212ee23df402e84228843082c01c8f8100ce5dea0dfc1df0416085422a888524f606fc2fa85fd11565dc20dfc1df26ce1fe43a8874f0842223c7f781bf038209741788f0f1e12186427f87329e134bd40ef87f926a6070417881bf04ba3fbc2a287510a7614cc3a785412ed61ccc30988b31e115dae270842511663bf2787c2f1042a3c3c4598ef69e1f077c9b387f9262622cc787488f8842082c9b392f5111e108c7be488f841608547ba888f2ed55dee22680889157082c1ff80390ea61d440bf97790b8e3de42f7819d1f1e4c0c9968f1a911f0cac7c0442183be082c9b387f90ea21d3c44784210c320cac27f873305e23e047f781bd04ba22ac7804421911e077c10593670ff2108402f977b2efe5e0413284a31fbd5e060ef81bd05e222cabbfc38f0ea20e143a7825d04ee06f430982f10e665df627c8fd48843082c9b392f5071e0e1421082771efa01642518ef4aedb13e439444219efa016477a84211155223e105821526ce4bd43fc888f2eda5dec7be80591de95dee7f7805f1df95db6bb681df2ef60974bbe805f037a0bd47f2577d87160e141928f7d02be0494210c4e108415dee1c583852ef55db67cc805f1ee9223e105821526ce1fe4447976d1fde3c3c39c8ef6911f) (q (ReplayFast.packedGroup 6 0x10c40d384191f81069e02a843108321d443a78fbd01de11947e540ef8e721cd47cb976d1f9101c67de97651f860b147e9405582fe1d443a983ff00aa171c30a853b0a6615141c892fd0e1206fc21c8431009e0e3c1c2874f00e23a0c7538e9f0856127413f8e7704da07b45f5871117e501c6027934080ab06fc21c8431009717bc2f585cf07ea127402a804b00e201cc0338e7d1d063a4c74d8ea31cee17f424d8e9f0c8a09b4077870b1d4d03be0bc86db05fe16a440081c280ab16ac24e85ef0bd6173c1fa84050a8a14cc217849b131a00e4021803f034e3a4c74d8ea31cee3a7c73d8e730922431c27a85f70c8a135423c80931cfa3a9c5958d771466015436d80ef0b51263627b8e9309ee263425b8514931b1d343a785a30f4a3aaa27bc04f011906fe027825f037e3a5c218934084bf05fc2f29612837f10c40278fed037e097c27b461d84ca2f8227bcf450e16402c3458f8505fe0e3c1c2849b093a401413f8f0504da02045f0425f8e16013c1c7838507160cb4106d2a31d6906fe27b944c833b1a2c77292ba809f0e3c1c2838b037e013c1068209033a10c412f861d25765de467f8e07131a3fb2703c431257618741c78385071610e44c68e9299ff10c495d861d071e0e141c58fbd131b4a8c86384f51cf1097e0ce825f009e08340df8e8f1fb210e47ea91db1f7125fe3668fe885c74d94790419d833a097c027820d1fb208247cc81bf05c63bcc3a8874d0e7659f47f042e3833a097c17180d91d9a00fc06b933b1df9067e24e8f0c833b05fc0278709033a067c0cc85ef0c3a25fc171820903be33fc4c6804f041a0824171817f0e1218740cf819d19fe3bbc7cf498d9c0e26349dd849b1f49381e39d812f1e9533fe3fb8f9b265a5dd24bfc97f05c6097c02782091f723e5c30e812f1e7a1fdc7de497f84be013c0bf85f10e12476c7ea47098ea61d441ff90ac85c7097c0278209041a06fc3a9875102fe3a5c7438e8f07fe187417185c68a131d4c3a6956f0d02093c2398e73005a3dba12fc25f037e013c1068e9704123a1c3a8874d0a121cec3808ea28a13013c10681bf04be3a5c1048e8705c717bc39d8ea284bf097c027820d04123e7c06b812f1e0a3fb47a2815f12fd097e027825f2ef2186c171873b0e725dac80f42e3809e097cbbc861b0412545c7d6425f886e17ec027820903be14241718f971f4e1c240cd8195131a097c9c5498d804e221493d8f6f08e6036406b8ec726523bda171c509009e0b8c7fb812f1e961ce480f809589f20252171c04f0e120b8c098812f1e4a3c5496f87391e611c262f787510e9a1c22284c04f0412142439d8f968a13077c0278209086e17ec02993550a111f5e21b85fb1db502563a8874f012914262fd938b0e76097e35b93fc812b186c394404f837e077c0279367012a3a0c12f8f7908721f5cbb88f81131a221493d8508931b1d343a7938b0d6e26347c94509812a4d9c0df8e8304be3de421c804f2eda14247c749c7808648123ebcf812eda3e3c38587351f211c2e3a8874f08c914269818f1b08830b6c07f425f812a06fc7418f810be2114444080d91d8504262199302812b042444187f9037e013c04a936703be5db475187351d4e3a4c12f82f1062a1c2c73e425f8ea21d3c75d889b1d1e50e474f4109837e013c04a874d0e9e04247458e931d561684b9a825e821306fc027809526ce17f40848ea31d261d443a787351d4e3aac22084331d1e119630c84f50e5111060ef87510e9a1d3c9c593bb0d6e3a7c3d3835711350426bb6804e812b4d9c04a8109086e01442844109812a1fe4441936703be04242208fbd08724eec7fa849b1fa911062208e7f1fa9110620c8431088251a47ed4109812a1fec9b3804f042e0cbc0bf976d02120ff402385f12ef2119412f84511e320d541ac92ad0fae271c24d861316eb3f8439a8fe4938f1afc2fe8179071e0e143a6874f04ee2dd470382650c8a271c6a48ae11a8e33fc9bd87130dde546a3ebc7530a8a0e4429d8533202a3f6c97e86898e6a427a232c5cb0b9a3f8480a80d908864e247704109812a1fe444187fb24f64d9c3a9874d28b610c42228fb901b251a40138f6f1d9a3f6c23985eb049e1a2204ac05126ce013c0ef8095087210dc084976d0fae06747878fb926a61192787c3fd00a205fc7f793531c0e126c2518efc9c0f1d4c2a283910a7614cc80b8fdf25fa231639a90188faf4d4c12f86f19f72119624d8fc684bf4b0c023838f06fa4d6a084d3531e1d0256027976d03be01449b392b726a63fbc2fe81c105e23b1412e9781012a405c78684a91fc222cc7a78f4a812b013c9b392b700a25e0406c888524f6220cbb28ec504be077c9a98fef0bfa070417883c102f20cbc3a6874f0e6a5df41fa80271ede4dd498186f90dea1bc414687b108ca0254462877b1c0d02563eb8095021204dabc0d76503be17f431482911d895df63a8874f1f96226c7e34e079c0e0d646cf576d8ea21d3416e967ca8d31afc76f52b7aef2011c95b544787e21cc29b3d447009e085c0df8e971f0a077c6d4cda926ce3f626d4d425264236a48025447809e085c0df88ab9d2e22acbb39367893a035c782535ba8d23c6412b404f837e013c1124da989463c123ffc7510e9e1ca439584e105e24d42027d367009e06fc1be853b070a0e2c2a0817f0bca) (ReplayFast.packedGroup 6 0x17342fd874d0e9e1e9435b89530c52220c39d87d71d0d014e3a7874d009e01541fb805300e202342fd820b0b420b0c02e82010e761e944b28f96858717344ae8c33186a30bc2a8856b0b1621ac436921b24461df43bc83630ebe1ae432286292b9a2212105c08d00e201740f8c73b1f650426027942c811b014c100900b1fda01740278751070a1d3c1c5808d0b561ca439584f91e8a0c8c08486151d2d04260978f9e811b014c100900b00ba3e7c7f68071009e1d4c3a88109008607c430d80950c763d14046820a83e33e7c02a804f1f0a07c4a168e9683e307bc3ff8613200a39c4782812f1e8a13e406e934c82133e7c7e086ed009e1d4c3a8837d071605fc1748f29035e0b0c26a800b00722ff42e38e970c3607bc7c2407184021d443a6807106c2401a038c74f0212173c2e580708213017402781f111061fe497a842506563e9c7e48109085e3a8c2508f4b10e618547c7442f8bf646320f8c1f1084b0cac7fb41f18bf601743a8874d03e20d862f78700865717bcbac41f180aa3e9c2128109840e07c475188ab1f1d0176029820100aa013c195976d00ba401c80f85fb2eca11947c7810911060d84212c6290d6e21f4810436183e650b4751410988ca3e3c02f85fb0ea21d3c97a842509c21ca43098f77202d0176195805300ba10bc811405d8656080402a804f00ba11940848f8506c23ca438585ab285a1ffc0f58e9686c311547e0410988ca1adc02a804f0bf604247bc83611e3613549d68205285a3a0a1b0c04f05b60d8422644658ea21d3c30d83130e55042635b8109085f1684a23410983665db4bb285fb00aa013c3a7844d0c0a2234270872d05e21b749b681f308ca1bec084927b110a10bc22d85108df750b47454465a85a39ea02ec32b040201543a8874f10fa113423285fb0e2e1ca439584e109f20c4c37d8f791e363cdc981805d26c11c5e195887d0c363e4c1958055040221f422684650df70cacbb6887d00be01549df86058c0a20ea36ec7fb0c0b49ec3ab44659f823ca422ad30310624bd422a861b261e3e1222ac7510e9e1ca439584e1062622347c2444d84020154027870b05b616ac1ae8313285a113474b84651f0911367558f9303e61ffa217c4550c510cae029841d00aa013c3a8853b0e9e15047de8ff92eda3fdc1958f250e1616ac394931b0e550cae20e87510a821d3c29d92871f0220cc98141e9986630ac37d8bf880a7080420e81e9085e014c7f6832b08c1014e21781e904025db422d80530e8e3a5a029c1e9088211340f4842f0f565db425f86050402015402990071e524c0c41892f527ae3d52029c0530c0a01542e793b7107910be0f4844d040210bc3bb976d0c0a015402786dd09421c5c2e787351d4620f444192f50ee920f635b8055040a18a23bac605289e3d523a3c7351d451c5e10086dd009e1284bb68055200e3a5c38b807b18551c5e26a89c71e511b7629d870d0a821074285944c885f07a43868201083a0154027853b0a823fb4280832b1d2610bc7a084e3040a30b2217cfbd089a1adc1008fed03d20cac7498055009e081429d841d0e1a150428086050e9e4e2c61a8c2d11061c643fc936d18160c447c041e9840207a4bbb8fec83d3080443a844d03d21b3480741e990ea0804027844d0f5607a44b784a11d2e0154802900f0da640042ea895f0eea19142d08f9f1cda1d1c3a6874f096a2574217860507ee1c5c424883d231910be6198c2f0aa2162c436885712ba19142ea860507ee3d5441d927b26f610bc9ba86dd0262136a4b7cf9f0e1a107429d8385071615047a2850b064e138c17b8c1092bf1d3c4af41e984023e7c027895303d218547c248758f56113410088750e723ecc4b2c5cf00aa1b344a98fa51eee116cbaf8f7490eb1adc3028055009e4e2c44192f510ea1ce479c84a1231a3a1a4afc4b5186922ae22d975e8f5708043bbc0ef1f8110be32286db26f605ec0be897312ca25bc3bb842e8eb31d343a783f10b4e1eaa195c0910655128601c845b2689115675581f31f25113625093eb1ffe1134bb684548eaf40847e981091e651c2e02194548c2b00e422d93e2894308047f6887d201d115638693f91d911136100844c811b116c046444d90fa403c39a9020885f1d5c3ac8e8d0b150cae39a8ff6840310bc22c832b0bca0154027844d2eb23ef47fb82011e4a516439b8f9a84031814029874f09aa4c0c41892f510ea10947a082010e223122100c1eb04023e049638f9a889b10bc22c85410bca0cac20e804f0ea60e3c3a8837d0a760e143a7817f089a18343958729250e171c31c95710d961b5418a827707e61152232c1eb0ffd11567c081eb0941113621784591ff110be195842f009e17940d38055071e0e143a7844d259209dc03d8c3518621a3c5f2444d809e17940d380550ea60e3c3a8838502fe1b5403d895f0b8e184413b84211f2510be02785e5034e0cac21786d5203910be02a804f071e0e1496482771f1a07ac5f28291186110861328be48657013c195845d22de14ec20e804f0bca069caf6432b809e5dfc31f84591d2506fe9a48fe8834f182ca354055837e069c02a843108320cac2d189f10e9a1d3c36a87a4837f06fc0d388aa8387113474784331d1506fe02a81a7086206fc2108e8e837f01542188439086e11520d3c431009e023a02ac05504be)))) (q (q (ReplayFast.packedGroup 6 0x42da378ca2d09ee23ca2e5c1450b951b764a080c1139118f631e8a410cbe268231ec6590cb6263a31dc8ef09ee287a30cc3cf2601185627b8a6c8baf175cbb04605847e20122f8c23f10f1172e2bd8548888b002c218801301120ff41ff85cb239e17c41fe83ff0b9611148e7460193da247c07c958c8be31b5498645cd8ff64d4a2e5c5cb0be21b542e645f187fa0ffc98645cd87fe0ff48db45cb87fa0ffcb9e8445212116861ff84032855165e48989190b7e16c447c86810cb2427a2b0c1a711ad14262b080b489ef11040454445886216e42d88636811711140458a5085870b0c8b64201855e0ec4a78408b888a164c43687dd244645b4793922b1dae03a404f86ed0ca617cc4c9808b12c65b9427b408b840210c4009800b03be01fc04581df040210c42dc85b10c7a189c28a909089ef54344ec44a1872253620bec013001602220bdc17b02fa1eda222c44508d7164c232c86d0fba414222ac3c72aa511362af88231dad0806100844105ed111675682e28883168c0f4c59f088207a42d38ffa8883169c7ff43058756097e157835320a5080e15583048403080412f84ad04050806100859310da1f749118f2708f23b5a12fc593040221b412f8a38872302a4a4442018722080417b8f27085f1f74205c86d0b250e4604f8391085e02a4205442f84061d542df85b10da61802205c203095a080417b840b0eaa159a205c40107fa12442058425ad2e22e2205c3a9294e28e2204cef914710e461fe820105ee080c1c8845b0b26420c43687dd01b23c9a1c8c3fd23ad08062d3859f04010d86074916c86571f7c42c84d886270efc1f242f785c63ab452842e3819a2782161d25d1dad097e3ee922322da1354915420d8dda03a4ad842058e9e15e49204203acbe289a100c3fd1f9e3f4c0f4c597248106fe2d585b50d0906b6b4e9380835703d40788aac83532ff40798aa2834f0e9c32d85510ebd06762eb805c821312142f3841281df191c2358680811b02346298621185d023631186271c3d01c62b196fc80bb08fc0fa92f0804f009c02385f12569015639d8ff680a75ddc7fc404f8752492476b404b83da080c7ba402780a6009c02a804f1fb2012c74b404f809e179412f8e8f08ba069c0468fde80ab009c02980551fb2014c0df8fd480ab097c0138055009e0e3c1c2805d041a36a47c2405d84be07ac1618f84804f014c01386f1004e0174038804b1e1101c60298e8f02123f5202ec02700a601747ef8fd512fe21f47f4405d804e01c402a804f01de5db424d901700ba1adc3ac901c80bb1d340ce8f8d03e63b7c4428ff524f6111402e974a833b1a2c18988c481df009c0d4849b088a187c02a804f070a0e2c7d2820701de1fdc0ce83231e92302c17b87328353009c0cfc49b1fe903be30c976e811b00e4346804f0a8a14ecaef84aa804f0234013804b8072019c22484f6804f02342fb80710d72172c02a804f071e0e140138e8b040a18a444187f9009608347bc404b84ca3b12013c08d00e2172c02a804f10fe03bc0138e7328823a8c025927b110a4eec0d4873508ca3a9a025c055009e4c0c73d870b1d261114025402780aa172c43f8653009e08149dd888524f606aca2080d7033e01540138f6f08e64c0c0d6849d1dd906b602a804f0e9a0b6c0f4844526963c020d5c055009e0e3c1be825703563b849818eb905b651ea077c0550c3e254c9dd8883112202342fb80710d72191402780ef0d2a09741328eb51d0503be027805500e21ae49dd808d01ae220c44885f70c8a0e3c1c28695093a4a8c1328eb51de90236038868d0b96014c02a8fb910fe3b3404693bb110a220c93d80ef1d1e06b402a804f28823f8498184411e4106b602a8f99025e3cfc1958fe126060b8a077c05300e2172c02a804f01de3d347ea40ef80c201949c1408d80a601c402a85cb1f7221fc766804f03da08147be94531d1d01c6029808d1f723f6c0778fd9035a3a3c038820303da3e647be93d501222dd2038c04f1d523b3401680ef1fb208047ef80552776221493d8f6f08e601c43698fe88403013c0d68e8f1d523b343a6874f0d8e01c406a8efd22de12e43d28fe8835b013c75480d91d9903be0278ea91d9a1b4407780d91d1d03be027845d0c7d0236027825f011a40047548ed501b203bc74b408d8936013c1c78385011a08340d4c04f03da081474180ef88924d02046c0ef0402013c04690131d5251dc76e80d91d3d023602a804f2776221493d808d0352009c0168e9b1d7a3b620d4c08d0b9e0154027840b06c206b40d485ab0bde40549818f2b1fe20b6c22287f71f423d1c025436180aa013c0218ff11e5611140798aa8811b01540279523011a00847b940ef80a605fc7e185eb01de5dea100c3ff00aa1d4c2a283910a7614cc0bf82012ed24eec2f5870925fa3d4480c976d0e6a405a100c8830ff205fc10090130bd61c247c68fef093a3c2a100c88524f6173c02a804f0d7a0804618844508923fc42f580710a1211cc01384088403220c3fc82010587013c105c38f070a0832100c04f071e0df41c2827704021b4c12b8f891d7a09947628e9a840301540278f9304ca3b145f284491d5502363a9874d25a901c63a9874d1885017637a8c3280a70174038808d00a607c639d8f9a80a70234038805d03e2014c22d8071011a017410080550b42) (q (ReplayFast.packedGroup 6 0x12b49208a31028a4b4c1e58930880707a4045868d2e4e11d420185970c021644435886d24361f7420483630efe297a300c1e9011615ac52f45a189ee5c9c3998a450ad64b4c2c88363287621b22cbc5b90b7e100c35a83cf088a1a34479891f119a1684130440388ea23fc23a8a3908061e54300440387fe100c34487830f0a0fc4280859714ee1acc14889cc8b2f16fc2d8868103d2022cb9384f7122623e42cb89050cb241648dc886d0e6e488c3ad46898b7e16c434086891226246447c865923f51a2627b8a450c03002c00c80b509a702a486e447583d2022cb9385bf0b62170c1fe86010df61a042b38701031224dc2c9813f0ada21b443887c1147e13dc53b8a450d121c5c7fe91d7240211d4269881c8e2f1d3c3c28717248128fe0f4808b0b2621c43e085b10b861c042df86811226246447c86590d111bee300801d00161e5407e86b30df6244c51ec29111b91bee07991388c0307a404597270d1a16fc2dc80130016006435a849f094628fc3a686fb119a252c48f80b50ada1644435886d0fba1804aac8a270c3208b40bb924528b91bee2dc85bf0d6a0f3c0f4868d0016006413092e5098202d42d08a470df6247a2d0c1e901165c9c2dc85b1003a004c005856b0b2221ac90d87790e1a168451e8126947f16e42df86b5079e07a404597270d1a16c400e801300161ccc2b5859110d6486c3bc870d0b4223341308127098228f6aa880870c723cb2466c1e9119a022a399c733150528ce013838f06fa094a513c3ff080226aca668924928f0d8c8e149338aca1a0a466d7270ad64b4c2c88363079621b4466943b12651a2634691fb23ee1b043c18688926f16fc2d88681128224cc4a389370cb2521250cc39d27f528063eb921493e346bc910958e93c313dc48949d991ba13dc4e649c78aa6153447f49c3a38603cca41499b8dda1f8a4c6c10d22e50bde21882f692ff1dbc1f24969ad2a1f8a372cefb0dc906260a2818892cf0f84b7949658b1a49dc8e1495f91ba54344d746a387fe004c20080190b061a8c255893b01a25bd4094493badea3d7a486c7bf2a0920360889756899f03c409b42e3abd20fca0c4c74f2c21054e2ac896681170074009800b0032062404582e3099e1e7c3c88a1914e20e5c73788270fba24340a98ef914791f8e1da86750ed5054e171890d02a628641cd808b0312259420083fd271a1b9404f8efb02961e443ee8a71104e39ba3b9d6e729aa136a267c90d02a6286404581890b7e16e42d8800b0b8600641468299138656ac1168efb076a19d405a825685ef145422241af92be133c83c408b94da022c4864189921a29a40a982a51431054e2e185b10b7216fc0a98a6705ee0cbc0c489c312fe27841d08965127606bc1ab8a0105560b2c403880b243622d4a88924b14e229b43ca80f6835f170c2d885b90b7e299c145896882a725fc00e800b01f60bdc0c4897f13c206bc50082ab02a506be4f089650b7216c4009800b06ae25a40d781d912765a5488e81e122311d863cf86752a5d054e17b832f12fe27841d0896502a624ec165451d84524ec20a9c80b116a20343e1897f13c2259449d81530a3a45b49c28a6d0a9654ba28ec2f7065e25fc4f089650f3e5594536415382a625fc4f083a10ca619d4536855f0ec1054e17b832f0312270c4bf89e1074204f44b285b1003a002c4cd81b104561dcc1ab80fb14020aac1e087e312760b2c403880d10321f0c28e823d02a524ee37c8a508fc73c5c3e4c7c9058d1dce4cd89c3050225a217bc2f714da0ebc4bf87730fc61e7c33a96950ed51f8e07b85c30b6216e42df8a6705ee29b40c489c312fe27844b2801d00161e5453886b50d1e03ec1a591268ee706244e185bf0b7216c42e1899b0ee60a1c53347738312270c11582f714da0ebc4bf89e1074204f43cf96d72bc20fcc51f8a71076e0f34999874b0fc628020c4c18914e226340c4812914e1185685a90b1058208fc3b0434980f6410c0f09040831318541a487730e960f3c4bf89e1074204f44b285b9003a170c3a683af031225a4b8283f314020aec395832f12760aac1e287131e5e0e4cb65964c83130ebc1a4897f13c225942d8801d001600640ef81af01ee5b5c51f898f133602ec0c480ad01f642c24c7c675279524ee00e800b01f50d264bf89e112ca16fc2dc85b1003a002c2e1893b12d20fc427b8a6d06921e7c53386390c4603ec892493b83be1dcc4bf89e112ca16e41ff801d0016170c20183f1131e0bc40e287ed1276554407d8729069644842708581023e446c2819351136f10c428a498f8ee627844b285b9003a002c2e18a010e560cd438980fb225526363ca861492ff0af41714973a462563a4b2ca5101ea0b8a4b1c353283d21d61d5887492bf40fc21b8439235925763d680f682270aac19a8715022506d6389833f036a465a462cf5926fd22ae923814e90eb0abc1a982e890e723e448c88d7084a542a41ec39d2c4120ce1578353079a0c8a411c42f26651fde0798a388faf13dc0798a588f570f24969477794b213dc47f4775877e3dfa211c43107fe3fa41fe801300160224211475990da488c988475781e655523a3c1070256059c05f80da8e771a9c96983c9136d1cce27b891e8b97158c3a684010806172a38bc01300164c5c0bb470b804e3d948009013240e3b6237dc0f30152) (ReplayFast.packedGroup 6 0x13dc30041db895a0bda00ec5bf0b6212243404013893e0eb405d85b9003a004c00585c3118e08b439c839306320aec0ed92451eb2123c98c401981761c3418f85b90b7e1ddc2e185b10032304c38680bb07fe007400984010f0a12ac2be84750246058e1e686e48033110404587770032172c05d870d29360f440a2878502c611d431e85810e9a49042a585650d46164c435886d24361f742ce87c10889058e1a992bc803302ec386949b07a205142e5849f075a11042dc801d0026002c00c929d27b60d5cb8287a50e9a1e1415792a10dca4dfc3b281628f0b110404587850b2621ac436921b0fba1f5c4af83fd0f82247a3ebc9af13da1f062b593a28f0b110404585cb122629f44f2856b24e51dde24f80bb118e033c204473b87925d5218fc3d3063d1ce61e792628de30a44144896c8d4726ccaaf89d08b9711042e584b505ef0bdc378463dab5a1cccaaf88e909ee28222e5c49f0882002c33a96d70f3e5c844b483ad263e0b74b2d449f8882022c31e83af0b961a8cb6b879f2e4e127c46b891f2abe23a414a970511a1127e220808b0c7a172cb6b9727093e163443687dd2a9e56143ab8992893f022c2b582f7093d172e2e588d7053a244a2e5c4410116154c39c886d0fba21ac90f954f0b961cec2c3816c8e7726ac2be8585132e1b7449245cb8882022c2a9873910da1f74aa7886b0c7a02ec38b89ab0b9602ec1ff8401144e033c25547398882164c04547178f2a4b6a37dc425034d1b961a991668c7b110431e46dd87963e72360c55129551a261f88226893f1a8c24f463ba5ba07d40fc81e12329172e2b5859110d621b490d87dd2ab226849d1897a8b3b29f4a4a8a048b3715442c74409888205b20bec38f081102ee05d808b096e05f22cac02704a10dee1df834f279d02ee0be86a301760dec51086a7051a27421bdc0bb06f605f4b93868d2d161cea05dc0bb06f605f436686c72e4e1b2c351868d036216542b592d30b220d8c1e2886d13ee1f7477c88e88b2b166c2ca894a8b3706c41d585b90026002c1e883f30e660d64b908977010e076c16e859780f6588a2cac56d03622834882859083630eac4b140bb86f605f436686c70d4606c405d873283631a341bd817d2e4e4b4c2b5859110da1f741e486a712bd02ee52385b1001600644b480bb123e06c44d580ad0ac34384284c23f2189127e25a8a3089230f1496943fd885e54321bdc17d06f61b34372437b82fa1a8c34687330ad60dec2a992d30b220d8c43687dd0fae053a1bdc17d0d461ccc2b5868d12321544969859106c621b491191b30eb9081684186dd211d07a605f94b4831f15acaab417d831e1b042cb817d03d2002c00c83fd040a02cc2ce42058ac608141bd927c87fb1424360849f0b2e022c2c9886b10ee487c41683fd1342261c46b89250aa60e6cb1085952b1e5b0414782a11306041c19780bf12f64ee44a743fd8b2621b491185610b361f74005840107fa00642e587770aca12422e5c40107fa23bc38b83a50aa61a240a8459b8c761bec14d89a48a13127c2cb817d0a12022c2c9886d24461f740c487390aca158448c8a01143d15864f084f70ac114260be81890b2e07a400580190b9614242ce418f8d82127c2cb817d03d21e140c7859b01161ebc2b287398b2621b43ee87170f821ce499987f724291f0646b899301e648523bbc59310da1f7439c93330536290239cc29b12251c5e47789872666284a0c7c74f0026002c00c92410e2e02ec0c74717801610041fe8019092302cc24846c183d21b042d1808a8d8305f42cb86c10312127ca0646dd8866426a360c5bf0b6224cc342449f893e05b40be81e90d820f4c7b3850f09f2098231ec08b138e1ddc2c9886d0fba488c38b84f70dea52ac46b459d8e9e15e42ce85bf0b621a0c20083fd2482124431e88968d8305f43ca86fb02fa165c3cd87950b62170c38085bf0d06022c3c1868d0eee164c43687dd0d821c5c32d86dc8e2f26947f989188d83427c2c988710f821b0439c873507e2471237dc91309ee29da36ec4f711ad18f631e8a77134a1974522459783d2168c2cb81748d13027c938459783d205f42cb86b3147a13dc00580190d1227342d08795016a26ec05484a30982116c85780d720551a2614885968c0316c42e1938513d20d640ca87011e8508162b182048b431e5477d4597893e05f43598583122613dc53b81e90b2e0f7c130850f02ea13e43ca878a8b2f272404589130aa6250436e96bc893f168c0f4447593fa1c4c38a8a648813009c129440381d2027c0a6417d83d2168c0f489b702fa022c24f840909821bc42c9856510d649040a28402881316fc2dc86b50d1a05d4256808b0b2621b43ee886b243605b4222856b0efe1de41b183c50e1a11d420488fe88eb022c2c9886d0fba470c48988e92aa20a8c4684445948e247c52f842381e64a420bec1e90d1a05d404583ff07fa108c9a48445086205f40e144458116108c9a483f10e9a1bc43a6802708b612b44a982270b422342211c74d0b7e16c421186f1095a1a042d08a3310e5070e0e1976688070ffc2008a31299a24c20f4c1e902ea11142018475095a23ca23ac403088a13dc23a84ad145911d60f4808b0aa6100c222874d0aca11d43ca8189093e128c35984ad248226e449880c11e2111d62b2874d03d2022c222868d093e))) (q (ReplayFast.packedGroup 6 0x1d4429d874d1296003c06e816d0e02059c2e485ed2e72179c2ce895f04e61c2c49b93f708b621fa49bc74d010e254c49b495f843e18ec49b494f84f657dc064494b87560e2c01380fd05c925062ce893797b62f4cb378a9e90ff3b447de887f1fe924ce66f8ccb2cbe2b3a006c00d000602d2498d68d22d924967608158923f157405493ce8a4f15740798409080e1f843ef884f10b211f429384d892331acc463478f8f1e1e2a489c5692a1d241637c84da91ff1c8438d822291f30efc1a788f3a9a6485c00c48efa6ee001c97748e98ada056a471c56b0a9a4a3498848dd8852435a46bc34f2ead23462bc879b07a61e2a455c39b11560062466c0e92e8d1e1e2bf878691530efc449c3970abe3512447d66102b12216b3690ea91031e4c439c3b30ed920f62bc85630f161e3c3c647ff87360d3c3fbd5f923851dce2ac80f90ee509360868fa283831ab43548222804b00940f280511f160702124c249049a0e4a3ebc60d0dce088a0f5c1eb26a51e3e309927d0c8e04123c2c39d294e1dde918883c8edf1cbc82f8728809b0104026841b0ecb17b43b8400b80163f5a3a9c00b2ae506e600581b88e67002cb8e4731801657c2384c00b2b491bc600588a88dcb002c97446b980164c1a351c00b27bd18f600593268c3b002cb2245f7801656f2064c00b01911756005946e8ba3002c7ab45c780163f12243c00b090d16e60058f348b63002ca7d453380164eaa28dc00b2ad512260059562882b002cab043858016535a171c00b26290afe005851a820b002c08242238016171a00fc00b003d07c61d582e2833f1e9407b4109938a0a944da40658aa215ac7bf858f06c65cc202ec5510ad63aba02ac03d2675012e24493630095014e2ab9502807700ec20a404b809601942ea805300ca175402e804b03021c242f6805480bb0174025818100ca17540138f5d1f363ef40fe80530e12042444293bb033d04260138f5d00663e6c0fe85d10fe220140c885b90bce08fc7f840538ea214ec3a78541250e014a02ec5d500ca012c0f88f9b0302009c7ae8ff70ba204244478fbd0e12126c019849d0bce3fd47808ff10bee1ae4322941311261fc402e4109801606043a987510bda171c30d80528097019430f85d5004e012c30e82230b623e047cd83851d26009c1c7854506fa14ec299838b0a8210e47ae8ff71f7a17b4914810911020b947928ff104b23b3c15f824317910e16013861f04463a4c013838b06fa1bb4173804b086e3d747ea80250b7246941c287ef115a1fe49c98f408b63019430f85d5004e1874111874f009630d43a68c3309120df41c580532eee0154376863d0b621e9c3d2816915522d6c9159259227d18f691482e52671015602a8f9a8b63009c7ae8f811f7a17f42d886d31fe118762ea802700ca187c9f745b99f360b047fb438587160e141928f9b1f0216e47fc45cb8b96187463c86591901187632f865b1af9172e6bf8c830cba366a2dcc1e3131111d66418c7b2cbe2aea0e1c3392b2501960e1806488432ebc1d38b6a841738a45948d751d5a38520face291652597c70a41c389121d343a786d52ee50256367868280cb1754244802706fa0e2c7cf81c303ea087c032820b08420b949ca8f29004e3d841c7837d0e9a1d3c76a8251047a320c6428abb025a157c7f68f450b4a025463f900b0ad6163c43692230e6e48aa210c1c3004e07d4a21821e8417070c01381f5043e01947b08f9f057e4e8479441f5811e070e0138f611f3e07d41be838b1d2e089c012842105ce401c16091a517f21fbc3fc84750b72082c0e145b9804e3d842dc8bc9047e08f431e44759d2e009c7b08f9f03ea1d4c3a78f8500a24c4c9a9900b200a1a8c3098fd9263a1b3412e86b4884318740138f611d2e089c7cf81f51fb2172c210813101b23ca476a847520164d944b74475a53e3bba210c0271ec23e7c0fa838f070a3e1423a900b0ffe184c21090048c3b009c1138e97070a0e2c30e820b0d460c9230ec027044e3a5c7cf868b0d463e1480582f50c39172e2e581c28c3b009c1138f611f3e07d41c7838503661b94366900504ee1872372c87d1fd91a8e7cf88ad1ddd18f676a9389200117562ea848883f3009c0fc81ed1ea518061ab8eb48bab0fc42d387308b971d443a697028b87157c9e745bf83f207847c242819242249c14089228b3b009c2df859d1ec916fe11f823d1db116e6013838f06fa09449c4817c8b631afc2ea8033047e562a2cec2411d7d13deba487ee884309dc210449f8bce1c02244d45b1ffd11d61c2838b0e1a0c949794445aa7652fc6b94441868627c2204c0f302991006005825704a6025c952414980160f5411682af2472574c0a4838d29ea007cb7b970087ff0f4c3c7431f88564f2217bc38706f20b920d5c34b069e2fda0d4c1ab0351076e005848702ed0626003927881770e6cb10408b8e2253e2005c00b0882022a00ec34f0aa63fac3b7801880171624005817480330e6c18940138b0e1c5a005c44102da1104045800b003202ec1ff8401028a161425580cf002656b4399956d13b1004e3a692410a9615942c9886d0fba1114ab68f7f11ba251c4df400b8882022c05d84090b0e1c5c3a783d3028a526c0c4801313b2152c2e5859310da1f74911801d03b61bc424f83ad00164c7c0ca82f7123220bc47142f7893e) (q (ReplayFast.packedGroup 6 0xfa614c898113461e144c842fd8e9e0f7c92a42f983c20a04004801b01fa021c4f78985065e0604004817f002e285405988eb027a0e9405380f32eae3fcc85890b31d6e0bf417c87c31e050b2614081e1010e0d6a140c3e9010e261414083d509750a06043898505020b2425dc28513690fb633286be87d3021cb8a81b507aa0b2219fc3dd059306040c18e748503021c0da41e1ae0e1f3c04380090022022431a81b592a6286c14e8984812b14c404a415d930a0ce44c0409593a60d0c4f74087810e0f3c1e982c90b8a021c1e983cd0b761cac1f48095079e0f441db81810022006c0da835902420a042b981e112a21c4c085915104c609940ae41e1830205fc389810b228e07848a841b5810e17141e983cd0b761cac1f483cf03020fb419f8285036a253219fc18102fe2544389833f232e07848bd43edae0e02541f680090022452a1f4c087079e0f344c082851361025604383d1012a0f3c49382851245025604a808707a60f3c164c9a7050a273a04ac095010e0f3c1648087079a0edc1f4828513010fa614294a912f90b264bc83cd079e26c44d6874b027e042c16487e92d7d0b261e683cf13620ccc155839f076e202416487b6848326b41e683cf13620f44008801b0242042c19983e722b108ee133826521e502563768087079a0f4c1e883b7071601c404a89a712fa248c4c089990e26525440a88c2812b0e2c2e2808707a60f342dd872b0dda01c41e783cd07a60f441db8375048208ec3b6854b07d215ac04a89d30e263dfa04ac39f0df223ec4de89f9027a02521f4c9eb0df2296a11dc3d107a60f341e786ed00e209043cf83e9047629e414389ce847708ec5018287136108ee2b5817f0e2612ec19a8fa9047512ee4d6828713c508ee389839f066a208411d917a848329bc49c89ff138209044ee44538dee24a2120c39f027e15cc04ac22b1041021e04380950b661d342e08009002e012c059859d0d0612ecb884095812a16cc2e280870e9a1c0c22990210b4e05fc04a85b30b8a021c3a6870308a63dac0c08f8f03c225344d1874f134e4084025897d13321e942a8856b0c6a20bc3e788af06ae486ca4b8980812b021c1be874d012a0d64ae34095810e0df43a695c70b7e021c1a98241010e02543a78295134d02562e2874f0b761cac2d98639030205fc04a8f9303c23dc204ac74d0b8216cc0c0818302fe1b2404a82770c2a3da47a98f6d04ca1c4c4d84615830207847c88f890e2608fc4c045bf810e0df43a681f907da571c120c35304810fb61ac87ce84830df43a695c712ae17143a785bb0e5625d438983f1204507e60c0817f03f216fc7b040878306061404383af07d9021e30a80871346234c1d5897d1d5a2642043c61507de021c4aa82408a13281c32d8a02848305fc120850892ab0024ba14615830606141f6c17707250e2e1a489e70df229521a4c6f70dea275a139c55f2b6a3b5a043c02324aa0eac1ca8009003605fc00b80b3010e03ec1a4838b04e6233c4aa8971129a3c9c2af80f10fca22ec1f686148717021c0c0817f07da08721a4c01b001203ec0c0817f052a0e2c1a4408780120044043800900220fb48a587ce82ef00240088017016605da4b6c183030a0eb4b9f92b1072525a633f83b52e7d258e1e883af24a91b0e1d68009030605fc00b86c32e7d257e0c080110036061409196a3024d254e14c82a5133d252e24c9390929305540b549418e32080a49bc6ed059523d61de83bf1291221e2b794f92baa230243fc2ab0de51e1e1df870a8e63126c283470b8a724c4235fc8fb01e2275a332c0f301ea237a328c8d3015623d22fdc3b504a11746004801701663beca83453b8742351229cc8bb105a3242298c3330672275224fc5bb030217140c2832306520f6439444878f5a49f2229c97d0dee268a1c5c97d01e2234a153c725259909ce4a680a7119d05f6332817d0f1a14b429c927d06f219420bec375070249f4298865082931c843c3406d832e087202ac0ab01522b3a005c25d07c208e4005838d00aa0f3cae9822d07560e24a7a85d107e605f417482e5032a51cc243916b00da05fc0a4932f054e114cb53849f0d664cbc346853d0a860514139838b18321c54628449f8a7a150c28085a51d390e2e997814507161c4c5ac42a788a6008c75290091fc63eac21b85fb24761afc44382a687171a3429e85431d2a5724083850b093e3b4c1c58c16893f313c1c5c6fd0d7109ce55b8a85154a3a54b3581070a162aba063c27b0b7209d2005c0c702fa0f3c1d583f3001609cc12795fe84e70f3c00580c700aa48e491a822d24323d6487b803f249e0e2a005c0c7079e015491a83ab24aa08b41399219034600fc005438ba6320034b5c427382fa031c12782eb0bce0f3c11683ab2af61c02063c05524720f3c91a822d0756491412881a104e61cc406396b884e70eac1168251079e0154a1f85eb2af6495435c88c700d61ce20bec22d00aa0eac1e7817d05a60e341c9406d80da01cc13a417d879e015401e95d301f901561d5838b0e9a1d4401382e700aa127c0be40dd9192445c48d405587560f3c1f985a707560e2c01382e5071e1d343a783cf07e6037402a827b0d9a1e9206ec3ab0716009c17280e905ce1d443a680dd006e1c04b9c85e712a6089c4a040dd879e0eac1c5802705ca03a4025843105ce) (ReplayFast.packedGroup 6 0x114c2e8838a836b002400b838b07da06d2229c79d0716002400b80b307db25a405a43e98d8e09e21c5c18302fe0d342fd81b4869b060c0bf83af04a2021a1a4c1450e9a258a1a2c39b0aba053a17cc0ad13a90966ace886e83f30eb40ef81810e720f3cb9f896d281607e20f0c18502fe0ec4172415d90da3eea056c09509760e6c1c580ad13ba279c4eb85532daa22e445d961910a220b44f590592a1e58844ed856d13a6167449440ad812a12ec0ae80ad14d505761c5839b0aa60d140ae8c2306d635120aec3450aa60e6c52a924b0d92199445c8935077e0ee44288a5b13f241642ce8a4881fb42a4a4d40ad9d5a293204ac095097603f40ae80ad05f206040c2817f069e0964385834906ea0c9439281e0869305fc1a4898129fe0a6c4fa84bd14050d261cd83b92dc62084332430f87ae53f217cc15d069212ea056c15d09760d240ae80fd015a12ea0aec34f08a503f61978095097603f41a483ec81fb057438682f9065e02542ba84bb0b66002400d85c5030a05fc07e870105da0dd43c5879707d20fb217cc30f11ea0cbc18784bb073618d42d980090036171407e8701126a233417c430f897605740a2870d0b7616cc2e28185069a0c3c3a783df05fa14c43a983e9110d0d3619783bf003218d441387dd14aa0cbc1a685f307622642187ca7f2cbe296a0aec49f09760d2425d849f061e0efc1de815d097616cc004801b0b8a06140bf80fd0e02234c46682ed07d214c414c89328a631e5c7b3430f865e0e6c1f28665104e1bb43ee916d01d20d244669051095e0c3a24fc32f08a7025425d83ed87da0ef41df83b9128629fc2ce8a0687db18d452a430f946a53fc4c8415d865e025425d815d061e29542ac80f30c6a22ac1dc8a7f0e4a281a187c09509760d24197839b030a05fc187872507d20bf429883e50cca209c37687dd06c20bb21f4c3b107d20a6cb2f899087d3597c529430f865e0f842dd85c50f4e1cac187835507d20efc1a683b12d86294c14d899087d316ec2d986390012060c008801712ea29e414c8623134e403c80683b10e1105762dd85c502ba1cac2d385b30012006c2e283e90e0603ec1f6838b22850fa625e832f09760e6c004801b2a4a0d5407e88cd08a62094413921b0fba1854a7c851707d1114e25d801912660a4c4ba43e98fba048c0a8415d812a0f84004801b0e4a0d6ca9280fd119a0fa2091c0a72b0d02b61d8870a812b02b425d88c9012a0bf4b7787f702460ec415289e2824712ec05688c9012a1fdc4a94095812a1e5c2bc834f012a0e6c0c2817f08a6057449383bb0cca048c1f2415d873606140bf83bd2b1e1994091c8270dda1f748b680e92afa576204ac01b0022048c1f0815d08a60cbc24f809488a7157c1cd853911761d7422983bd13e235144ed4539873620b43f2958f22da03c4494415d830605fc0ae8f27013e0d3c921853882bb006c008812307c206043f288bb1dae237c19797130e160ec40ae48df8fca22ec76b8653030605fc90c85398a720ef446f453987360f9441392230a7227c446fc93d0536248a1a4c34907da56c2469d65f126923360c2817f274d23264648a630976279c1c58a55098a1dca464c3e1015a23241d882fd02d5232605689a305360a0c53985791395221e14c89a290431bb441388cd05d51c2e0c2817f05cf0b9c10682e48a73265442a8a6084b30efc1cd855f04b10d361df839b030a05fc2af86652b3e22aa12cc665298622aa0f0c9a7052605dc4ba40ad897602b42e285bb0e5206040f0832f12be0ca20f0c1e1077e09644798a6284b307841df839b030a05fc2af82590cca22ac37686f701d2276c17683b10532265212cc3bf11e507862e285bb0e5229fc1a7855f030605fc14c89a703c21f749118f271dae20bc04f865304b227aa0f0c39b030206143e9882707ca0edc192832d020e5bbc09c89eb00f60d544ba40ad89760e6c0c2817f015a29fc5058539077202ec33288270dda1bdc3ee89eb22da03a417683b10be6269a056c39b030a05fc1df81e100322094413921b0fba488ca698a630cca45b4793924b0dda03a44ed82ed095e0ec451d80ad13290786197817f06760d3450389fb12ae1c4444381e08a730cec50544bb8a72246c1df84ba8a7314e4480870b0b3a208447244bb869e12ea385c34f11920ef425d4539922a0e7429c95c3119114e638585390fef1e5c7af453987be05143a785bb0b6617140c2890f0a721d4c14d88d28a731fdc48a88df0a723cec47d47f78e160eec46c87f70af315e4aa2470b922a0e742dd85b30b8a061448485512c32246c3a7870b1202570c82c88c910da05141ef9223105e237c3a9829911a51c2e48a89092c32246c1a7839d0302061441088e50b3a0f6439288c9065a0ef4083870a90430d3c1dc84ba902b209490f921b0b7d09661d882588fef0a9448747cf873a51443ae470b8ada2492364c551073a0d144b9882e8a1349d482c415d82ba0ce428446bf8e160dac3794683877218d2332d68107c90bf60a282fc8cb7042cacb463587361fda30ad1cb14b516fe78396792a5116761eb8181030a047c7c14531877a0ee449542f9ab1e209c3ee91cb05f2264225dc8fb2d86245217cc3bd12b6472c2578a348593156429d4281814e052a0bbc17705021d3416483b324aa0be4043816b07b65c52140c2f90502)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfd41fc84a0910f12cc2d384af1446210603e8390907b194c32c92d9122d1e363c689170aba290a2aac6f905fd075e25781d7146e20f447b439187ea0fdc84c91d727d247a20ebc5a308e612cc1fa83fb07f222e42aa8887072201f445288411096215c23d847d09ae136432980ab0dda03a407a88d511c2506c0eb808f210122e61c888fc914b0fd41fb843a910f20f4478444d87ea0fe4226485187ba005a3b9c6f90ee520f61fa83fb0ab203cc19591ca904320748554815a3961f9445d8f3a8f4f157c3d344a7827a129a1c8c3f507f257ec2ae83908faf0d3c00c44a787f60fe42ae80a9094d1e9e1fa83fb01e60cac828478f8852240a3c6c55f0ab623da3b4c6591dad113632c844c8e671bd42ab84d68de30f6400b44df80f60d1c09d44dd87564c2217fc4dd0a32137a012c2ff004910e60cc8631044d0b6612382d884ef08b41bb82b504a6494c01f801e83d30f540e2827703d20e1c1978f22886f10dc8ec843523d510de21c843723a106ae1a881aa8dcb17dc93b85308da3156c7f54053a622014c45c852110a2543a0f1c1e3262506b601e81ac8d731b4493046a387aa0d5caa14647879a4044aa381c5070e1c34abb82768c7b19dc93745f78a9e3faa2eac79502e900261e983af0aca00220f7c0cd1ae107960f7907703ca45da0f7c1e303de41720fdd17103f6464a131c1e3231506ee0dd80f101ea2c7a0ddcaeb01e635b20c6c647031906061318057037500260048180836b00240da424180120902139c00904e5070600481c08b63002447f40178012005a200c009080106e600481b88a7b0024399453980121bc2299c0090dc9146e00486b8891300243514453801218f217cc00905f1105600485f6819300240644385801217521a4c0090a710cfe00485b0857f002429942238012146a0f0c0090911060e004841482ff00241c2417780120afa082c0090209021e0048222803f002400f4011a6fa1db2004c011052a0022008c0110f1a05da008c0110f1a114a008c17f010e0eb40c182530ca600441a489710a7a027c78e88ce802300444b889210f1e25641ce878d129a0a6c4b5828312a20cfc4ba81e103861da23c7c0870f1b08e4004453d830605fc9cf808687070e0c29e878c8ed30f544ab47178ad65d4a385d21f11d11c261d8905e8e07041cb52470187b60372364c19927951b0e77c9559197d1a2e34590748d4315943b846738e22527ca69431d844a00e410f4317863a0c5c1c946658da61d8c74c465b856a54c207cc55901f2136a328c5510dee2294417461d800e000c0934615980e2adc62b8c510bf75d3ca86412ba24604ac83b45d187aa0e1c15b80c68493009c12445c78786196a220c397088110262ac8408811715ac045415381f2054a2e2c1452c7117061bf96fe83d70ccc9d9405180a207aa0bec79102f906160c287d68b770eb4b6441938bba064a2d9c66d28ad151e19a94a0836f05e40db4539a79a171a185c3d5061509ae1e0826a87130ebca3241d7ac9e075a0dcc6a303710ac61c482b089770f0ca54448d8bbe524a1f6c34129310e2e1a095b8869b177c8cf42d9804e0b6217ec3c32949072e1da81ca85f30f6430e42738afe23fc3c542418afe06d20fcc54d0aa62ab20dac3af07a606063ca878f0e2d04263c895fc812b25fc2c740178f2620f2004c4bb0012005c0088094815b08ec88782632351025604a89cb0d860a445394095830605fc1d68251013e5cfc3298f1d11b21b0c148890e802f12ec0c1817f002e5cfc90c83b505f202b450e818111d5005e00484bb002e0254146810881bb1d3477340958cea025200bc65301ba027c00880171439037632984bb030605fc12883b507622874475827313a9005e78e88ea8013090425d818302fe03740da8009143a005c3f288bb1dae194c90c89d503033ab450a40178abe060c0bf8f27270a027c92189d4801309740c08009030605fc39c8017075a1864519804b04a24c642188473091a12a40fc818102fe0bf441c8f530a8e3de217ecf5b0a8e3ee20dac74d002e06d206ec4bb03020bf41e780170c321d3c0c080cf01b90bf64758241848212ea0dac17f036909061f0817f048206d61da898f036909061f08095812a05d20f4c8152b1d07860c0818304ee09d434681e882df471c78341038e2609aa068c55d279d006e1da898e802f0f3c4b6401182061d3425d83b5002249544b6816e80230bf425d83b50b8216ec0c08011003605fc00b838b06920f9c1f583cf079a1a841a6896901a21ad49c081e10242090411d83ed22d204b48a04241879e0904493438b8a720f6c2e285b30716286a2e2c4bb076a19d4b9f42fd89760ed417e810302d916ce152829113690346008801702ca03422cec0e1019914e608181728a630e8477c44bb82ee021c229d725053e0a544c243ed830246648e690f922b209b4493810b13610e2e14689c48207114c2e881030715048e38890e48207114c2e8834d2976114c2e885310976048c1f685b30012006c2e288eb13aa1c1c0818a1501f21be485c4531a9760fb422985d10e9a0eccafe81232df60d3450a898511d605fc0c282e5065e16ec0c081830b8a0e940b592a105fa5d5c07989ef0e5642cc17f90ba8247048c32844bb8ac616cc2e286730e0e1da21f6c3ed297605dc14f82991299127e1d992a087db) (ReplayFast.packedGroup 6 0x58ec43d842f0be6536465c487b968e2cb4563856b10cd0386133887b01c12366b778d8e9193154421288c890f7591c40f846b10f634ba444d65f1c9521ee23582911c95207e56e829116851df61ac8ef28edf0d2c3284663aaf61dba070c26701c21e943318d3f05223982331c56b0aa2210432b83ad11b21644436955f0cc61cec0d88cfa8cc72d0c12f8dc68993557c6084467aabe36ca070c0e1168e597c72640e18ad615442c8886d0fba488c070887b119103862a8856b0b2221b491187dd11b6038456e916d2456557c07486ed10ea33ea070c2390aa215ac2c8886f0faa21b491187dd10d6486c35b874907924b4c3be86910e1a038409e94d91e4e41448b6922b1dae028407585d30db6198c44484670992207a070c3ab2abe2c0c1a982af02c606c408380e100ea04d409c80e906a20b940ca8aae91b715ac46d8add2aae31aa46dc5510ad6164443687dd11b6555c8288cc291b70a1456348d98aa223564668b4711a70ff46c948cd8ad6164443687dd119e1cec46648cf9b1e54345a148cd95ba543467548cb85122aba43dd0512a1a360a420c8cd0ad62d1c9fa8e608dc31f7491190531e4e52c476b465799a631ac39d8cce84cf099cb238e5f0cae1b846c883fd16891b862c9886d0fba210466895591689195e13396470dc1099e73182671cbe195c69e8e5f1cc615ac4658b450aa6164443687dd2a1a3644420c00b06b2210232bc3c92eaa154c5a2426784ce2d14731856b0aa6195c9098d908caf154c2b5955f2aae372435f8cd084cf398c0b6856b168a099c9398d9084cf34f45a28553079215ac1e883ab2abe4b4c2c78dc910e20d4c3e583f30962038471c80750152099c06d45ff82120e9c1e585510b224b4c435886d2436488c89f94ab0ebe1b6c2ff85d30cae21ea466d7532aae2d0a465cb452aae3342464c82f15e122e692d886c914b0abc829436d86a60db2443c2a31895214e14e8ccc90830a8c627481d9a760a8c5f547a7851231323c7c351238250b483f473da5ae1d6a370cd3d0522397a2f6cbbd1a7a59a472f44a19d4237221fdc55107f509de19f827688f70ed400b44438aca493c234867f0a921b84af985ed256a001c268443b81ea2412173c3b1032a0abc17341278d1a3a42071c0e3024d0fee946882e87f3529c93a950e87ef038c30c85c1024f01bc09343f58f3604a21b6c3ab055e414c0eb432b82aa05b20ebc7e9118244fcb5f870d020e058a09fc34f0129042640e813f0e7a075c09f873d065604241fa83f70f4e28dc2c98871108a10ec2568a2483af04241958553094104fe1b6813f06da1e54084832b0aa604f40eb83fb07ee0fe4221941c827f0f8419581090ad2164c436884b10ae1e3c23d813e8f1f0cac3c7810886db2104084832b14ba03cc1b6885708151cf619581090b2621b442b878f14ad110e39e8ffd1fce110c28a484d876a3bec209964f0bda1daa420c32b0ad604242a983fb07f21d2c09e941c907b1aa4139478f81e60db235fc35300150cae0eb8a4f03ae04241fa83fb0ab203cc06689df06565b9a2cdd0250a6513961558335184505f634b817c889b0d0c35f43758b02088c0b340fd81fa3baa1b7c42d21ad0db61fa83fb0a9a13621b3c69d029106d630f8742827f28dc5258a170afe0022084c1d7121620f40eb890b021215ac3a5836f07ea0fec1fb83f9283a163c1b6886b10e24b4c7bf921b108a1a34386843b11e204fc46d93a3096a244209fc903027e232c2c083f507ee1e3c06785370a0211447da410986de240c0eb890b07f60fdc1fc891d0afe1134465813f0ada042447683d3036a0d9c48b87950f1650747f384f51ff90d9e48e836f120615fc08488ed036a075c485844d119615b427241b583ae242c2a58551036a245a084c1d71216247422688cb0ada0dbc48182a51222166c48b879125c6239caec837506760424b9683668b3715b42cd483d8a9a23f2226c44d103b075c0ba444d889a591c488444d83ae242c2c9844d1d960a4446d444d86de240c1fb886d10ae0f843c6844d11f91e367b384f909fe47a2272c74909c9166e09f83f907f61d242a8881d10da166a272c3fb07f204fca0e436f89ca23f21b3c3fb07f2163c1b7886b06d20d9c40f45098aa21424417473d87ea0fec1fc8fd11f9a5072399c6ed249d0dbe1fd83f9012a0db41b7941c8a571c4429545838b060022226c8ed0f2a1132272c1d707ea0fec1fb890b0ad21534489886b10da217442b84e509b2135c08880e901ea1bb447388e110ea05d22aac0f50aa914ae1a5873e894f188439e447d8f423bea23dc3f507f202a42ae847c889b113448b41d78b46075a226c3f507f61cca1c8c42d0111075e1c881d7095e28440eb84b3141e0fd41fc88ed0aba11ea1c8c88709660e442d3878d089a2104478444d8aba11343aa84b7117111362ae816907ea0fec1fc80a908fa214c42787e51df214ac22689450ae62a02226c16902ee23221c8c169110e12cc1c8844d107a28ac497817725b228bc329874b0ae6129a41ec55d07ea0fe423dc0a9109a11f21c8c887096623c441e807d08f6245c3d0839088f70fd41fc855b08f6213642688431149232696c865311921d2c46684a7096e2442466c573096e24fa464c3f507f2247453d855d297611ecbae89a88f1b05dc239878d2cc622e653a89110943)) (q (ReplayFast.packedGroup 6 0xebc3a6872f0dbe1b9cb9083930496596c3e38dc71c9613946c783590f4d1f1e14884d31a49195e71d8c51015239346e580f300f6102419e948281bf06dc0f487a10f3e195c72c80df10a5195e0db81e90f2a1e7c06f87c70f4223342a987e7199e334c32b85930ad621ac90d82a317aa07141f8816d0c8e221caa848cd958e0a745a1488782be1c34abb82788f8f1f1c2a987e7191e557c66947e78aa60b5e217954e84d723545a38b4312062b7206fc1b707e209ac005822d07d607a43cf87950f420ebc3a6816d1d3a0e4c3f38e5901be222c466888681bf36341a58b4101e21cb46e2929722560b5c06f924f01f638d401e80a921991f9e116874d07261f9c44588cd11be164c43687dd07fa233c1518bfe919b4f749e095128fcf151ca30924e8f8f2c0c5a3969b2929151e47582fb11a6164c43588e7243652546d942fb9606557c5a3426b836e0fc41f581e90f3e1e543d083af1d3a09ac3e387e711aa0bea135c1b703d21e843cf879504d6151c3f3ce59052234e22a3c8eb0fce2334469426b836e07a43d0879f04d63a741f883eb075e1d3415784dd045e5c3c485426b836e07a43d08e9d07e20fac3cf8795075e09ac92786ed0f8e23d472c8d8d1a7239746e292970a8e544247ac1b703d21e543cf83f1103e0ebc3d083eb1d3a09ac3e388d58aa623523e3d24f0cfe1d3406690f707263e5404f824710c603a417d8553085e053217dcb47168623d417d426b83d206dc3cf87950f421f1c13588eb0fce24242c988e790d621b490d87dd0a6223dc6c947c783d206dc3e3879f07e20ebc0d68863032a1e9a431c2f729960baa3e3c79f0f2a1e8448787c704d7363469c8e5d1b8a38d45a083a10a620aac1a5929704d61f6a3e3c9110e5a0fc447587e712121f1c866886311ce1b941488d8e9223499447587e701522422487c79f07e2242e3b187a6921338dc71d873b1a491d8e0ca924504aa1d8cad949038b264b443e049018392088247fc3e706b2518a47ed647036d23ee03d8bd4825b04b48b248e7869633aa441d2cf09bd06de0ba84b7036e05aa3d8c6f90e890c861b58c2284eb1ec444141b7836e0f6c0a281e90e9a3b2c06788e706420ed411683931ef6038e071827491ef52546a948f58a9a2cda479c0f5026d23b637c80f5275123ae2a9854f165921ee33d866b010d192632480ba864321ec190481d91d60a8c40e47c78f8e0a44475ce610e26371a473c8f518420a8c6fd48df91d62d0a40ecc110e2631423d3c81d05221e9a423c5d3108d1b46a6c92770da121ee14c829d1bf50c8643d8c9e836f0c840db8d0a86430a3419048c9acba230a444c3a102a1211e423938e90931e64a9e481b90362122000c0011091218e6e583351b2521063898c8e8fef5cac5a347e796860bec5a347c79a7e1c4c51445ed8bda02ac0548ac68bdb32e40538b2c894315b43e388e885f72d0439d8adc83d3099c0f482fb094212f472f44a1854a0a446fe8d3d02d22ef41fa84a11cc50e760ca81f085f707a417d8dfd1c72099c152828d1cbe34f42bc8e63168a02a42ae837a85f707a471c826711da2ef41ce8e630bda0f3c5a280a90aba128472f87a30fce33441d2954f052a1f6c62782fb0fda37223f3c3cf045a445c2dd87e703660cbc3ed8151270a0d946c8959903623722250c2a3189e1fb425045ed977a34f42f6828505121e8c6688c4f075a5c14250439d84ce1e6c09482670f360f4c0f48d3d0522576472f41e7811e079a0f4c267095e222442082670fee237c479886311ce0e741528299053e23245b78bd50d4e07a2473c39d0532323c0e18b6e90c7218c47348f38532334a431c0cf054a0a6414f88c910c62f52473c8df11e6239c14c8cb9191e0ce448f48df8af2237a47ac2a5053e3132420c267095e2102479c3bf0772372a445c751257d2106444889f0fee08b494a87f7111256a406783db045a0a9414f82751c6e39845a18c4d038a02a41df8dc7067203423fbc7f704ce12f442048479116211a0dbc2a51a75042608481b68f7304243dc48478212211a424c109109116a608485a88f6304243d84001821200023d9c1090f651fde13388890fee2102473c299158d1fde1f0816b11ce1fdc4798d2507760d3cb618e2a91e757ec3ee8827051a1f5c69f48e7851a2b72420c8411111237e15288c89113237c13384af111212dc133488991ce2224b2f8e2a91132d8444448e784ce12dc5a1826711da239a478d3372525239e54a88e7168e59a456e8ea116061fb447548ed82d2099a475c2a3155d239e3cd812905222b72293c0a90a4d237e46f8b1291cb0f6c0a28677076208b49e6943f2af628cc05882bf2ba6253a470c3c3021603cc9b848dfacbe37c23cbc3d90f2e576246dc5a3213123662d385a323ad232614c8cce90f70a946674841854a0a3469d4321852237ea182c3c1040503860b680e11bfa0c141528e5e860b37f414c828d19a258ec69e426782ea03860708e5b168203346c68ead1c9103860b6826701c20c14ad496cd07a21acc06792cd2d2604a4765827907e209ec1f792c106420e1c17488c911b24fd45b08cb8860b0384133816d10f60f440a287a5060a0eb411685bb019e3b2c463861907ee1ac41c9920d1e26083c06b8eaa860b21042a88ac719a6164cb77955f10da31f41828c8e90f70384133816d0962) (q (ReplayFast.packedGroup 6 0x73ca2496f32d5e01b436a81cf0d9a0fac25a82490afa14dc3d496a90a0509262248067251225b20e7c06d0d9a1b54b578589044a4a24b5080838afa12ac29b937903ba140a036c5891d3a5bcc1f596af075a1304214806d10fa116c22c8689044a3bcc0cb819901061e944bd83ad00de4a742db955d0c2e119cb44929b04921dc2041c4c1085215f4453806f039e255c28593590b6211bc0e3406d8b121304214857d1d3a5bcc1f596af075a24ac036845d010602144d2874d013a4d944d089ab08be4a6c26680dd0a02091cb2a49ab82320b8c4bb49a58afa3a741f583ad0f4a1d3c453821f032a0274123839312ee4a6a036c589098224ac214857d1d3a5bccb57902700da1d340b683eb075a04742168247032a25da216c689043a18bc94e406d885215f474e83eb075a1e943a7806d135601bc10e8195048e0e4c18d842c80db1e943a783eb075a047486f806d044a08744d28633032a255a495c4290a0e23749ac85369113164c435886d243e1f74444892a934306544314999a512268249cc4ad0a29246e49c87dd123524e691187dd1e4e531a444c9992abe222449c406d8f4a026486f806c93574a6c4538393048e08724d4c2b7037125deb2c847f0a0102761f583ad12ee05b4117809d0b0249142a2965926f125460cc8950934f065c4c8934704a926962db8225043a18340ca81db048e141cb67839293474a7449049a1ad8a248611289210439267e112821d0bca4f9a4ccd55f15ce3c9c6ac492b92563c9c0a883a11b3d24fe57c8d81015226622d9c93f0b660a4469b496392c626642b587130eae2b9a4ccc40915f1258e2d98d8a929f0884bad929c925f08544a782548dd7085498f41fba51600340fd45b38ad624fc49782911a461b9467441c1875a0954128867d070e16cc37581c107fd02662b380b5262e026248ed26f123a094a3f9c07b214d07ee3f9812083cb258c0f281fa84c7468c13191c0932f579cb69496b852225aa4cac3a315e9264e0358061044926460cb821e931f08b41d694d124dd26266208c5d16c22ada4afcab3188a11ac62c45e9930e4c7c2f4895e930f01042088974930b16aca084467875a0f44a0781190576119a4c1cfb702d9150e2a1847e8db3256c25094310db126060af816c92ff2aa46148c350da230ca4bec387045e5c3a4bdc16d07d65a3a4bcc0b1015e25de0b683eb06e925d6a3f825492e70654ad9924492e34a24947850692df00349ca47a98b02059c08e87a9044a25b610f819701111ea62c081dd0f52140211dc3c904750756944952d29b60754a9b9628847708ec969496b97d22fc49888bde92cb259481e80d9215d25a684c80d72211259606b80d52055258e0f2906a92bf0634340495b96ce2d5439d8b6292b32fbc2508b62885b11fc2be8705085a012c1c9447f8a8211fc1c9439191ba0e4486b4957899611fc4aad5e3010d10b623f85010a0a10b494d488398061cec6034877855603c495c47c581ea220c2c646ad8aa62592163c0f50b1a0b1c3e2887682931ab40a4446588ca543a4a9c3b1032a0d54b0595a70f0525461188086929f00d498f494d816224423c1c3b1284d16ce3c185b2928b0a94146829f17dd250e290950e927f36fca4a8e56927b03cc719492f925e2cfa49cca8b11d22b4a49ad55f154924ce1468ae0925f2cec9d18ada92572a744748ae48a7b159429e45b38b6616c2494c5530a9a2c42493cdf91ad25b9c58d40fd8e4a03f220cc41904a92496afa825492470ed429784cb0eda1e9c93e49218bca18da380c22d0e01247601f93189237383459385311ae5245e26581b8922b16242604911882a214a0a3c1472d65214e42980af003d243e36a90669217095c12a804305c511565f48b5f08aa311a484c857087523c61a788f091fb239c90048f7832a486247ad2c511a523c61a0834b1a99239e6fb8d670dea358246fc34118112356740813691a70abc196466d8cfa19b4043485390a6007a0f6d1e9234647d40f693208ea70abc3938752919f1bd426d44518da6095a024c45b08a20122466d0dd01aa4422465c11d04460b8c04e4887840a5c2a252c415099a129486b443789961412029c0f500a5081621b820490ff0b048c5485385c611b240ec29117c51bae26586ea8f8f14dc86b4331872e0cc23d3c67b0e0d195e33a92528a8f1a349e4453580ce4cf2264c397077e15ac1a1809488cf0b8c1c9444f84a209542ef947c85f70ccc43f426b8e264c94a4a401ba80e07a40db826b0ec214d406f87e30cea0ebc3a683d107e60bec116801b089e0e4c2f792aa85f7037c0db826b03d223f41d782fb2e0a119c0d88efb11d613241448d3f19d61b9469244c998a215ac2a3446791962b7217dc26b11fa16240f481b701be143c1d783d107e61f8c33a8efb11d60bec23387a7103e113c16e8657045e095426494af001a07540fb47a791ce16342b58e4d1b9613946c9446788ce38ea2a3d21317fd09aea0380df03d206dc1d7874d028a09ac11685bb0a8e033c1854547836e037c3e381e91df616241d7872d0a8e207c287881d240509ae2c487c701be07a40db83af04d61e9c40fc3592cb51f1e0db83d1028a037c0f483af0e9a3d9c05e86130f8e08b447885ba8f8f1f1c06f81b703d20ebcb8287a68f8f16240f480df0a1e06dc40f8f67017a184c1e881451df6) (ReplayFast.packedGroup 6 0x164c43580990f2a256c25094cd17e501160348429009a5bcc1f583f100c20eb4065815f0b2621bc3ea804500ea116c9cb939b2852141c1289673070e0bdc19181a900da04ea022c06100d201340af859310da1f7425696f32e5a162474e84b507d60fc41d6806f0f4a011404f9319269600fc1a68863052206a40a68aa0808b12d4256972d0b2621ac90d85890f4a21b43ee93eb0196125c25184290afa01140238415099a051c28587670e1a59cc12b838701ce0c8c0748049292a55b45f04049956e56446204047896a164c2c487a510da215c9f584ad2e5a10a42be80fd009206940d080470256130c162843b11062f7a162caad07fa2ff2095c5490a161d9c393836e808f10a40ea804681fb001c07f82d312160b148124047886201240d0806d0352448489394252235011621490d70a0e14bc2659673094a01141918727070e21ec12b40458e5616ac3068461008e011478f82f7091a01b4095406f80c201a4026859310da488c25a96f307e24fac2c48e9d092e128c25684290afa0eb43ca83ff12be159c07e87210a9213b4230806f0c71013603484ad096a10a403096f305c60134b7983eb07e201841d69405281e3edc01c8035006e041c12882f7091902662128098809b01a425684b508525bcc030804d05c707e42c9886b10da487c90d922305c61e5404c42e392b612845f997452d7e54a438681070a8d02660fc895908aa0b8c2508be701322fc2171cb5d16ca026632c96f8809b162474e8069095a12d42be96f307d60184a078fb709e6027c026887d09de164cb96886d0fba0b8c04c8795069a114c2048aa10e762ada229cc492abe303a1a6cab308123112171d36507e221f408383ad0b1200fc22985b8809b5bcc1f5940f023a04640838fb70afa162474e842907e20eb42ce837505c611c40e393590e0a14bc23f804d08c20d3497d404d809a03f22cec3f1075a162401e8041007e11842ce85b98f4a218c246459d87d60fc4b008639069a1232279d6f307d6503c0838fb700d212b41f88061075a114424681a104aa094433295b2891b164c43787d500da06a409b445389f21e541ff8567092a13ca228d40f02320dd423888ca835f177cb7840e7870e039c171400582be001207ec8bf130e500498f406f869a25aa035cc5d20a62ada034d6f300c201bc04780bf009616242be849701fa1e7c3ca863f09823e542b280970162051c20a801f00d60fc4833806881fb01bc24e96f300c2023c1d6858907e2114c3d2859d0da612c40d7915701fa01ac48741af8b121e9436a86d307d60fc405f83ad02be559cb39890f12fe01f40dc809f08a209541c3942f064601b40d74453ade601bc25185890f320ffc8f6871b0e4219b4a038439893a15f40af85150f6a140c20a80b1124901a60fc86d8800b00141d688b32c9601a426e915726565342216ceb52ce6559a1c8cc591566536461e41c18b5e1902037c061011e01ba07ed49d2ad20702037c0612de616241f883eb00de1e643cf859d0d9a12c407e890f1d6a41cc04140fdaad203f4a4e81c18b2221b491181c12a6a2fc42508b6483832f7c2508b5681fb503c7db897f020e164c43787d500da3ba2037c06f23d901b61a0834b17e901862c4816d0b1201b407e96f307d65abc0af81c1072212d403041b98b261f3406d406180c202240cb803504aa19c40dc4391838201b40af858901fa0184b5784b50112065c01a82550d9e2644b2a842c838301b40af96f30b1203f403083eb2d5e0eb40e0843901120e4421cc197006a094412a83872ba20c8c3d281cd0cf6073a0e0c0fd0b125bccb57806d02be070404283eb0723114c266845b072107060308089032e00d412a848d03825944216d2892acd07064d3899108564984ab341b983821c7c39381b88383559c193842b135103f603696f32d5e16240e084b101f90926265872a81fb05b407e842d049103f61248e9d0a2a05b4025811f01fa1e942b2867f062f4bac252424982da092428a87308383070425a8589038201b4b7996af062e05b4216ce9d023e16041f58429019610b422984cd0cb6435c28580ff10fa1c7c779834d0ea510b608f858107d60eb400381970d1208743178633039e1004445887b0b72585c3d243178b1205b4b7996af038201b4124c8b30b0210b41f5842908a6133486b850b1dfe116411241c1809601b4b5796f30b123a7428a8915038205b421c83ad062e09243cf87a886df073c12b4249832e1a24124862d122d0c5e034815f25ce455c18b86cf04490706b7989150f3e162428a8e9d009601b41f596af075a22cc0e0836f0f53159c2524505832a0bdc922436f8872594c2ce836f12ae11fc316899325cd0dbe2be850506de58549ae4731933222cc2838eff044a183449045b79c8e14c46cf42498afa435c282842b0e3e06e20e0c003032e1a24b9d821c80db16244c1806c813b15f4b0b87250e6101beb79858912f21454813406d80da5bcc2c4806f0382116c224808512f202720e0c06f00da5bccb57858912f214540e086770daa4bac124809c838325e44bd83ad25de4f4c0cb92eb0dd219fc17b87a50d0e0702037c06d095a01ba216c003032e10b2037c06d096201b4b578589133215f4b41899f26b2185c4d1806f2acd117e571882f15a101b62c4898300d9073e1c38231064e1c7c043406d8b12)))) (q (q (ReplayFast.packedGroup 6 0x19d425a969f0b121274ab3870d0b2621b43ee9223040a3dfc1b183c507921d7c6804205840a3b5c2db420596a6194457c41f7808e12d4b7980450b120eb440f970503aa057c02380352a4e1274ab3870d03ee5a7c1028f7f078a0f2456983fd19c108162c48515041601f484c41f7abae1f8a0f6d69f156e31741028f2683ab5bcc02283ad07a216040b3810707e6075403a832f04b2164a0eac047008a12d42c481ec809b1c7c393804c837309242834047808a03f401a858903aa02fc0af804700ea130422e845b086223742978541094a00e40dc918b23fe481c8fa404783aa057c02296f3075a0f441f98581006a549c2c4849d098210c411a81f7047630ec07f82f1008d08ee0d082cf05b654c420a41f782be10c424e858103ee0bc40d880ff008f011c151807b209e0a2469980f315c1011e270859310da488c02381a9124644bc28593512ce6447a0fbd52d0476165c22c81f684775cb410284530b2621b43ee8409069a0a445504235ade607540af858909825cb424e80cb008a0eb41e883f3065e160407e80352a4e5c1440f82350476065c20a84cd0a16164c386886b10da21bc90d87dd0f7e16cc12382910e7e1d0c37c86bd127e124467042478b2621bc3df886d0fba5cb439f86f9127e557c6ab423bae5a088477f929d0a1616ac2c984c3124621ac436897524361f7442b9223013e16cc204845f11da0a4457a42358c5e1164319895711b907962a9955e83ab5bcc1e88045006a16240e38fb708e20dd426084930862075422e845b010a589c0f241d5806a16240e380452de613041e8847106ea16040b38fb7075a0fcca938965007e08ec0ea8965013e25a422c823484775cb40228965013e16242608107065e5bcc01a9527075a207c11d81dd0b2621ac436886f24361f743ea8139026e16cc06b80f512c6444211dc22108b225a2102d06d015207ee49a8ab6808f5cb44af80470e76262201ac4a3006900161e687510e3e0014ab34147875a24ba020c8b30952010428a84cb21ad0106254889b1166559a01ac0452de60eb42c4965b006a260c1ae80412816586c36592fa808300d42c480452de60eb4b2d8041011e10c422d930509360792020c49b006a162402296f3075a596c07e8147130607541ae81fb2cc61a6434f84b50d8e08ec129931f070e00f402082ed030608142cb897e83f7051c01a8589008a5bcc1d6965b01fa0d740fd823b87ce0b620fdc0350b120114b7983ad2cb60d740ea84c1028e027c24d81fb046b5cb42cb859308a621b43ee8409156e08ec55041fb8afa0eb41e9878b0d5209cc0b6961f02ce17a427c8460828f01144b24035806a1b2cb7983ad008a5c1411a800d006a452404f8589103e596c2be80fd096a126c24a86c7272a28cc4a78199048e4ab424484cb0a92152c51983ad2e0a23fc3f18205028d00d62c480452de60eb4b2d84c1006a182c10b863304ee1ad4077c2312b8100d611a849b0b12130400696f3008a0eb440f97050afa03f401a824f0496253c22d81fb26ae03bc44d89230a0107ee1d6874f07a625dc0b640358936162411a800d013e5bcc02283ad103e5c14b2d857d01fa28cc01a894f007e066413b93571136119c0fd850b2e5a248c444427787a620f201ac0350dd508d6b79858904ee1b1c1d6825704aa0e040cb823484ef162402296f3075a596c13b860b042e06bc1288381046209cc35a4277ade60eb402297050b12596c2be84c104ee05b41f3816708a204740cb894e84ef0eb410a808504a20e0411ac45102d907e61e6888a83db14544b441e583da44220edc4290a150746aae876a818b074406281db0725053611683ad1239051e48d840a82571864a8e885281fb008c32180618ca63e1a022d6f3008a08b41d6858902da265c7658061023a0464374891081cf15f446386190d62444c99f850a818b0adc0e9827680db074430c4061808a5bcc1f8800b0b123a74030857d079e08b41d6963b132e033caf38ecb1d221e9423f81070d1a1d3406e9659055201b4382972d0b2621b443787dd0faa116c22c8689030e065c228809f00de02742048b0b15ce15ac969834b06c60b1a04ed55f127e02661a088f280df164c43687dd2e5a01bcaaf8b0107fa3542037ce331b1614c459f406d808a1624b1d84c080d31be45db4061808a08b411a9406809b0c344aa40458b1201a425a806d0f4a0114b7983eb07e2018404c816d2de61d342c48e9d000a0eb4065806f009a116c22c90672ce643640ec955d00f60d4483c80c520f9013625a842921ae141c29784cb2ce61c9c026887b20ce4e643b840998b1201a402296f307d60fc4030816d281e3edc08e806f83aa0134833845900f60d4483b406dade61e5403484b5008a01b425183ff0e1a0d442c982a3051221bc699890d1a8d01b603080692de60fc41f580450f2a01bc2c4807b06a201b404c809d0e4a116c22c916720fa41e434380c58e6a41ea036c983096a15f40ea963d00d9026625a81d51256116c22c906680df162474e874f095a12d42be96f30ace01bc2518497019603141ff81470a92007cb39872109da01348338639034a0792037c4b50afa3bac7db811d03aa0134036d0672c0218e42f2845903c9013622e94290c7501262a98756808f2a845f894a317d10116026849700d212b425a84290afa5bcc030804503f2) (q (ReplayFast.packedGroup 6 0x24d210ad65b07b630ec07f90bd0e8e43044c08965041e08541f4856083ab153c2c9886d10e21f743e581d5159e119c66541d58a9e0c340548ef92522119c1b2874703aa3232246c4f3000a148c2b580550b2621b43ee9223062e1234a858b528a47153c2c8886d0fba0c5c43393331612557c5a94317862e43d2279d4072bce024a10fc3570c8d07de10f81f689df15ac1df813e89db0d64b6444dd8d1a5532267d39b2d7513361f8962c895302ac55e44a1838a4ed47bd40c5804e031224bd3852666321224ac57f1091119e05480f30092102429185210fc21f7c42788590902119c26d448d9e4e4ccc66f448982160d0444744678ca6119a216ca9f158a1f1455d4093885a5c640498005085a319c2c9886d0fba553c56c447f98ce555c56c44558aa6240c59842418aa6152cb4f8241166910b60498005085a0a142a68cb6885b024c002842d050a1152233c6ed2e4111561488cbc88a315ac1fc8ba8885b5bcc049842c88774e1463c4439aa1e49dc7f9442d800a591c2168285198110b6142856b000a1624561955f24e655b46458c790e1a058c08f816c885354d457643ff823e058a1f5c35904490dbe9398a90869b1e7c3cc8e4685c7339c9c28ad88127024c171834d06de02ac125829d1a8d092e2a7824a86df0d341718005012631bc63886590b2621b491192f70dea31a21a6c09305c60a14002834d0b2621b43ee836f159909d613a8628869b164c43687dd24465364565865925ee1bd456242e3869a001404996f307d6591c21282e287d7024c002834d0ad60e34aab83e790ce2b8a1c6cab90da231c21b7c0a906bb1024664434dade6591c04994070b2621b43ee8005069a0a1487a434d8b2621b42a7956d0e1a0d341428316869b047c0b18285069a2b343728c82869b488c3ee94d92a6a2aea18bc54f061a1b44aaf8c94861b557c55e42e39a96542c639426d885205e2135c3a9132903be2c9886d15ca03bc1fe83ab19e503be9118d4b15ca542ca9a8c730dc233ca052c54f08be0ff4678876919dd024e17185890a2a5bcc04982e3014a09ac00280b90f3e1d342a785891ff643740b6805507a255b41e492d30e1a1a341868fb7281e442415c826d0a5e03bc8d1430d893a2604ab3426bade602943cf82e30b12001413580b90a2a4372176c34b099d0b8e25a80a482f3486c90f857d299a5afc89f853f0e0502962a780a50ad6164443687dd000a0bb40bc826b053a0b8a176c0050a9e02942b5859110da1f7439d92a7050a2b2c2048cc6814b164c43687dd000a024c02a80ed01490b8e55c840918d109ae05480ab157105e6570955718dd03b6142829119b9029669b840915c9024eb7980932c8e2452049d4072de656fc86f800501720014218857f0f2a0f4c3c592db0946098427c810709c2164c43787d50f1a468c86e910902f2017c44680931076029405580a901a61ecc56280ed026907561e2826a81f31be407c41b5836a075216dc3a110ed0b661e684dc85a7177c35c4277878a09da167c3b50cad0b1e3aa81e88037001400d42c5845a3dea15cc57d1295040e1e0810284ef04444a04273868222f212cca91003a2ec2127c79102fa0ecc12781830a5e1dac33781e10b6256ba04ac55307360252127c3b303061db2125c8672a16197c29188b684930ce400c424781e603c46b0421f8aa6164c435886d24361f7410f8def0477557c6d1421fa666087ca4a8ca6846b326c7f98de4843f321c57d41f783ee2c6a104c3b30dfe1daa102c09f081107deaaf8afa83ab0754687829d18c507561488285194506d6152828d053231ba0a3c57d296504ae10f94350449031611680c480c3008c030838c81df15f404ed289013a435a073c60f0a0102769449716808f0eb440f4045a55a47e412940258c0e0092020ca33296d00162c4816d000a58ec2c4816d000a265c02096f3008a00142dd85892e460d641d6822d0dd2497c1e788c70c3204ac30b8209057203bc0434041800a01040679406808300140208997280d0106b7980050c32011409480fd0b760f3c11683ad1ef60d64107847f122a10a402080e72b020e4a020d6f3075a001430c80450b760824959809f041e0d641168f7b118e04a407e832f079e3b2c083847f0afa560424a85490a96164c436886f00de1f743ea809d081204dc07a8ae6800b01040028047095a023a023d407008a5bcc00284ad0b1214541e88147008e122c21c41478b02059c4b28119023a2532020c005095a16240b68589000a012c02296f30a2a0eb4b8281471166077c06589710082127421c95670cfa121435c91ff234647a48eb91f508665092020ce9d0a2a0eb4b8288b30952010486b82770a5e19f418b4147a80e001425685892de601142be83d102ce046408e851510a602c44664047a132036486e403580c61f1a002c58902da011c25a81d502be011cb798589000a1d84297849d0a2a435a002c0452de6051c047858903aa057c21683ad07a20fcc19780352a4e5a7c00281b10476164c24e886d10de559c3ee87bf0e1a06d47bf83c507922f8467a86270e8506d60f681b50b2d0016b798045028e16240ea815f008e0eb41e883f3065e03f401a8c3b093a559c002870d0e4e0cfc2c986d710de187cb94414783aa057c02380452de60eb41e883f3065e00d4a9385892e0a207c0fb81470ca6) (ReplayFast.packedGroup 6 0xc2c05c9407067a13cc1c684a9157a048c14e8b0682471e7c3968122871b153c2b5858f017216241c6842d052a21ac90d88652cca1a3414e8ab309de2b82216c54f0ad6163c435921b15961cec55c80cf15720a8c43284dd153d0e361d7879f2e0a0e34055829521ba50b4815807d096a2aa21c6c54f075e1e7cb82856b036210b21aec4cd0a9e15ac2c7886b2436400c185835d071a1142291c24b159912361428aca871b1334185838d0ad6153c2c7886b243616242468acd052a219455a868d09df087c4c0954c891b15ac43383e7adb22b121c6c56b0a9e163c435921b2cca15ac1f3838c88730a14566435d8a9e15ac2c7886d0fba02a4368955706b90c2e277940707a2051419e830b045a03741fbc0cf07ee3b2a0a6c8c70e7205340e9887a86171334185856b0a9e162c435921b200621b43ee84390a8e02a42048dbf0e7633e221cd407099a0c2c277854f0e9a0eb42c484f30a461cec2468ad106a64a844be84390ac31d8c023448d8ad6162c43787bf10d6486c24645238ad6162c435921b2cca2b82277c4cd0ad6153c2c5886b2436400c18594070a46159c2b084ef161115862b5854f0b1621ac90d900310da1b4458386590ac1159e2a785470da2374c39d8d008a8f2c1c39d8ad28a471334185940707a2151c2914561a44615ac2a7875f06c6049c3bf45478ad6153c2c5886b24360eb42c487a509e65c1429f8b4f05462ad221cc2a315410c2e266833d0b120c2c048879f0b121cb4287954081230eb43cf965b0fc619d40d897050a1e572c07f822f227206a403d9099295e024412a430b899a501c19e830b2c7610e229fc22d29a621941b1868d00ba09ec329814c887315ac2a7858b10d6486c2a784ef08710c2e1d69407028a1624291822d03f20c2c338833f057e074c39c430b845a0eb40a28a33029a231c18586cd2cb5148e2b584cd0a9e162c436922310d6486c27985230362599422f45238ad6162c436886b243621bc3ea9223075a0fc4388966508be2b8c157806509ff1bb4a74937f01d25a6455044fd84ae09541c3822f032e14cc19344f38ad6153c2c584ef90da21ac90d87dd092a3be2266d4070ad6153c19e858901be17dc00d886d017217b43ee84cd098213bc39d84f3019e259422d90dc89e731ac9998adc89df2d0caab8cce899b17dc43687dd0036037c266856b0e5a43943fb95571081133606f801b03d20ebcb8284cd2c3a40aa266c8fb00f64ccc557449586c6534a246c71110ca0d2c35e8742880706544b9840305d5119e376827288a32c244338abc88770f2c4c64439aabe2b4cb328b0288230a94722433d810a5bca12cd3851abd09065878def193637942b58438842b154cb8d41c784b22e5a049c07b067a04e2042c093042a501c0e38589010a09020e3c093280e08540e3843b000a10442a9829d158510462b580052bce104221dc56b000a1082214d54f19791086598955719790dbe5489385170108560498495042a090600281c7198209041b74215842a00140e3856b08420ebcb9684112e5a164443687dd03625c141a6955715da2aac3e28b2a884315ac10a8005038e5a7c21081b1082110862c9886d24461f74b4f834d2aae10a4599434d88762b0a10ac005012612540e3821519820d342a8836f8b2621b43ee954f166908563cf969f0ad608540028093038e0dbc208c4112aae5c7a208d55f19150dbe2b5969f0b2221ac90d886d023e0fbc1f8821f054e555c14a8aaa854f488c65f8ac32a6a229463c4215800a024c24a81c7042a33041a68bb1074e15b41fc8e32842b15ac0e3879f0126164c435921f042a1544b6e92e1099a36e210ac1c70f3e15ac2c9886b243e001435b809304ba0a9c10a92e106dd0a9e43581c7000a1e7c04984cd054d0dbe6dc89f30bfe322a153cbaf0842114210ad55f171907561b78b80838f501c049858903aa021410a8092810b160476582a7259a1acc06781c70232047427f84f909fa13042378471003e16c4042868b2a95021620880850c6611821f1c341060d085624a96f283ab075410a83e3053200141528cdc87c7075414c81d50a9e15ac2c8886d0fba085400295fb04df0a94565421583aa0a640ea84f3000a085464b8339280e024c2c9886f0faa3b2c25a81071dd232d210ac4f30a9e075414c85f710de1f544358811077e0014049940709de0d941f18ecb096a59dc08381b31dd20c0464441d583aa162410a8175280e024c1378823053a2d42137c54f0ad617dcaab886b24360a5414e856b1566557c2468b06842b08540ea858902ea00141378055159e164c43687dd062f1024665426f800a1d3404994070a9e16242fb886b10da486c3ee884b04de148c0548ef908ce12041b1846325a61a3418b45238ad60a8c1868a9f091b047c10f44678bee21b43ee854f1df20d8c1f4c6bb25a509be56583fd2abe32041378c92862f033c0e3426f828a3edc08f82d904de20ca125c29d169d08560ea85890f4a00142d694070a9e024c05c82150156092c870865d2bce374caaf8e6a842b0014a0380932bce10bc18b41f786820e7c15580f52db507562468005017213cca03858101260f6c2a7858903ee0ebc3cf965b065e07541f48055052a164c43688710fba1f2c999821506b22ada1f4c5892cb6153c2b5859110da21c43ee87cb266602ac14a821506b2))) (q (ReplayFast.packedGroup 6 0x485400e893c892f007471d43eb88ca38aa0f9d72d03e50e3624b87da859f029c645423baa9e32fa0f9c047280e14b416781f30e9a4164435921b071a37bc11d9665055e341c2e28240871b4164435921b008e1e7c1c68b35200606c457f438d8f3e416443688570fba21ac90d8569008e0e34719893d2aae48fc4cd8cc0871b0cf42c4850f0f3e0ecc023871129a6599490183630e5a470c1a996c91a4507ce167905910d621b490d87dd244607cc6f78b0f1bda59947938ed71a0e027c329943f0be6326a0f9c1f3166a2ccc38880650dea2caa0f9d05910de1efc3ea886d24461f74435881124360e34723916d245603a437688751b76044438a834102720c1c3a18075036607cc30f83eb20d90e3691187dd2006534cb328363029e0544074809f071a36e469586bf0d850e3602e922b0ca61bb443a8cf7287e17cc64542cf8a72416443687dd059e13a212cc259161d0b3e82c886b2436534c1b1966510da215c3ee8569059e2bb41c68b2a859f4e140a8955719ce027c1678c788a734164435886d24361f749118547270a36046bf9665075214e46af4547966614245764539a70a05446bf8ce7013e3b5c329926f0be60d32296c047067a38ec19e8047165a15ac2c7886d0fba38ac00d85ed081113ce078834b2d1913be59a843b152113a659a93851b01125e42e923c88ef04a4677445181e25a32216c3ad2bc1106e088871924790266b21809887cf03cc1c5435d86f20fca182c35520a9092e1da824a84c30f7c0a283b5055e578c2288be884970abcaf18450814b0ec49504047ade6153c0239407014a0be42b4858d10d621741ef833d0b1202e4125879500263d9c287870d21ba098405580a9020e176c562424b808e591c05282f90ad2153c2c6886d2446092c42b87dd10d60c14a6c835d19910c161f385228497555ca85824a84e3198c13882372a3e3baa17cc33d0b12098e06f85ed0172143c86e40a5814a5bca0eec111060902960239407014a024600987951ece184c1d683df067a16242878091122a0984b1a843123d2098cad481dc84c7468c987883b24f6098c39795750c3a1b7c20d92e52402475c981913884c7468c17882f90a720c549b4876b0bde098a048c7950fc6024495440a5808e501cad480472c8e153c00d85690b1a21b491187dd10d62044a038477014a125c21684e906c60d941f68ad2892f3be494894d906c60d9407483ed09ba340223bc0472c8e153c00d85690b1a21bc3ea886d0fba501c23b849709d2437c1488b07022201241a08139072201d41ac94ea89d30eb42a7801b0ad2163443692230e9e06849508353099a13744be86ed01d21ef439e8b3c892f591c2a7801b0ad216344368291092d11de02396470a9e006c2b4858d10da1f744358811280e3be494894d906c60d94074847709ba0a441f68dd289bb0eb426e44778a9e006c2b4858d10da1f74a6c829108ed13760d08353283113361d681a106a64fc2254c07b2bb5125e91187dd08ee54d457a44779b3654345a74451855e0f641aa84508347488c3ee87d8834306543a783b1254208bc1ec82af028a578c0d181a1070a14cca4d88f51dd511469bf81830e46073495e442d95c64fb457043838e9e1a943cc95e10f120e0c99b435d827a13148e1840901e60d721c6c6f929b90da640883ec862f0abc1aa819505ca5ab49bf42dd876208b42ca85c48247065495940ef8e221dd2035c29d194d011eb798123008d01260888092808f0cf402380b900aa01ac037882319a615a40248cca80df2d4414e8ace80d701542c4806b075601bc5a38acf0ad2219c14a8b53156e1e7c40f406f885e4ccc18b406b8b1201ac5a38af9159e142414a8b530c2a0ebc3cf970516161cb438a90e480d7153c2178496808f01bc2a7801b0ad2163443787d510da1f744358811075a162402380ef00d60b741c68b0b156e0da41c5438d875a3be4948836306ca03a41f68c19103e0d644d04369903e0d6407489a085bb01ec1a8813902220a8c6ea406b8a9e15a42c6886f0faa21b43ee886b10ba204403582dd15f22c2c155834b02221c5418383ed1dd213a41e0883885bb3be4298836306ca0fb46ad40ef808e01bc2a7801b0ad2163443787bf0faa21b43ee83ad067a16240778353055e0b741b4881f0ac225f4a604369956e4a440798c4885bb01ecb4c835101d204e443a81070dda556c0b140ef8a9e006c2b4858d10da1f742c4806b0c2a05b4a5e80ef15ca07b61488b5081df14c46ce829119e501ae077853105463672023c06f0a9e006c2b4858d10da1f744358811075a16243d28369008e01ac1c681ed01df0a8c5a8406b86a60abc035807b0f1d01bea0383d10a9e006c2b4858d10e21f2c43688570fba0eb419e858901de1e7c33a87610fc6596c287852d012201bc16e82df04aa4c7c89c809f0c3a1d1c8b2406f80de1314476893e81df153c00d85690b1a21bc3ea886d0fba21ac408858906d203bc1c68b0b02220e2c074842d012607b2216c3ad103e0d643698782871b3be4a6c836306ca0fb46eb40ef8036153c2b4858d10da1f741b49223075a0d4c35f82af01de0a240358953032a4dfc32982e50dda03a43ad929116a50da61b48b530a122be21b4d4d90b6d0d7626c836908ed064e40284df03250c2e38c94f282470d74266854f0ad6163c435921b2006) (q (ReplayFast.packedGroup 6 0x263a0d1c1cd030505f63898648827f43dca724127876a19ec3644123819e174204ac3b1024502462289384811713cc9c2402980025bca009c519245900060458001003a1e541d980470b125cb4a038f670e1a004c014856920b20444435886f10ba1f5491e8049103e30da014c01b05f1004e023833d00020074a0380131b662bfc2b495570122322a000d6f30b120cf4133808b0026011cb4f905910da21bc3ee87d50f7e02540008b33009208ec0938c3e8003162419e8267008e004c045809502225a7c82c886f0f7e1f5443588110002012438a83410e862aac18381390c3e0d640d992268003011c009808b0b120cf41338095027e0d04b4f905910da488c91586ed1dae174c32987dd22da03ac0748f270052027c088886f0f7e1f5443588110ad204e40be96e508421c5437787432aae028403b8655060e17f44c5800082fb5a7c82c886f0faa044409c886d244648ac76b85d30fba45b40758f2700521efc43588110092028403b839112c21ee432a87150dde1d0c2d485fd060d04fe00e80d99276501a04ad69f20b221b491187dd0ad236e457f95571e4e45b476b922b1916027c07486530dda49bcb728cf705123032045c013008e0cf404580950346011c009833d0b120364133411385f62caa06cd69f20b221bc3ea886d0fba15a42a392731a9e35fc08883411e4e036409c409591e2044c2b4813f1a9e2bb46af83b9012904fe2b4817d055604fc1dc833106d2209209fd273161d044e0d28b2c8117004c19e8047011615a40ea813f02265d340bed27315fd04fe6a7821515d9044e078811315fd022e5968bab1af215b49394013803a011c19e808b280e069c009817d027e2cc41528b0e827f05f42a981c70ad23eec43687dd03c20e6c8e5813f077638bc150829b196e0abc3a785c504c1078643687dd002608d4009817d1bd60abc0a283d90e9e17141258d07051630720bec79102fa02f47b3869d0e3a0e140f08208838f004c0a28de7127638dc1ec82a1053630e41258cb880271d3c1d992a10f2a004c1a98f670c9a1c8c1c28183041217acad941a781160074a038047067a068c0d38b2d15da2c3c2b48397038e0a9459841c7a82a2b641dd972d027d069e2a981a50ad2416443687dd04b24e141cd813f0776339ca0a82a51af906962a98de71af20d3c29d950d01e20eec3ef8d250faa23520d1c01d008e0cf42c487950a1e03fc89c81a115da03d459541a181e203cc6bb40efac8e0072049c2af03420ec40d1408bade65a7c00e8047067a07a482c886d10ae488ca03808b012603bc59981a71586133426e86ed01d248fc59540ef87560abc1a988570fba414c11d84cd09ba1bb4074923f1c61024e15783532d3e024cb238b3081270eac3ee90531c8610b411d408b803a501cb4f833d008e07a482c886d24461f741ec8547270a35fc7938ed7013e194c0458d7d0b960eb493782e305162fec1ab84fd04ae575438e872312a1022e3ee808b0be631e2045c7991ece161c7df8697070a5b343ee8f27013e10b4aea8357062a4f1c0d781a517f63bacb4887f2803b0074023808b1bde03bc208408b808e007459a833d008e007471d808b1b7604442b485531f7621b443787dd0faa1efc9c28d810126555c6208cc1024f0d6423384028117011c00e8b35003a011c19e80ef1c7639142a98fbb10da1f7442b93851b020d4c1578e33127a3fcc91f8cc10dda1afc9bf8d2d05163102013c56b078a1c6418585191efd007600e802701de011c0e381e52e5a4164435921b0f82022c4328241024e341a0f2cdeb11f22cc20e3c027281900760138047067a379c00e8b2c804f0cf402380ef280e009c0e3856b03ca097c28c855306162bfa12fc04720b221ac436921b0fba400c3e08aff19ee534c43283630d1a054474882ce83cb36dc0f28b30838f36cc475955e804f071ca03802701de011c2b5825f0a32154c22a8ad90e22164c435885d1d02139a12fc04704be0ebc3a6856b20b221ac90d885d0f820a9c950834d08fe1c447658107247a2cacaab8cb6869b0d4c1d780470b121afc4be856105462f9a153d05910d6486c3e0886d0fba15ac17188650d1a0a8c06788c7069a555caa68aaa84bf2cc42a98fbb10da1f749c28d7d16623eec435921b0ad6108435f96651a51071e19e80470ad62cb400d95571971009eb4f833d008e03bc0e381e920b221ac90d900310da488c3ee825f054e009c6d1836f1b6d0a9e5998ded239638c2013d2230fba051415387c1034e0dbc58782591a0e326c15792390762009c0d142a79bd60074598425f867a011c07781e920b221ac90d900310da488c3ee825f15fe36e46db8f2710aa3b5c3e0809f1916194c9378cf684bf011c077833d038e07a482c886d0fba21ac90d825f1666390c9c2823b0f8235fc35f8d2a84bf0f44023905910da488c435921b04be1f040d3905910da0fa41d58353055e0a9c005905315b10fa682c886d0fba21ac90d856b069a151c939853f19cd097e3ee8b3108524e141d6825f1af90dbe1df83e92b35071eb4f80ef008e0fac277843b20b22eb45d7886b10da486c3ee922320061f041b78855171a2de45b586bf038d0fae2b58047067a2cb41f58e388617400c088830a83e70a3414c8c6681df5cb40f98047067a125c59680ef1669125e19e804703e6125c82c886d0fba) (ReplayFast.packedGroup 6 0xc1c8a9838b0dda133468040858b12099c2b4808501b25d440bd40ed800a02142c9886d0fba0364aac846b18d1036657086fb1571021663887e715c5012667c804917d1019649d805d12ce02140328cf3003a15acb6b8cf115a211946744065803a1624b6b818f04ce01946a58ae30aa63eec17c886d06c61f748e18d3480cb15442c496d7031e099c82c886d01da19dc032975122f20d4c06c82f680cb154482c886f0faa0eac57280270e222b4c03282af06a613fa076c55120b221b491187dd0ad203b48b6922b01d21bb443a955718c1063eb6b800503da352c571818f18e107b600280ed05f615ac232817baaae31a2076cab915ca2b6c1d3817a81b3009c67c408580ba259c2c48ce31a26007406c808518c603b41068d1081db344c0db871100ca1bd468440858ad6021206ccd130ad600146318085aaae2b5202ec1ed010a0174b7980d900521684002829101d907b6014808500ba161cb79800901b211d40f687e715ed07b637d810995ea597c6c340d981b20176042896700ba006c00281ed040a2be400e85930aa621b442b8109249e1bb48a98d8a840b0f24481820515e907b600d801d051635a457c96d703da367a145c3c905160074b6b834c85172ba4102c55305f10176042805d040a32143f38af8840b15ac4818c812aae2bd202ec08512ce017400e96d71ad231d40c78ae880bb01746cf8af903db597c6c5405d879215ac35b80eb0aa21eac349869100b903ae57b9557190501767bf870f0ad6163c436922301d601740aec6f515dd0426b8480ed0e76367c57c846b1b1503b657a830b1b3503aea55922b1575028e1c691c2814313141384085ade60214076893b0b0e00a405080a301d6137426680e90dda154c004801b021248fc1488e548213006c42b815c81d7028c014801b000a161c234893b1f7621bc3df87d510d6217440880090ad203ac14581091b82305c1ac820482130eac1e081110e2a09cc1c583ed247a1bb407482a9188e0d6417440eb9ba60f9c72a40a3927600a42c3800905222d3a050c55101da24ec042801b0ad2163c43687dd244607b404997511e4e45b49158ed7013e028c05080e901d61bb432996e50ba615a42a8858f10de1f5443588110662195414586ef181e044438a810907c50cc66df8049188907b6042801b0ad215442c780ed2de624ec014858703da1374074886d10ae0024148836483db006c49d81ec84e3044438a84e683db15a42a8858f10de1efc1488b3b160e1bd41394085ade60214076879512760a441428330810b03b4b79893b0756161c05e8f670d520da41a9835904e20214004829103da0a1466d41ed86de597c0f68285198d0dbe24681ed851607b21b4c0ed2de60eac1ef83f286cb2cec0ea8b4e84e3184c1ef814504e10cc65658cdb2cbe331a0f6c59310da488c37d8a9f29462f4a0bdc56b07f103b6076896706ca05ec01496d7066207b21b3c4690e9a05142b285850a92130c1d986a10dda1bf407284d709a2503c2028007267649c2198c17b06ca00a4b6b836706d215341988b3686d31cecab6871116850d9e1b3854d12062cea1b3c73b2ada1c3438983ff160d0d96014829109622c5a171c3411dc508161d5819505c60e1c7ac82b1091e09420bdc17b04090d361e48315862a5c2482c431596e221aa102c205062a00140f48331ad36599218ac59310d621b490d92230f822d3c56586c10dea2cea102c1ed02f712c401440ed81da007202ec56b0aa6163c43687dd2aae53642b585530b1e21b491192d30e9604f41d4805d0eba05ec42340ed92ce12c41a68365062a081400d80ec840b3eec43687dd2ab20d347dd886d0fba1d342c281450522395c66e820508850c560f485531f7621b43ee922310de1f5418a829106cd0bde7dd886d0fba414419882f71bf20d6434d43679c0a337473583a91e4e45b43ae875f013e03a4376865310ea5b946ea804918b50d962a983c9031e4b4cab6868f0e22006c667434d8b0a0514234834d0e9a15942a484c306ce00142398553027a1d2c2b583c9031e0d94969956d0b1e507434886930d1e21b44ce87dd10ae03cc20484db09b2028436d85d910350d361a68367800a03b21a6c0050aa615ac1a6818f08ca0d9639d8cc6869b00142a9873b0fce336a198c3a90aa63eec43692230eba1bb43ee916d01d221bc3ea97511bf2312443a80491b850c562b495568617363cba88d86860f03cc69a42fbacbe34da117c22f08d908362b2867f0962083217cc7111efd0bde66585f3167d0b8e0ca83b105ca4dfc07486ed0f790ace9de914c854f1bdc39f88a111462174911968684c30aac1e087c8826346ec89981312129097e12c88612661013619685e1009909662b7841a82df23043f4816e813309dc088809884770f2c90f921b1e0e5afc05f81072a9a583411d401381e204dc0098090849f188c339401380261f42125c3652499090608583412ead08361d9848682a7054c42d820c84770f54250423586fe0e1c15980c6842b1e441b3824e841b0e84b754209a92253540a941e5898a1dca0f0c55b0cb21bd4af241d5898a233a0e3c3b3002d069e0ca924512e6083417b41a58e961314410414d85560f14af540ddabd61f6a030c07125b2179c3d083af0ac61d341e7822d0b76018406e801105a221ec28d8739029a072415d80072292))))) (q (q (q (ReplayFast.packedGroup 6 0x2604aa3406f92ce10bc014836f0036000449396d72a1a00040374207955a098c55a40c588d24e1a050c0010699024e1528c5a810b0d5c9dc405d845a0f5444582bf045a0f54445926303a6031419f8252808f0284a038047010a5bcc02e82e50ad649cca0396f3010a0174050804715b6014c5714085a80e161400082070ad600742348001003a0284a038047028a024c18a801b0b2221b43ee950d010a0d4c3a68565245d0d4e0508093280e011c56d80f52a1e0d9c43643158142501c02385fb05ee2b6a103d4070142011c0008ae5040e34da050d6f301420174a03970906d20f242b580470b1e21b43ee950d062a006c21c8053050a2b1218ac05d062902862c9940700020074234858506d2011c0a2886b10da486c3ee88570f8254340508b3b00a603d41a9874d0aca1524261890486d3501c023836900a600041bf801b050a332a1bfc001280e011c1b480530bf62cfa1b4d407008e00041b7801b05d20da45a982d719bd0da6000801d0aca1d34a038047028a161423485490986102c000836905d21f7442b950d120a2cfa1b7c0010bf60bdc59f436981ea03c459f436790ae24121b2ca9b0bf62ef21a9d7090e762d3a1a6cbc500a62ee2172c00105ca2b92174c0010aa60ba21a4c3b1032a4abc33693ca867b0a6466d400180025bca17cc2a50532331a024c51523790006a0380492d260002024c0490b0600a2077d12907e2450a024c049008e0cf402480472c8e03bc00d83fd0a4503be02480470bf60bdc59e4049809203bc17c80050a1207a217cc00503d2164c435921f05f217ec4748ae281df03bc19ec4252a6903be2c983fd01de21ac3858ae286631844194430badbe326a183c0f101ea2c4217dc7110edd0be65db82f78ad2543c2a686f9278a5372174c54d167d0b960248d371d5a352a102c71904090b861a587b0827f0e1c09f41d58aae075216cc55922a50b3e2b7953e83f70ebc0fd42b1828a1c02145c04919d908be057822e84e3051425241cf8702073a008c7510021099e3f38a9280ff01fc312843c828f11a40a342638eb2244a12dcb0926222c02106caeb2ab231da103d6e70fba21b44a1877282a70aac19a8152840b232480141fd855e40420fdc79f2d9107b6170825a837302a4167419baabe2c1a016c589005a05b20a8c0d721cd053e11688f70cce0d22071c8bf2e65034e14c8bd8807300e4a5640b383365922016c029096200b2043c62f0c66021a016c2bd009200b42c480d302f605d2016d6f3057a01240678029057a01241ed80d307560fcc0a2802d045a010433e957b018d00b606982bd009206c40168ecb09c24dcca8f861d01662592069c029057a01242c480d32d261eb2069c2bd00923b2c0af82bd00923b2c07182bd009200b427080d306b20eac1579551038a3dec13c823327fe166a069c02d09c20af402480e306b2002c1d583db0c3a547c97280b301a65a4c174934f05ca1624b0787a481c70fc415e80491d9600b415e8049001613842c4850f07560f6c07182af298a2df426794f5204d038e30e8b7d01a70e1c071402dade600b40a8802d09620cf2016c589003600b419e8262805b5bcc1d582bd0092053c0f480df0aca1db4a97817b0dfe1bf406781e90cd2021c2fa858901be143c8848473090a122c8eb90dd005a034c84c808f08ba112421891f523d23dbc02c9360829f0af402480cf03725bcc15e804903da05ec1ed968f023a041c7db801b03f604a42c9814f03fa21bc19787d527c107f60a791c103fa47d4256863e83fb081c0fe90992852462a0fdc5891271053e2c9886d0fba5c240a781fa83db06e415e80490b125a4c3d241b9857a01242c083db028a06e4b4785650e9a11a424c96b10a921ac435584cb0a7a19e404341b9857a033c024418f8372140a0bdc3ab09d9053e0a780f308a5053e0fd814f074a2f2caaf8bdc82a301740f440ef96e61f9c54d40ed8aa6153454940a18aa6153459d40938aa6153456d406588c60ac202ed6d701dd0126a03804780ba0124032804719cd0196032805d009233bc0498cf30ad65bcc2c4859310d6486ca4a82a319c22f7c0508cf10f4a5d4c62f80d9875a5c12050c05d00920194677859310de1efc0498cf30ad62b44aab8c5f0036493c38886ed094e12b4672409380ba0124b798587001233c42a8859310da488c22f94a319d102165728ae115721c5c571404980ba0194b798049003a01240428593003621b442b87dd10d6486c1d580930aa60284157835320a60364a6983632386053c0a88d3501d2027c2b2867f2c0e506206ccd371a961ccc8a940a190da1f74435885d243615a4050802729a6251c67c40a19a6e0284681409395ca2b8456d80270a9a2b4c151831715410216042859310d621b490d87dd012655646398c6918d612548e1409390da215c435885d24360f440a28ae501b22b6c56e856b292a2b8c2a6953f15a61d3408382d9281e0d9c33494c8810b001404280930ad61f9c63940938aa6555c2c78c7318c231a443583ff0d5a486c38692ec810b0014570829d1571012600085870b12002407682670ad202140bd855120b221ac436886f10ba1f7442b92230faa063cba880931e4e45b476b922b013e03a432986ed2dca01220c7cadb098a075413880e909ba2b4a0bdc58700122b8c2a98fbb10da21bc42b87d51a6a) (q (ReplayFast.packedGroup 6 0xdba162c291058911de15580f129cd0fa61a7834b003a0faa03cc25b00f205e2135c3772cf503963a683b325420f5c2bd81450de2158c15785bd0b6a192c32787292196152407284d1064e234c007835503b103ae1f480eb170e09ac084c4a10212366c23b8d7d1df60a64640447781d62e1c1f484a115ea04246cd80a90aba0dec6ce83df08f63204141847689430fa457a81091b361e4c6ce83bf0ffe361a135c1691ac903ae4a483e901d636743cd812919de0a14640826b0512300a135c0eb1b3a0fa43cd81771b3609ac1e98af5075a5c141f98d57065e042cbab8d8680030004b19419f8002067a24bc001218507be00081ee892b00044ae408d80020232184c00106111246000880e891f0004942448d80024a0a243c0011b8912160008c6c88ff00046a1447580023992236c0011c7d11ae0008b4a88d3000467e446780022c12232c0011aa9118e0008db488bf00046d544558002373a229c0011ba111460008e2c889300045d94443800236f221ec0011be510ee0008d3088730004728443180023332217c0011c2d10b60008b408853000472c442580023972210c001174510760008a96883700045c8441180022e12205c001177d10160008e00880700046f443ff800237721fec0011bfd0fee0008c7e87f300046bd43f7800236121f6c0011b190fae0008d6287d300046ca43e78002365a1f1c0011b310f560008cd68777000465d43a7800232821c8c00119a90e360008cc4870b0004600437f80022fb21b7c00117ad0da60008c5486cf0004564436580022c521a9c00116990d360008b22867f0004483431580022cba189c00115e50c360008b3885f7000455842f78002314a174c001185d0b960008d2685c3000456f42d780023502162c0011a190afe0008e3c850300045a4426d8002393a133c0011b99098e0008bc084b7000471042218002399a106c0011c81081e0008e6883f3000466c41d58002387a0d0c0011c45066e0008e0a82f300046b8415b8002346a090c001195d03ae57a80eb01e6361a075c57315ea03ac3ed87df243e1f54b15815b1aae33bc3f69699180503ae0008d9522da4a446cd8d7d0f423bec64080cd874a0a02064d1d3100a4612006c00d2a26033407580c881ef068459a8b0f16662bb43c38b2a81d703ac16240eda3ea475c21991e8801b0b1400680eb875a033c0b540cd8d4e544a04bc3bf0b8500361628097045a003402e8253007e02d202ec6530ce2008c02e400daa260b140e2822d012e00348a49319295e10040cb93d90bbe0882064c22d1ca6494a050c34b002501fe1ee946c80f300045918ead1c2101a60348b830dea2e22034c6f700d101b6000958880a70004ad04047808e311c37b8bfc808f1bd437c8c04805b0004adb40298f5e0012013cf3b25fe075200ec0010199006e0008e84800b03dc000c02d00020014258801c800b001400d80790ad600a4013806d2aae119463d4027800a006c03c856b005211946b082a51b0d006e00280792de6501c0a28001003a154c2b5858f10d621740148047019e3b2c013801b00a6579c256804b00fe13ec062856501d501fe000801d0aa615ac2c7886d0fba00a4b58868d25a612441b191c31aa1014eaab8c7c804f000400e856b0052011c2c484e1004e014c0758ecb020e161423481450e9a15942a484c30e22139a029c0cf028a0fdc30c82b100a63562002c07900522bbc57a80a10052153402380051512579caaf8ae6800b00a42a6800515760a64574856b0b2221c4422886d0fba21ac023971b04da05e4573820d083a1fb403f8aa2814300a403c856b15de15342c8886b10ba487c0238af10dba2a245788aef1d96041c1674079805200046c58af900f211ac6cf4079800200a41748af91b1600742c982d710da321442b801b249e1bb416c406f8242063a036c04700360eb445c8fba80a708b41d681f903a619b4519806d02d900a6029856b24e601bcb8480530ad6163c43692230052557c12d405380de0ff4029402980de5c24050856b0b1e21b43ee950d014215ac037802907f62cf2014c06f0192006cb8480a1099215ac2c7886f0f7e1f54436885710d6486c014847311c601e458c40c980de5c2405084c901da0bec59e406d828a0f5411683ad24de0e4c05880af056a0324036801e81db1384b84856b0b1e21bc3ea886b10ba486c90f804711c6131458c86dd01ea0d9426f8207043e5404aa840a180de014c02385fb03d249cc2b695e70141014e0008b3f00a62d4a037c06f01da0e5c1a183132d2e20aa076c06f0ad600a4131826724e6006c3a585650e9a011c0cd851f0a9a24a459b8b01158a0f3c1d783c505560e7c2c9886b243e2064b15822901da150c0a280c483375bcc01496d700de15ac131826724e6006c186829d0335099e2fd859310d6486c80182f71601098e037856b0b1249ccb20826300de00a415f89292dae164c435886d10de486c42b87d50f7e099a15fc26300de15ac014858f10d621b4437921b10ae1f543df96f32dae099e00d856b005211cc02382bf166e2b1459d82a3155a1fb410f811f04cd0afe00d807981ea137c2b5804706960b8437c85552c5e04dc09d873f0bf2041c03c926b043e0a7454f42638bf65bcc01484e104c65b5c17b8ac5053a2cea131c04700021624116924f2aba568c7bd93a506ae) (ReplayFast.packedGroup 6 0x1a3c17240f9803a0fe4058c46309ca1142057c0dd02ea0eb40578ecb019e08b44cb8119023a08bc374801e815f05d406e80af08fe0a442588474815f0f4400e81450e9a1594927867f028e17bc25682550a2a02c4057822304e20dd206ec03f003a051406e80a707aa0fec1dd874d0aca03141c684c30ee5037601f801d028a03741ea83fb07761d342b283a101e203140a580f90719037614e80dc829b03cc1fb40dd874a00740a280dd096211d4075874d0aca03c4062826d029603e626187df10b203e2099d6d702e903761d2813d007e0074196846d07f203c40a587db291e08343a5801d07f20a64142840305ca579c0fd8463065e053201fc01d08e60374002803f0172040c099817507e2066414e948b01d5066606e803f08e602e4081813302ea00141f8801d29160fea099c03f01ba0a04098c29d04dd040e05480ab04dd00fe06e81d1007e04c409980cf02ea00143ca834b039e040c17084e50875040e0e7810305220a02081c2ab074214c43ed810305220882099c0dd03a200fc0988199039a05d41e8940f020e04ca0e7c267052211a20e6c281033f0a4417041999d9605d4ad488c705621864083868d055206cc099835308ce0f141a587130cc20c02099c55d011504c6002845508d611d419983a101e214c405484770fbe061c3ea82a5080a0f44098940f07e2041c099807500f60da410e819f1232437a098c0cf026100fe0e880dd2bce00fc23a8131852211fa01fcfb7019605d400283f107de047caf383d7003a05140988387056a0adc01f887b08561c9cab385070652073400080ff08b606641a3807b2089066617b829106fd04c63a683f107de11cc1c98323064e505c38f872710f6073c0cc82552cae1a2431984c0825f00140ba95bf0e9a3edc06583f107de047caf383d7028a04bc38f872710f600fc1c995e30646073c35a9417033209549a596570d1204c40edc6330a2900fe1c382b504a6095c01f8414825f3edc065811f2bce0f5c00e8329064e0e1c15a82b7039a3ad496295670a0e116c07f8001224e41340979114839b073443d840083a3037400e83e701d6076caf381d083b70074002846502ea1e541f183c506821c4c0ed8ecb019e231c15881070d1a0aa4992877a83b703ac0e8c2910515037606e801d0626048625a81ef0a4e0fda06ed64103b204f41d08ef901521f6c0e881db01ba115420283d5055611dcb2383d32a66081a06ec47301720e8477c87df0faa1f843e5855d0152523c07883a102423b2c067817503f612d4083832f026601f406b81a108be3ac41e280dc824305d41e8879f075e596c1978365020e04840994365a81e02fc06d812180fa12d4090828502b5076e0e895e702ea076c3cf83af2e0a0d94242829506fd0d96142836e83b711fc14283d483a307641d08ef90fbe1f5407881db009a0d2cb1784b504b501360ba83ad003a1e7c33a87e32cb6074402641db82ea07641d08ef90fbe202c00e858103b6115424b82da83b70eb4b2383a11df21f7c405879f0ec21f8cb2d852f0dda575c19782db0886149cbab845f020e076a0ecd641003a0d9423583af2c8e1e7c1a983eb0cea1f8c00080ff2cb6074402684672bae1c4c90e404dac760f440a28fb7023e5c1406590e9027e076402643eb8f3e0ebc13783eb2e0a120614a82fa87d709bc055839f2c8e0d4c3a5879f075e0f4423382ab06660f1414282e12cb63b2c06786a72cee09ec08381b3258e08a418086d71026194c42587b70a52147c24043d38e961d2410342c5858a0ff21d5c3eb06ca10f4756840484030d5410040dd827a0ccc15580dd27090e261a788de86db46748d084e3229d0afe26e8deb057e4a041d58e4506da36dc1c48e430ae62cc44708e2e86db0afc26e8deb02d22eb41c48e43065a0eac722836d16610e2615f84dd1bd60cb41d58e4502d21e845d68e2f079615cc59880f3091206c46db432d89ba37ac15f83d3020e05a45d6810d021638dc6db8575079a123c72185630f4201c4a9785e707121c1c03089230dbe1b8c285832d0c020c9a247c0eb2dde2cc21e9c0eb0756391426e8deb057e05a45d68b312d7e0e843f487dd238638ba1d5c4dd1bd60afc0b482bf09ba37ac59888d10e1a05dc7218bad075603acb7487db10220bf46db84d91c6e15c408680a0875713746f582bf07560fd469443ab89ba37ac1d583d3091e0a241f9835918791376598848d869e123472283bf0c6a38ba246c4ed1c8613a41cd82bf091a4b8c6db8e2f048213945d684dd01d513b6b2f8e2e89d338dc15f834f11f239149d78bad07be13a47b3870d1c5e57140f28e43038e03aa274c5a7057d13761ef81c6862f03ac07a8b3a81230ec418b40138026145c04844d98f364b8a0a4c14910f5135e2b1888089a3158c43944cf9a3a0a346ef44cd893a3bac456849b2935132e29986c5003d1066b27841886cf0e6c46b426f86ce2afc265826e86cf1334543816906cd092ea46824b114113369d78abf09962b2c1b384cd159e1e6c14881291571133626683670b464ebc55f84cb15963a8455e8ac10c4259a403e8ab90fda023c31f9090899b12cc1b341598ae60f2c94c815883fb0d540fe44cb896e0d9a23bc0f12e1a11da264d6ef003a0a2a16cc85705b1129e6138bf7183e3ab455344a580aa029c59a44a1821a04445c9436f8512))) (q (ReplayFast.packedGroup 6 0xf4c1e2801508fe010c1b987c302964a4404f80a708da18f41ea4043800600741f380152dc211fa00ac207078a0f4c19982ab08d60e840788003002a0f541d68043045202640a587db102209dc070c00901c102661ea809f0152095c248846c80870e8415583d3040e0f1400a83d5027a0dcc13087c3030e052c948809f2c1211b200ac13d014e08acadd400f803a000c195800f0fc61d84376854b002a026420e804308210266b6b810506260c54186964703b20d4c04c842c820b1d842a587e30dda5b5c021812107f1010e93682da802b000c00787610a961f8c37696d70656106c231846508ce110c29880f10fbe216491f8009090d003e007826f08ce003c18980032dae02ac007800306565b5c20e80b9002a08a4115929505c100561cf83330556005432997210dda03fc0008eb305963adc40392330209005619f839f00860a54142824505c2062ca0a83530e26005440381f70619010eb6b831510062044021410585c22064a0a83c506a5010eb2381d906a609dc2164015878a1d2c19982ab2436204440c8203060614940a08143021e1e043d985cc801f05b4001800f08ca5b5c0dc8009090e0824221400f80065b5c00783fb077614c43ed88112c8e00240fc82770861003e001800f2dae0fe499987df0faa05341c5800907d9003e00196d7015602e407895148007000c133812d002a102c0078475000a1e547508220801f04140074015800a0054007812d050203c4001826706660aac3ca956508e9005600182670442003c0f580090851003e00e80ea800705b400482810266007407580f100060bdc007804301f6005400e932d02da057c0a840fb869603aa021c16d001e000c140801d01d604cc07d8175069601f40ea807505ee007407580f102be05440028043007a1a2422c902681f7000c17b8281002b05d400e80eb000a10a400a88c10fba5b9c136401582321e54110856f2cca087c16b400f803a03ac1a58281003a03ac1d089c304d9000e140801d01d603c41a3807b02da04cc00e81df000a59041fe83ef001e000c07d939728520a54144801481f741141448295008600f400ac2d725660e42007c3d7028a077c0998147265a03ec00a800f056a565426583230d5e505c18c8295045a0e420a3c3d703be04cca02904482670474096c12d092904be0ff82cc825b59041fe80050f2a046600e811901d504761f88004823311d4082d6ef050103e62e7827481ef086c31f40ed844e53bc10e40e38df22cf206ec6f70df23952065c3e707f60c4ca7f83f8815702ac0538314819308e425240bd8472040c0538b1c8167180c9e140178012005c05981610b461f1a059c165002f005c00481690b4e168c05e80b307620ed434388fc817b002400b80b3076203fc2d385a3096e44e415280388167005c00480b302be0de425b8169017902ce00484b702d202ca05ec27b036902ce76581b48163040c18580a7161d0166123830715d100862229142802f008400b403981d603c418b40218012169c05e40178042057c2c084ab08e20dd408f8017071e00242d181450b3e0ae40e0846f0b4e05a425b84b3070e12bc209803924fa1a141698e9100b100e608f81c108260474b5a868101624c349e9939500720d6c47890cf225a46c48e4847901ed02c697c91c106b600e44b4409d8826593c3b240218012169c7658169002e167c25984b70b46141c0da823100420414426860d00b1008600b8009095e05a4765940f0b4e032c2cf84b3096e168c1c78271036a08c4010964f0d02177c02cc0ed1de1011635e913c80430084778804525964c32022c0452216499a022c41904aa499c0cb970a80434e54a1940178012160400b85410a8a12ac2d1815f21ad005e00485a3001205141c9858100b2057c2d385070f6a1b9c00b82bb01fe4cdc077401780b2057c004859f04e205141c985070dce12dc25985a7017a033c0658169002e12bc9508971013a0114373872b130a0082022c0e3016201140478886816359c4283409d83da0b440774059801205a400b8145072612bc2c08fb7095614dca07847126f2169c25984b70232047400f831b0dce02f413d809d0e56261430680212d8e5774022808f12c901160599224804301040da4017801216042b18017019e09fc255853708de168c2d385010c36041200bc0090162005c11c81452af64a842b18393095e160427085a30b4e12cc268927d2c3e01140f682d105aa21ec33585f501f212ac29b940f08e24de404e8223030a008406e80c923d2442402c8427107620fc3f8880110d245c49e191868193440c8f080c900b213da07cc15f01df4704096913881bb077c0f34017a542002400b8563095e160406e85a30b4e134493e86ff037e1a140c7815f0319037625b80088163002405884b7001205a40da40b18012158c0a280b10b4e0022058c76d24fa00443d340af86720d0c232402d805a0b12004c0090162007401f801d015d03163aa84972b6102c600e8313015f05d4004875506961bdc07f8001009b1a1c077403facbe0fda004c175009a11ac01f8315026605143a68565018a130c00e8313061a0a042c0800906a602bc23395e7033d02be37c834b078a1c4c17195191146145c484404d807e007406e8175015e11b41fc80f9000a013405840f9803a0fe43cf8795057e083407c95e7025e) (q (ReplayFast.packedGroup 6 0x3452052c0a5017a0a3469040bd8532227c05e95a9014a04b4052964100fe52ec06888e5041503460528e0f2bf61f74413829f017630d40068132817b59040528cb50b4e04a2052c07f014a0a6405e828d18c902f605280bd077e0a641528cb1096232a4454891f02a2059205ec0bd014a0a6465940a581a202f40848d7302862e9403f828d1a3e05f40524143817a04240a280d11ae60a94712828d053e347c61983db029d042603f8109026609242af88270fba06140a141098abe590408487d7104e1f7425e8142821303441528109053e30c40a5c35505cd0346068807f077e0d0c05e86351c2503461df889300fd02f644f8145077e01fc0c28161017a0d3c1bd80d102950586b20807f0e9a0a941df83e129761234267891f02c20cec91c8132830b12bcb204165867204ca097d46703d204bca5d80611c3259a468c415781820f1ca1e815703d2042c9718132814b04cc025822d014a227a0a8c1ef07363be4146804b0fb6486c90f82a5053e03f40a8923924a22f3c2bc81c5196a16fcb3b8b6882c30e6c77c87dd104e0efc14f82a505320a342ae80bb026614ec0a8c179021233945fc8c77297600320a1d5fb2e82066c05e81512976050a0a8d5fb1c1a4144704414b80fe15647044143854a02a424641419ad65b9c704412fa8ce32b2082c07f0282378c1a7812f1c520a7cb778c351aea157c14c8cb5032a0ec40a180e9040204cc08287cf009e4f3c3768653013e4fca0a1c2c3051a194c9e58d20825f068470e807f0282378c0a88143073604bc1a2814b1c1e3bec0538cb4825f05846ba81430342158c1cd834f0fbe1f74405882707ca0dacaf786ed0eda0ed40974161828606842b1839b076605843b68e150dda1564b3391c282c306840a8c79d0259050e0798e14828301fc70e81a1028235d407883a10696050c5d3810d2cfe0bb4498836b0fa638a4404814d926e01c20a1c169034105060d0814102d22e9a0a0c07f1c3a06840868141186a12a43e887d3243e1f74a1183631df212bc7074141821a15c40d0814102f63484a1e87e90fba050c71480710dda0b6470a414382f634841e383590be64dc465a80e9073905061ac81a10f461e847138e2927ea32d4005869b2c063482097c2991969043e05c80bd21790006000814d062502f605e889c80ff04bc547807f1652043c593834d02822c343d083af02862c94a5d826f050a0a5456b8aa92e0a05ec09984bb15d5050e1a68141161a043c59383af0f4201fc5948ea1054604ccb828aa8828301fc594834f1d4204cc0a08b25051e0a6c1508ad702862b020a0c573021e2c9c1a694bb04de0e6414982832b1e2aa456b823b104904be0878b27069a05a458682a505322c94a5d8ac080ff043c593834d02ee2c343c9856300fe2a3c0e5815e80ff043c593834d02ee2c341a78793077a04bc5758397192211044128b2110224b8c099835b0556042c17e8fb10e1a09a403f8ad6825f043c593834d02ee2c341d986f110a22c7c0998ad70b8e2c8410a828f1649043e0878b0d069a04bc0b48a8e825f043c586834d025e2c840a081332cd62ca4468870d0786093458f4141825e2c840878b0d069a050459488d10e1a05445758571021a0d2c1534151821e2c341a6879b036105060979467164104be1a6812f095e2c72097c34d163e0504547810f161a04bc59488d109b21c3409983c30216051e1a086f504961cfa097c34d163e1bd42ab8141151e043c5868ea1026604bc3ad882f0cb22bac59287a3036104be0a08a8f1d4204cc58f86f5021e2c3445a9223028e1f5440587bf03ae0cbc1ab8aeb03761d1455483a3025e04ea0a3c10f161a05045478ea102660f3458f88af244645340eb82a915d60d2c3794141869a043c0b48b0c821f051c0a08b29069a15e4087414182a204cc3bb814702822a3c1a684af163a0a6450c8ac12c762c920a8c141151e054414695e715ad05061468ad7053e2aa40a0829902665524560415196420544594815f02c22a3c146966b15ae04ccaa4829f155105861528b2502be58ec0a3415f853209ba0a8c34d021e15e40a3c28d15ad050eaa48aa882831d5491b81c28267117c09984b71b5904ce099829d191104ce0998da108be05046d787a129763bec6d68061052233d20a0cafd2cbe369a099c1411b5e04cc08283e125f25b0c6d34133854a36b422f85790265050622f8299191252ec1528dac82670a3467a412d854a389a090c1bb22da35ca08ccba520a22e7a087c2a5164904161dc83bf1b61038626482e08143000c1518384803705b400e80e108a6119c2328105079211a40048487003615bc05041058012007423280f106960e84229848729a6230446187dd0faa58140a540e182ea05b4070810f020a002419a842500360444009410f803a0f8c087800f007f007401f410f86821c4c1e2801d0d6e001400483ed0e5a093c088867307e20e14102861f0c4246fc0d9822508b607ba082c16d01c200240f596ef0207037c00786b70009038600e831301bb00241a981eb085902aeb918fb681433b2c08380a08133041cbab406d81ba03aa029c2fb05120b82007c00f02e9010e0368052802b040c05583ba801f0cac001800f0f321e7c131820708aa00741f381eb01c1003e1958003001e11541318f5f000600741f382ab08d60e84078813d040e) (ReplayFast.packedGroup 6 0x28c1d680ab007e0284145822d07060f8c1e5808c814300740ba803f01360f24b2383e2807f02ac051809b02ea007400280a107920f8c3ca803f07cd028600e828b045a029405040ab8146026c00e846507860f141e0841107c656a414540a5ae463dea051c01d07f6026c1b18175014a000c00293f507ce1e541f183cb0792104414580091d960fb4083856f0e22028c1fb40a5ac8e0f8c1e583c507921044232828b096259dc765831103f6032a04dc175003a0cac208803f07ce0ebc04d86b70f3e003cb8283851ebe00241f183ed0e22029414a83fa814b1e7c3f1800101fe143caae93a5226d026e00e803f07ce05d4002879500360f8c195841100120fb42b794d30e22230446187dd10be034414580cf1d96170408382b109ce0fec28c954e811b58ec20840858dee0c4a040c351071101fe3ce95fc80f302040094065a4ce004a022c407002500862b787112a31004e0528013008a029400983ff0042378c3c98dd900f201946ae4079814a004c1ff85630042378c3c984d70dfa071c1d983dd07b20f7c93e8d0502662e542e38ddb042a377c14381491931019605280130042378c03f84e503ca04cc9718dda804301fc00980a50042378403c8ddb1bb21bd4b3a40218026029403c8ddb1bb201fc0428133004232641d292f91019008600980a500422e540468d0505620ffc0428133078a158c03c8ddb0ade15ec03f8dd90ab204f40a98d5d00ca0692046c013014a0ffca5d8ddf00f2376c04281331bb21a3c12f40858e9a004c0528dd900f2376c0108b95028a01fc1ff81e51aba021464c94bb247249a46ef4085802602940108b9500fe37641ff80791bb607946ae874d07664a8415780f307ae15ec2ac82392a9e1f6c3ef885d0faa0b3cb4c81071836059c1aa90110136039411b407980f2004c05285a707fd01e600980a500422e5403c83ff0b46029400983ff1bb201fc079913901fe4d7c9d084d105be4704abf811f25f101e600980a5008b378400980a51bb2597c03f40219292004e0098169002601e43d08045004201fc0dd9291019a050477d8cab2dce31da03cc045004201fc090802100fe5ba4b738e12808b0114010801300fe01e43d08177010a38540798ff3252232d477d8e0e810b004c3d08ea1017901e603f802100f2004c82894d9095e382203cc021002601fc70980f3252212bc7064045804201fc08c8021002601fc3d08b9f01e63fcc5b48efb25222e72010c013004201e40b48b7f002601140bb807902d22e9c49680710dda0ebc3d087df0f7e21643ea87db243601fc5cf80f30ab2136cb428521098e5a645ad817b16ee52e4042970502650216389951106821e043a086930d2203e203cc045075e004c03881770f4200843ed921b243e01e40428d751e0e5afc89f95290dba58ac05f81070e1a1a346b7813324ae231c18f8bf9290e023c9a1827c810b004c02287a100f205dc3ef87d50fb6486c3ee817b010a44fc0eb87130265021603f8e15186a03ccb4c4079802601140bb87a10fba01fc04694bb0156021403c83a51c2a090405ec1b1026502ae022801302ee00843ee8d7502de3392046c013008a05dc01087db243e02346ba957919c90236009804502ee1f7403c8e2705223482042c013008a05dc3ee80791969011600980450f360212022c085002602340228b9f0fb6487c0ab83f51a2d023603f94f7008a00843ef87d50fb6487c03f8d73174a384c0799699186605ec68f957902ae38a2042c04500421f7403f81f5010a597c5cf80791ad9021602280210fba35cc03c8ba4808b05a4009402180421f7c40587d5002601fc046804500e21bb404282db0265021601080130fbe1f54046804502ee04143df808500e21bb40b480ab07960f343a5807f0742202c3ed921f027a03c41a586dd059638641b882b306ae12bc6168297025d02ae2958ba0811b1f9445d924b00fd0116009807f1c360bb4086808c804302143f288bb0fb6486c90f801300fe00843cd87a1249638947148045026605a45d28f07227e54a4a9580bf0e1a1a3468f88c70d4632cc14b8c32808b487c05580128043004c03f87df1016008409984e5026601fc16d86ed0dee01c47094021857a03fc00981bb02d21f7c3ea8021069644b426f835716b5008600982bd0376136404287df0faa1f6c90f80bd00420d2cabc8d1d0276137c3f69736804303fc00981bb008a1a1c0104045a43654a496c80712aba179c31b8044817b0af40dd87e511761f7c3ea807f2496137c7148c35075e5c12042c07f2dda021415e87df0faa06ec07f80bd0d0e0d2c222912906ae137c61940bd857a03fc00981bb0f4652ecb6b810e815758ac046c169174902160428133055601fc1d082bd0fbe202c009833509ca06ec0a68e12810b01fc09982ab06665424b2380130fb6487c70a962b02d22e7a009c01d010a004c03f81792dde01fc0bc80f10d6e096c00783af2dae5c140cd82e9011e02a403d902b209e4524a384085802601fc3cf825b2dde07ba03ccea10179004e00e807900fe07bc002879500360d2c1958421011a03440ad95512e4602ac3868085085e041c00940d18522000a046c2e9011e023431f807b023a41e205ec1d702650296152828d014a590405e84bd1a39029603f80d1026602f4b2080a5051a1e5c68e40d1851a0cec1dc80bd123e)))) (q (q (ReplayFast.packedGroup 6 0x182499a9353205e128c83040cb8c6618c423984c10196086c2f285a320b9032e23986310c661304108821b0bca177c0ef802f0fde1fe42d1808520d608fc02f935301960366251909481a7017c74440d18d421302067c0e502e1032e81a906b20ba21e48424085810a424a05ed1810212418a059c023193501e61a88079027102be37680e08157038c57b40a5a14247bc08491dc810b04248f1407f967a03c4029cd8901e62bda010c07d0271003e0ba816d001e008402980032d9a006a029c00f003a014cad4813080a70c4c01080dd08cd003e0108053001e11ac35b80050f2a006a029c2e10656107400e83130042119c37b80530e2a077440b827280a70024081402182da007e00f82fb0546014c09e963b0005007e004842d06ae008417080cf1d960714aa8801d1ef6046c08b954b04f21c341898233003e0d4c346831d0ade187c3bc88c306965ca2010c25d00fe0084b2380d080ff036403f402186a60024216856f0042000c9d188c30f7e0074189852b0df20c32010c3c9001210b43cf846b014a00740428020814b0d2c00e83128143028400285d50035028600080a501420f9cb3783128143000424b80ff0d0e450c050834b07e20262052c4970872110c1fb80cb29c102861d580af014210e4186844307ee0ee444940a18142119434183128143113422a846b07720b2204cc687000203fc24b9128812f08b41d8957b0691024e2358369009a028203fc2e100bb0a14137404382d60066087817500320a7c14a807b0086034c02e8ca504de03cc1a8969913861f4c1ca87dd00fe4a4405e405dacbe09ba021c019053e02ac021963b0285010e00c807b05460a7c0ba810f01560514021805d012628cc91c80991c06158c15883b5012d0266a5d8d67068e0e844e14093815658ec02e801905460a7c05580430126380a02ec0ab021e051402190510fca22ec02e812324710176055963b021e0ea400c82a3015603ac1a380991d9500660ba810f0156010c00c805d154e029461390510fca22ec059812d0762129a096c22d07ae05141c98123a99e28ca059c2af1d5a2fda052c56305620ed4049809781661dc2049c1230561017600c8175021e02ac02180d3179a2a9c0798ff30fbe1f5402e8c270f3a024c0d5813b097e01f2049c3d7028a0abc1d980e126de060c0e9967680bb043c00c965f154d00660ba810f05320174096801917b9017615280ab028a010c116812f055e1c2491c82dd0562017404f8c591566029404b8092825f05d405582a5021e010c0d4963b156603ac2ac83431d5a31640bf88ab0125043e055810f2c76046202ec3d706fa1d4402e410f821e0a5414f8c9c821f043c60f41238cf6048a087c29917a60464b1d80aa80bb017451940ab825e0a7c1848bc7015652ec1468bf115422054087412f82920c240558bc7183e52ec613965f025d05261848bc7025e02aca5d82891a220ea403d83511386043a021c043096605220a1caa705462c5a040cb11008a2c3a021c35f0086023c2d1808100fa41da021c1430612010cb1b84c082930c24021822d2da205ca0a1c4b101a602ac11696d102d5050687d90ff020a440a09fd0d521a20414869413d890209ba099c29d054a0e9a097caa705122b52096c0d30af22f1a087c10f051a0a7c5f44121962e0a4456a40ab928a02aa08ec06d054a239a069c0d3053e0a8c14a8ca281a7034c14e82a51799034e0698c2482330464152829f188904666fa82a3183d040e1638102807f0fc43d740238776008c66082a503e615e415f4023996e00661df87ff04dd004601f83128017112400c8b9900162ed43d18023176e2a4c08e801116da5bbc5c18359032a069c0f8862b0cee06b2005c023176e00645cc8a93023a00445b696ef17060d6400581208047112400c8b9900222db43d094bb1df601840908bb480230a1400c8b99023a11245bd83cf02322edc2b183af02ee01c496c87a12e0a2ee437686530bce05ec5c780230e0e2e0c54983c505560b6c28e8010823300645cc811d16f611243aa8119176a1e8c0bd8a9300d2573a094c3552b6500665498449054a0a641468bb516da2dec00c8579177104861488b7a823b2d7c08e84b7089104761518bb482334fd4549401988920064a5d812080332edc1df811d02522ea45db83bf02322e3c00c88bb24563b5c3768653123e0cbc19b88c516bd006641687e500323c9c1978337013e069c5af4129895e1122090c2a5176904764498b8282332edc0a5829f16bd02ae08c80ab103904660558c24821f34241448c1e802710fc0094109886a004a082c433002503e620f801281ef189c00940bf8c42004a02ac055017d02ce1bb813e80af015c05940e5888e1332070c4d1003903360e3801c8197155c2af830c811703c4085808b0a2e5d32064c0df036e54bc0f440c788ba03da061c933162d01f603e8012817f032466040ab853e02aa05ec0bd17a20a6460e40bd852a0a7c64d40ab85460a2468740a586a20d3c61240a3843218fa00ac03f01e2005405c834b003a05d407f90b507e242f2050c29507a90136026808c8137038423f404dadae00fc078801d069603fc24b804c811b00fc07880a12b1a1f7c3ea808d013604ea050c54b0abe15743b0846c81370d2c01f408d80fa12d4009405d845a19c402e80c3018d00fe00e81750136) (q (ReplayFast.packedGroup 6 0x194850405fa3ce040484b808f08ae084c10c81df23aa46848c4805f0c12040c3f787f9266a4d4c88384a323f9040e04781df28f2201486d82392b0504068f3810925964752024c6bb009100ae032802a81e3182c00d402ba3ae00ac84c40e780ca480a01fc065007d0396b9782f305ea458a071cca3014e2c5a070c10523e90096056801b0022039a000c0250001037693f8000807f00fc00040318062000206cc8db0001035e23e800081a7136400040d188f60002030c0610001033e46c800081970fd400040c590a2000205ec8d1000101c60388000816f4b6400040b389060002056c575000102962868000814315dc000409b8f26000204cc7a10001024e3cd8000811b05a4000408589720002039c4b7000101962d3800080af166400040518ac60002026c4b30001012e2d28000805f168c000402d88c2019200ec4af0001006e31f80030c6d000600d800102d9006e0ba801d2c8e006a00ec01d02da000405040299bea12dc21e4025876a538c93e887b0dbe10da00fc28d054a351a00ac011066218da008c63f00064982007d35f274100261ef80cc800b042ca90400182ea003c00e80ff0002001400880090a1e0fc41a59122801f0054007801d0002031200ac175003e009400a804d07a900560ba801f2dae023400a402582ea007c11c80252dae0052012c175003a0f9c1a5809306ae0262009c4d50025000e2ef80030c6200a400285a323f5000e0168631005217842f280250006001425785df005d012605b91de805f0014b90840f0c56168c2e5887f238100b631880290bc200142d1920080070124319804b005217942f185df0bc2077c00191dd2416463c01991a50fde1fe4016910d093a128c05291ef2412084ca1c91a6805b077c01680a523de084c8d38609266900b644b81df0936124c9048057234e4aec05691fa800718c4014804907d2177c2f086330bc617940128003006200bc0398631005201241f485df0bc2500c31985e30bca009400181df0426014404d86050be21fbc8f987f903020bcc8af93d3005900be0398631005201241f484af0c6617842ef85e30bca009400181df01660afc23c802f0fde1fe44488085094602f410994372192037487140bd8c6600a431885e10bbe178c2f280250092000c01883e8805f00bc302810921de4314a1b9064816700a42f2807303be1aec05987fb0fe2181487784a3232102ce0398631005201241f484af0c6617842ef85e30bca009400186bb010a128c05b9191286e06bc05990e2810b00a42f2863303be440487781090c0a40f43f7821325ea43cc02f81e3017a4442039c04907d2178c46c4003893a126c0428213257601cc249849b0096000c35d901b23fe02b627583e88007124c00184af281213ac4b4408583be09e405680cb010a45d48d591a9058208fc35d8c6f118a03aa042c0cf01a2180c02b8085037a22b417a911081a3483c88787370302484417988ad22d1033e3fd87fd0fe2225430280dd2321032e8cd90fd23be037444c8056817b16ac2d7936d26d6034a05bd1f10212429204dc5a3231502163018057288a43b2024c6330c62012c01480250bca178c2ef91b123923ebc8be81df0c0a1fbc4488049042641fc08491b52382126c24992bb239a13ac35d80028093466406e91cd0936128c042402d85d60472014c5a7016e18cc01285e10c62000c01481330f2a0122014c0b70c6200a43ca8127005900a62ef863100520eb4364809a8093007424b829d07f60d2c024409b80060a4404d40b78b4e177c2f086310c661e943d683af01a102ce23c8243016502168da919922fa17c487c40518b46468a018c5a3006100fe2d191c0807b0624977403191b62364015c10923d100962ef8631043600ac012803d01ae00c4850403d805618c4018803f004a00f40158211043617940ef907120ca18143f787f900ae126c852403f81ae0096015849d0c6200940189108804b18cc318802b00a200fc108844b093a17942e480310b46144c87790f321da13d411f80252221014624e85df0062443201fc03d00561274108821b0bca177c0ef9031205e40dc30287ef1122126c06e9038807b18c4015849d0062178c10d908301ae43f2018c3f10b4e033c3d6402b8056169c2ef85e10c6218cc001803101a20ebc1da8132806318c401f802b8c6200142f188d90056168c0ed802a805f460c30291ee805718cc01581090422086c2f285df0b5e077c042919d22fe18143f787f900a247948f484a321fe060499a82f10c0e4c8c8f3402b8422086c2f285df0b5e077c015905b20d2421c07086048057084410d8633005600c4a2d906a805700bc10d85e50c661fbc015945b20b900ae10d85df0c6617240ef8033100a18140c8802b0472424c15e90290a2a00f42578101016d00c60ef863304361fe4304933500be4d4c97a80d309c2144406c9034805f084410d85e50bbe178431981df019600c401780bd211641bc84e85d70be24c2c3f7903b0ff24d4c25190a28197411c82190412096017c01985d70be21fbc81687f926a6128c826402f8196084410d85e50bbe16bc0ef905b20d2421c01780e18fde1fe444880dd2112128c8198181266a0bc4303908d2646423a06ec6bb0c8a09943018694819713540188211043617942e481df0196103441888370ff21eec017905700be) (ReplayFast.packedGroup 6 0x4aa010c02901e6038c20487df0faa5a6405787db10ba486c197803b01f60abc01081b7059e5994083901102510086000812b061e07140894007800200a407980e308121f7c3ea9699015e21642ac812b006a13140db8007065e00ec07d830f01de3edc06e81c52c49001e00a8021014a02e486e4003a286012c89a4001809a00040aa8949005a020c001801d08260284078802f0062031c003402d817e00bc01b400180022524016811b009a01f40248ea102a20f341ab87ed0246015408e8099075e0fca024c0b3011e020c07b804880ab3a840a8807d01821fd43868055020e058c09c807f01d50156abc87eb0faa3a840a8807d02b201e409a834b016603a4075820100b900b6016894902aa032c04980bd01a601340918025018213e4b189108805b2524099810d28ce046c06580bd02461c341e38fa302710086042802101f1005603e813a80030004026801d0172252403e80150056015405480a71d42045c6458291017e319c3f68083011e0122015c02f00ca437200ac0b90126005405f8117015200bc86e4015805e0342002c015054a01aa000c04d003a2524000805700fa0554016809f0056012405f811700be03dc3be80c929b21f843ef87cb0faa036c00280c101be1afc06b405f81f601a2024c02f212100ae02b802d00fa020c07880a100361844a2f81670e720404a10815308e202d40cb821d065e0d64034802b00960122016c3ad00c200b400d816700be042c10b808280bf0eb402f8256805b00bc813849d0059015e1d6808f12de015c0308071032e14d403d407192de023c0ef83ad04a20194081802f09a6022a030d2ad0209015e051810a800301344a4807d016e19ec000841700b50006026894900fa02640aa800101b2055401e8024800302dc07e867b00c201c404c874d018601cc02b80008187020c00d955d06b206540f8800f01d901ce017802d018659b406a81408043041c010405180e60482000c42b00a21d3424c8000818725bc09f4073854a030a01ac073006900560398014800f01cc003406980e601a2023c073008d00ce0398032821701cc085410580e6043a01dc073007503c6039810481c701cc07140a180e603c2000c0a10001006e039801a824301cc09040fb80e603ea051c0730145030e03980c2802301cc00840ed80e603b2036c07300d900e60398038803f01cc00f416980e60be20b3c073130905960398e9882c301cc6ea415d80e638120adc0731cd5055e0398e5682a70284255415180e62c1a0a7c0731ba505360398da4829301cc663414780e636fa0a1c0731ca904f60398d32827301cc59d413380e62d0a097c073178504b60398b92825701cc5cd412980e6343a075c07301d5049e0398ca2824b01cc58b412380e62b8208ec073169d046e0398b50823301cc54c411780e60afa084c0731c0502b6039833c813b01cc15280ac808b027402240d180e604248fa40cf87be0342022c045019d044e03981b4809f1f3c02793cf104e1bb4329809f0fba0d84b72406f868201ba07cc085004903be3a6849e80cf019c012403180ca00c204bc3dd012d015e02b84f081cb01cc08c409d80a20272063c073018d03860398c5a81bf01cc60a40d780e62fba064c07318b102ce0398ab2815f01cc612408980e63112030c0d700c1020e039863e80ff155c1a580f5105e22c409d406f828e0d8ca46406780c60234b5b405b80ca0362029c3b30e9a04a4950403780ca47d201ac90509b602bc075401380fa02fc09d80130e8900ce1cd8052804b01bc01a8033004a023c0ef80372ec6083c01780e10936019c9ca91f521ba462c7b187ef0ff247fc8d1805b26a500de0378035006601fc01b8535005e038203fc02f01dd01be0178033011e086c0778033011e086401b853527a24f9401a8033005e47a4067918b2346442443c85f1047208f48fd811721b900ee1a0834f1b4900d6019801d007500ce017807d213100960179164802b337414c8e04800f0054003966d01060054003966d006614dc0124033acda005404780350255001e059808f1fba0224003807f039207140374015811e01ec10d8213002a03c4019807faa72017e03281028067005403d8011003a017c05e801b0b6a03c4019808f0006084c10c821b007a59b4b44807f06da43c40728a2880ff07a406f80c912de0ebc08188348067023c03d80030426086c01e92610651005601e808f00f6000c10d8015036e023c03d82130432086c0ef812500fe45748ad9155228a453c07c80330bba044c3fd87f1033a51d44029161217e08e408bc48b2b05044e04781df263a4cd412e888480ff01fc0db407b805e01ea03fc10d02222e2c152807e80f701940704069857e58fc07540538752380a023c0ff00a601a434380470096450a023c04701d501a6075805301fe1a1c89a8047852233c40898d59008e023403440478d6e03fc02980cb1b3e1fb4023804d0c4601ec047863f2091044e678808d00d23a840658d9e8117022c61f8aab2cbe30da045c35906ae022c5998aed02262bfa045c35706b2023408b8d7f1b72022c5d7411786b2597cb778d76821f520412a410b875a113a084c01101e253b2082c60f003502ae05586f702b9040e1c0835c815b0a346a4406f815a01ba070d1e901c2475a03fc4a11b8e042c5dd405380a60af407a807e8203))) (q (ReplayFast.packedGroup 5 0xa9408c400380060014137829d000a0a640924003803a001c00280030012007c3c282a50032014400681508007000c0038005024a2c445878b190cb21bd4a6f88b50faa210c3df82a3154e004400b805904022bec1a0804d0025005e5888b190dea0494587865929be22d442c82ff0102029489a81652261004609282a3154e03fc0d6809500a1000e0038005036e000c0748011024a2c4458781e1163100460048027003d0026152811c800706dc00380050032000c1008009000e00145888b1915f61c54088806e80130a9409c81510f0a0472001c007000a02ac343800300220162003c0050012001c587801716220ecc02680448013010c00382a5022e005c0b58009000a046c010834f076600fc1aa81512d5606dc0228009000a046c1a7803f06aa054438981450766029407381c100a20a641ed826f045a0ac40ca8095008255ec335823510f6021cb2b89008043001400f401780ca005a00fc2a50271005e00f80ff0022005a00fc0ff00b2019400bc02f227100461528038800f01940038005024a3bec09840079df6057c002c04d00fa016c00b800500fa00744b78065005a00ac0038010802f0014026802d009a05ac07880a1002d004605480a7004602c2003c01b0c220044041802501b200f44778063273a08641eb8325272a09aa002c005003e001c0108299029100868e587e511763cec056401f800a00a4b2f8108800f001c002834f003e03ac34380ff00da00e4b7780150286079489a80a5036d007e0038005003e03948e580f30fca5a6445d8f3b0191007e1a78005004200048e587e511763cec09781450fba209c3eb815b0176007c0a780970019008601981430abe052c0a383b9009e5b8a003c001000a00cc3e987d50fba20a48e18ef9001600a40a18117028a0a3414f87d72dde04f4044815701d6025c0b44005804200a400287d30fba001a002c021005200143ef80078846001a002c001004200a40799699015e001409580cf02ba156442c885f006200d40db80370076013400a4037832a05141da83d7055e047c18280532bc6068a01ac25901220532018c00110b2202c010802901e6001411c80fb01d604ec09b83a11846079427286f90aaa01dc15682cd022a512c0c94021800a0d3c01880eb0042000401c834f0016033c0ab87d7077e20a448f87d5022e12b400a403180620d9c3ff829f020e0edc1df83b9019a02740b081fd01c100c6000834f001600240ab83bf123e001e00e8116800b001c01880eb076605a41a7855901e622ac08980c5000900c61a782990292008619087fe800f00a409383a5000e026c0ae80212eae041c08980011d96) (q (ReplayFast.packedGroup 2 0x40028007001e023c001800d15120d6401f400d80020014005808f00ea000c07989c3002a0ea41d287d3008e2dcc3ee83590812027c28240098002001408c965f025d001e000800f000a002c0478003057a0d2c07a86f90d0e44d489482ef06ae44ec05f811909ca04b2002c08d000700040018005151a) (ReplayFast.packedGroup 1 0x32804d005e01f484c804d011e000c00083af01325c140334001800200140058009000e003c006832f005a006c05196c705d62e24b2f8a88801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39591 : (runProg 6 (evenMask 217) (s39591,get4 s39591 0) p39591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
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
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [12] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h60 h64 h72 h76 h78 h80 h103 h104 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39591 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3506,Z6656,(R u1 Z18 1)⟩,⟨(R u24 Z1006 24),Z4496,(R (R Z7831 u44 44) u64 64),(R u24 Z1006 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5347,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),Z5745,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z161 12),Z3774,(R Z6841 u44 44),(R u12 Z161 12)⟩,⟨(R u24 Z1202 24),Z4731,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z1948 u40 40),Z5439,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2781,Z5978,Z2781,Z2781⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4166 u78 78),(R Z7144 u64 64),(R (R Z509 u76 76) u106 106)⟩,⟨Z1381,(R (R Z5131 u78 78) u106 106),Z1381,Z1381⟩,⟨Z2236,Z5530,Z2236,Z2236⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6144 u44 44),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4322,Z7536,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1490 93),Z5238,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),Z5624,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3237,(R Z6424 u44 44),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R Z6708 u64 64),Z35⟩,⟨(R Z1038 u88 88),Z4552,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1786 u39 39),Z5367,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u60 Z2645 60),Z5781,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u8 Z249 8),Z3858,(R Z6877 u64 64),(R u8 Z249 8)⟩,⟨(R u24 Z1219 24),(R Z5074 u78 78),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5459,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2820,Z6018,Z2820,Z2820⟩⟩,⟨⟨(R Z559 u76 76),Z4190,Z7239,(R Z559 u76 76)⟩,⟨Z1406,(R Z5151 u78 78),Z1406,Z1406⟩,⟨(R u45 Z2302 45),Z5550,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3042,Z6200,Z3042,Z3042⟩⟩,⟨⟨Z926,Z4356,(R Z7616 u44 44),Z926⟩,⟨(R u29 Z1506 29),Z5271,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u104 Z2478 104),Z5653,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3306,Z6516,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,Z6750,(R u65 Z68 65)⟩,⟨(R u24 Z1111 24),Z4608,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u104 Z1845 104),Z5389,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2680 u124 124),Z5810,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u8 Z308 8),Z3882,(R Z6931 u64 64),(R u8 Z308 8)⟩,⟨Z1322,(R Z5092 u78 78),Z1322,Z1322⟩,⟨(R u104 (R Z2082 u72 72) 104),Z5480,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6050,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4240,(R Z7289 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5178 u78 78),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2323 109),Z5577,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 (R Z3076 u44 44) 60),(R Z6268 u44 44),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨Z960,Z4402,(R (R Z7717 u44 44) u64 64),Z960⟩,⟨(R u29 Z1564 29),Z5305,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),(R Z5691 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3335,Z6548,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,Z6802,(R u65 Z115 65)⟩,⟨(R u24 Z1152 24),Z4678,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1868,Z5419,Z1868,Z1868⟩,⟨Z2756,Z5859,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z441 65),(R Z4139 u78 78),(R Z7030 u64 64),(R u65 Z441 65)⟩,⟨Z1352,(R Z5111 u78 78),Z1352,Z1352⟩,⟨Z2189,Z5509,Z2189,Z2189⟩,⟨(R u113 Z2927 113),Z6092,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z756 80),Z4277,(R Z7378 u44 44),(R u80 Z756 80)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5203,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2357 109),(R Z5601 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3183,Z6380,Z3183,Z3183⟩⟩,⟨⟨(R u24 Z990 24),Z4452,(R Z7776 u44 44),(R u24 Z990 24)⟩,⟨Z1606,Z5328,Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z5715,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3455,Z6592,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,Z6666,(R u65 Z22 65)⟩,⟨Z1017,Z4508,(R Z7845 u64 64),Z1017⟩,⟨Z1735,Z5352,Z1735,Z1735⟩,⟨(R u49 Z2591 49),(R Z5754 u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3810,Z6852,(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z5060 u78 78),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u104 Z1964 104),Z5444,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2785,Z5990,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z515 12),(R Z4170 u78 78),(R (R Z7157 u44 44) u64 64),(R u12 Z515 12)⟩,⟨Z1385,(R Z5136 u78 78),Z1385,Z1385⟩,⟨Z2240,(R Z5535 u106 106),Z2240,Z2240⟩,⟨(R Z2997 u106 106),Z6154,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z894,Z4332,(R Z7550 u44 44),Z894⟩,⟨(R u93 Z1494 93),Z5245,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,(R Z5636 u106 106),Z2435,Z2435⟩,⟨Z3259,Z6432,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,Z6726,(R u1 Z40 1)⟩,⟨Z1042,Z4568,Z1042,Z1042⟩,⟨(R u103 Z1796 103),Z5373,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2651,Z5788,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z262 8),Z3864,(R Z6883 u64 64),(R u8 Z262 8)⟩,⟨Z1254,(R Z5078 u78 78),Z1254,Z1254⟩,⟨(R u103 Z2022 103),Z5464,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2827 103),(R Z6026 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z563 u76 76),Z4202,Z7245,(R Z563 u76 76)⟩,⟨Z1410,(R Z5156 u78 78),Z1410,Z1410⟩,⟨(R u45 Z2310 45),Z5555,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3046 u124 124),Z6212,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z930,Z4367,(R Z7629 u64 64),Z930⟩,⟨(R u29 Z1510 29),(R Z5278 u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),Z5666,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3313 u124 124),Z6525,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3668,Z6758,Z87⟩,⟨Z1128,(R Z4650 u106 106),Z1128,Z1128⟩,⟨(R u104 Z1851 104),(R Z5402 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2713 113),(R Z5838 u106 106),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z343,(R Z4122 u78 78),(R Z6970 u64 64),Z343⟩,⟨Z1329,(R Z5097 u78 78),Z1329,Z1329⟩,⟨Z2107,(R Z5492 u106 106),Z2107,Z2107⟩,⟨Z2871,Z6062,Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4250,(R Z7319 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1428 60),(R Z5183 u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2328 109),Z5583,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6280,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z969,Z4408,(R Z7726 u64 64),Z969⟩,⟨(R u29 Z1568 29),Z5314,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,Z5696,Z2522,Z2522⟩,⟨Z3368,Z6560,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,Z6809,(R u65 Z125 65)⟩,⟨Z1160,Z4696,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5424 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2768,Z5868,Z2768,Z2768⟩⟩,⟨⟨Z459,(R Z4144 u78 78),Z7057,Z459⟩,⟨Z1356,(R Z5116 u78 78),Z1356,Z1356⟩,⟨(R Z2214 u44 44),(R Z5514 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2939 113),(R Z6100 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z813 80),Z4296,(R Z7394 u64 64),(R u80 Z813 80)⟩,⟨(R u29 Z1472 29),Z5212,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2383 45),Z5607,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3205,Z6388,Z3205,Z3205⟩⟩,⟨⟨(R u24 Z994 24),Z4464,(R (R Z7781 u44 44) u64 64),(R u24 Z994 24)⟩,⟨Z1639,(R Z5333 u106 106),Z1639,Z1639⟩,⟨(R u113 Z2554 113),Z5720,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3462,(R Z6600 u64 64),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,Z6674,(R u65 Z26 65)⟩,⟨Z1024,Z4519,(R Z7851 u64 64),Z1024⟩,⟨Z1754,Z5357,Z1754,Z1754⟩,⟨(R u113 Z2605 113),(R Z5769 u106 106),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3818,(R Z6863 u44 44),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R Z5064 u78 78),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1975,Z5449,Z1975,Z1975⟩,⟨Z2802,(R Z6002 u44 44),Z2802,Z2802⟩⟩,⟨⟨(R u12 Z522 12),(R Z4175 u78 78),(R Z7172 u64 64),(R u12 Z522 12)⟩,⟨Z1394,(R (R Z5141 u78 78) u106 106),Z1394,Z1394⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5540,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3005 60),(R Z6166 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z907,(R Z4342 u106 106),(R Z7563 u64 64),Z907⟩,⟨(R u93 Z1498 93),Z5253,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5641,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3292,Z6444,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z6735,(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),Z4588,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z5378,Z1818,Z1818⟩,⟨Z2667,(R Z5800 u106 106),Z2667,Z2667⟩⟩,⟨⟨Z292,Z3874,Z6903,Z292⟩,⟨(R u93 Z1286 93),(R Z5083 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5469,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u103 Z2832 103),Z6031,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z579 12),Z4216,(R Z7273 u44 44),(R u12 Z579 12)⟩,⟨Z1414,(R Z5161 u78 78),Z1414,Z1414⟩,⟨(R u109 Z2315 109),(R Z5567 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3050 u124 124),Z6228,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z934,Z4374,(R Z7696 u64 64),Z934⟩,⟨(R u93 Z1531 93),Z5284,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z5671,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,(R Z6531 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,Z6766,(R u1 Z91 1)⟩,⟨(R Z1142 u88 88),(R Z4656 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1855 104),Z5407,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2731,(R Z5845 u106 106),Z2731,Z2731⟩⟩,⟨⟨(R Z347 u72 72),(R Z4128 u78 78),(R Z6994 u44 44),(R Z347 u72 72)⟩,⟨Z1337,(R Z5102 u78 78),Z1337,Z1337⟩,⟨(R Z2133 u106 106),Z5497,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u104 Z2878 104),(R Z6076 u44 44),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R Z695 u16 16),Z4258,Z7330,(R Z695 u16 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5189 u78 78),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2332 45),(R Z5591 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6350,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z979,Z4420,(R Z7740 u64 64),Z979⟩,⟨(R u93 Z1582 93),Z5318,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),Z5701,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3432,(R Z6567 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R Z6817 u64 64),(R u65 Z129 65)⟩,⟨Z1190,Z4708,Z1190,Z1190⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5429,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2773,Z5954,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z471 12),(R Z4151 u78 78),(R Z7100 u44 44),(R u12 Z471 12)⟩,⟨Z1360,(R Z5121 u78 78),Z1360,Z1360⟩,⟨Z2220,Z5519,Z2220,Z2220⟩,⟨(R u60 Z2949 60),Z6114,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4306,(R Z7494 u44 44),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1477 29),Z5217,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),Z5612,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3209,(R Z6400 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z998,Z4476,(R Z7793 u64 64),Z998⟩,⟨(R u80 Z1651 80),Z5338,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2558 113),(R Z5732 u106 106),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3489,(R Z6636 u44 44),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3589,Z6696,(R u65 Z30 65)⟩,⟨Z1031,Z4536,Z1031,Z1031⟩,⟨(R Z1762 u106 106),Z5362,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2615 113),Z5775,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3825,(R (R Z6868 u44 44) u64 64),(R u65 Z227 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5069 u78 78),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5454,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u103 Z2816 103),Z6010,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z551,(R Z4184 u78 78),Z7212,Z551⟩,⟨Z1401,(R Z5146 u78 78),Z1401,Z1401⟩,⟨(R u45 Z2298 45),Z5545,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3018,Z6182,Z3018,Z3018⟩⟩,⟨⟨Z922,Z4350,(R Z7587 u64 64),Z922⟩,⟨(R u29 Z1502 29),(R Z5261 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u104 Z2472 104),Z5646,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3299,Z6500,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3642,Z6744,(R u65 Z64 65)⟩,⟨Z1095,(R Z4596 u106 106),Z1095,Z1095⟩,⟨Z1834,Z5384,Z1834,Z1834⟩,⟨(R Z2676 u124 124),Z5805,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3878,Z6914,(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1299 93),(R Z5088 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u104 Z2067 104),Z5475,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2841,Z6036,Z2841,Z2841⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4234,(R (R Z7277 u44 44) u64 64),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u12 Z1419 12),(R (R Z5173 u78 78) u106 106),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2319 109),Z5572,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3061 60),Z6252,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z954,Z4384,(R Z7713 u44 44),Z954⟩,⟨(R u29 Z1554 29),(R Z5297 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z5678,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3327,Z6536,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,Z6795,(R u1 Z101 1)⟩,⟨Z1146,(R Z4668 u106 106),Z1146,Z1146⟩,⟨(R u104 Z1861 104),Z5413,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2748,Z5853,Z2748,Z2748⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4134 u78 78),(R Z7018 u44 44),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1344,(R Z5106 u78 78),Z1344,Z1344⟩,⟨(R Z2158 u44 44),Z5502,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2893,Z6084,Z2893,Z2893⟩⟩,⟨⟨(R Z747 u16 16),Z4270,(R Z7352 u64 64),(R Z747 u16 16)⟩,⟨Z1450,Z5196,Z1450,Z1450⟩,⟨(R u45 Z2336 45),Z5596,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3176,Z6366,Z3176,Z3176⟩⟩,⟨⟨Z985,(R Z4444 u106 106),(R Z7758 u64 64),Z985⟩,⟨(R u93 Z1592 93),Z5323,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),(R Z5710 u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3439,Z6580,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3765,Z6833,(R u12 (R u8 Z152 8) 12)⟩,⟨(R Z1197 u88 88),Z4718,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1943,Z5434,Z1943,Z1943⟩,⟨Z2777,Z5962,Z2777,Z2777⟩⟩,⟨⟨Z478,(R Z4156 u78 78),(R Z7127 u64 64),Z478⟩,⟨Z1374,(R Z5126 u78 78),Z1374,Z1374⟩,⟨Z2225,(R Z5525 u106 106),Z2225,Z2225⟩,⟨(R u60 Z2962 60),Z6130,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4314,Z7516,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1486 93),Z5226,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),Z5619,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3232 u64 64),Z6412,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4486 u106 106),(R Z7825 u44 44),(R u24 Z1002 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5342,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),(R Z5737 u106 106),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3498,(R Z6648 u44 44),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3527,Z6658,(R u65 Z19 65)⟩,⟨(R u24 Z1007 24),Z4498,(R (R Z7832 u44 44) u64 64),(R u24 Z1007 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5348,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),Z5748,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z177,Z3793,(R Z6847 u64 64),Z177⟩,⟨(R u24 Z1203 24),Z4732,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1950 u40 40),Z5441,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2782,Z5980,Z2782,Z2782⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4167 u78 78),(R Z7152 u44 44),(R (R Z510 u78 78) u106 106)⟩,⟨Z1382,(R Z5132 u78 78),Z1382,Z1382⟩,⟨Z2237,Z5531,Z2237,Z2237⟩,⟨(R Z2994 u124 124),Z6146,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4324,(R Z7538 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1491 93),(R Z5240 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5632 u106 106),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3242,Z6426,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z6712 u64 64),(R u1 Z37 1)⟩,⟨Z1039,Z4555,Z1039,Z1039⟩,⟨(R Z1788 u39 39),Z5368,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u60 Z2646 60),Z5782,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u8 Z258 8),Z3859,Z6878,(R u8 Z258 8)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z5075 u78 78),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5460,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u103 Z2821 103),Z6020,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z560 u76 76),Z4194,(R Z7241 u44 44),(R Z560 u76 76)⟩,⟨Z1407,(R Z5152 u78 78),Z1407,Z1407⟩,⟨(R u45 Z2303 45),(R Z5552 u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3043,(R Z6206 u44 44),Z3043,Z3043⟩⟩,⟨⟨Z927,Z4362,(R (R Z7617 u44 44) u64 64),Z927⟩,⟨(R u29 Z1507 29),Z5272,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z5654,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨Z3310,Z6518,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,Z6751,(R u65 Z69 65)⟩,⟨Z1114,Z4615,Z1114,Z1114⟩,⟨Z1846,(R Z5398 u106 106),Z1846,Z1846⟩,⟨Z2681,Z5812,Z2681,Z2681⟩⟩,⟨⟨Z340,Z3883,Z6957,Z340⟩,⟨Z1323,(R Z5093 u78 78),Z1323,Z1323⟩,⟨Z2083,(R Z5488 u106 106),Z2083,Z2083⟩,⟨Z2867,Z6052,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4246,(R Z7291 u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u12 Z1425 12),(R Z5179 u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2324 109),Z5579,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6270,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z962,Z4404,Z7721,Z962⟩,⟨(R u29 Z1565 29),Z5308,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),(R Z5692 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3337,Z6552,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,Z6803,(R u65 Z116 65)⟩,⟨(R u24 Z1154 24),Z4686,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1871,Z5420,Z1871,Z1871⟩,⟨Z2757,Z5862,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),(R Z4140 u78 78),(R Z7033 u64 64),(R u65 Z446 65)⟩,⟨Z1353,(R Z5113 u78 78),Z1353,Z1353⟩,⟨Z2209,Z5510,Z2209,Z2209⟩,⟨(R u113 Z2928 113),Z6094,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4288 u106 106),(R Z7381 u44 44),(R u80 Z757 80)⟩,⟨(R u29 Z1468 29),Z5204,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),Z5603,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3195,Z6382,Z3195,Z3195⟩⟩,⟨⟨Z991,Z4454,(R Z7777 u44 44),Z991⟩,⟨(R u24 Z1617 24),Z5329,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2551 113),Z5716,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3456,Z6594,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,Z6668,(R u65 Z23 65)⟩,⟨Z1018,Z4510,(R Z7847 u64 64),Z1018⟩,⟨Z1736,Z5353,Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z5756,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3813,Z6853,(R Z190 u72 72)⟩,⟨(R u24 Z1208 24),(R Z5061 u78 78),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u104 Z1966 104),Z5445,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2786,Z5992,Z2786,Z2786⟩⟩,⟨⟨(R u12 Z518 12),(R Z4171 u78 78),Z7165,(R u12 Z518 12)⟩,⟨Z1388,(R Z5137 u78 78),Z1388,Z1388⟩,⟨Z2241,Z5536,Z2241,Z2241⟩,⟨(R (R Z2998 u106 106) u124 124),Z6156,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z900,Z4333,(R (R Z7551 u44 44) u64 64),Z900⟩,⟨(R u93 Z1495 93),Z5247,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z5637 u106 106),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3260,Z6434,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R Z6730 u64 64),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z4583,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1808 103),(R Z5375 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2660,(R Z5796 u106 106),Z2660,Z2660⟩⟩,⟨⟨(R u8 Z263 8),Z3866,Z6890,(R u8 Z263 8)⟩,⟨(R u29 Z1255 29),(R Z5079 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2029 103),(R Z5466 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2829 103),(R Z6028 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z567 12),Z4206,Z7246,(R u12 Z567 12)⟩,⟨Z1411,(R (R Z5158 u78 78) u106 106),Z1411,Z1411⟩,⟨(R u45 Z2312 45),Z5557,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3047 u124 124),Z6216,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z931,Z4368,(R Z7631 u64 64),Z931⟩,⟨(R u93 Z1527 93),Z5279,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z5667,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3314,Z6526,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z88,Z3672,Z6759,Z88⟩,⟨Z1131,(R Z4651 u106 106),Z1131,Z1131⟩,⟨Z1852,Z5403,Z1852,Z1852⟩,⟨(R u113 Z2714 113),(R Z5839 u106 106),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4123 u78 78),(R Z6985 u44 44),(R u103 Z344 103)⟩,⟨Z1330,(R Z5098 u78 78),Z1330,Z1330⟩,⟨(R u109 Z2121 109),(R Z5493 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u104 Z2872 104),Z6066,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z692 u16 16),Z4252,Z7321,(R Z692 u16 16)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5185 u78 78),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2329,Z5586,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6284,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z970,Z4414,Z7728,Z970⟩,⟨(R u29 Z1569 29),Z5315,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),Z5697,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3395,Z6564,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z6811 u44 44),(R u65 Z126 65)⟩,⟨Z1161,Z4702,Z1161,Z1161⟩,⟨(R u109 Z1905 109),Z5425,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,Z5871,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z460 12),(R Z4146 u78 78),(R Z7061 u44 44),(R u12 Z460 12)⟩,⟨Z1357,(R Z5117 u78 78),Z1357,Z1357⟩,⟨Z2217,Z5515,Z2217,Z2217⟩,⟨Z2942,Z6102,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4298,(R Z7396 u64 64),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1473 29),Z5213,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),Z5608,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3206,Z6392,Z3206,Z3206⟩⟩,⟨⟨(R u24 Z995 24),Z4466,(R Z7786 u64 64),(R u24 Z995 24)⟩,⟨(R u80 Z1642 80),Z5334,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2555 113),Z5721,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3463,(R Z6630 u44 44),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,Z6676,(R u65 Z27 65)⟩,⟨Z1025,Z4520,Z1025,Z1025⟩,⟨(R Z1759 u106 106),Z5358,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2612 113),(R Z5772 u106 106),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3820,(R Z6864 u44 44),(R u1 Z195 1)⟩,⟨(R u24 Z1212 24),(R (R Z5066 u78 78) u106 106),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5450,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2805,(R Z6004 u44 44),Z2805,Z2805⟩⟩,⟨⟨Z531,(R Z4176 u78 78),(R Z7181 u44 44),Z531⟩,⟨Z1395,(R Z5142 u78 78),Z1395,Z1395⟩,⟨(R (R Z2293 u76 76) u124 124),Z5541,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3006 60),(R Z6168 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z908,(R Z4344 u106 106),(R Z7581 u44 44),Z908⟩,⟨(R u93 Z1499 93),Z5254,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z5642,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3293,(R Z6448 u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z6739,(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R Z4593 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z5380,Z1821,Z1821⟩,⟨Z2670,(R Z5801 u106 106),Z2670,Z2670⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3875,Z6904,(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1287 93),(R Z5084 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5471,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u103 Z2833 103),Z6033,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4220,(R Z7274 u44 44),(R (R u12 Z586 12) u16 16)⟩,⟨(R u12 Z1416 12),(R Z5163 u78 78),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2316 109),(R Z5568 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3051,(R Z6232 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z936,Z4376,Z7699,Z936⟩,⟨(R u93 Z1533 93),(R Z5293 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),Z5674,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,(R Z6532 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3679,Z6770,(R u1 Z92 1)⟩,⟨(R Z1143 u88 88),(R Z4658 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1856 104),Z5408,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2734,(R Z5846 u106 106),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z354 8),(R Z4130 u78 78),(R Z7002 u44 44),(R u8 Z354 8)⟩,⟨Z1341,(R Z5103 u78 78),Z1341,Z1341⟩,⟨Z2144,Z5498,Z2144,Z2144⟩,⟨(R u104 Z2880 104),Z6078,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z696,Z4260,(R Z7331 u64 64),Z696⟩,⟨Z1440,(R Z5192 u78 78),Z1440,Z1440⟩,⟨(R u45 Z2333 45),Z5592,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6352,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z980,Z4422,(R Z7748 u44 44),Z980⟩,⟨(R u93 Z1583 93),(R Z5320 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2527 49),Z5703,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3433,(R Z6568 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,Z6829,(R u65 Z130 65)⟩,⟨Z1193,Z4714,Z1193,Z1193⟩,⟨Z1924,Z5430,Z1924,Z1924⟩,⟨Z2774,Z5956,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z472 12),(R Z4152 u78 78),(R Z7106 u64 64),(R u12 Z472 12)⟩,⟨Z1368,(R Z5122 u78 78),Z1368,Z1368⟩,⟨Z2222,Z5520,Z2222,Z2222⟩,⟨Z2952,Z6118,Z2952,Z2952⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4309,Z7495,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1483 29),Z5220,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2398 45),Z5615,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3211,Z6406,Z3211,Z3211⟩⟩,⟨⟨Z999,Z4477,(R Z7795 u64 64),Z999⟩,⟨(R Z1654 u88 88),Z5339,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2574,(R Z5733 u106 106),Z2574,Z2574⟩,⟨Z3491,(R Z6638 u44 44),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R Z6698 u64 64),(R u65 Z31 65)⟩,⟨Z1035,Z4538,Z1035,Z1035⟩,⟨(R Z1763 u106 106),Z5363,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2616 113),Z5777,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R Z6873 u64 64),(R u65 Z232 65)⟩,⟨(R u24 Z1216 24),(R Z5071 u78 78),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5455,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2817,Z6012,Z2817,Z2817⟩⟩,⟨⟨Z555,(R Z4186 u78 78),Z7216,Z555⟩,⟨Z1402,(R Z5147 u78 78),Z1402,Z1402⟩,⟨(R u45 Z2299 45),Z5546,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3037,Z6184,Z3037,Z3037⟩⟩,⟨⟨Z923,Z4352,(R Z7596 u64 64),Z923⟩,⟨(R u29 Z1503 29),Z5264,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2473,Z5648,Z2473,Z2473⟩,⟨Z3300,(R Z6508 u44 44),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3644,Z6745,(R u65 Z65 65)⟩,⟨(R u24 Z1096 24),Z4598,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5385,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2677,Z5806,Z2677,Z2677⟩⟩,⟨⟨(R Z298 u78 78),Z3879,Z6915,(R Z298 u78 78)⟩,⟨Z1304,(R Z5089 u78 78),Z1304,Z1304⟩,⟨(R u104 Z2068 104),Z5476,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u24 Z2844 24),Z6038,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4236,Z7280,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u60 Z1420 60),(R (R Z5174 u78 78) u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2320 109),Z5573,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3067 60),Z6254,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z957,Z4388,(R Z7714 u44 44),Z957⟩,⟨(R u29 Z1555 29),Z5299,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z5679,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,(R Z6542 u44 44),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3715,Z6797,(R u1 Z102 1)⟩,⟨(R Z1147 u88 88),(R Z4670 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1862 104),Z5414,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2749,Z5855,Z2749,Z2749⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4135 u78 78),(R Z7020 u44 44),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1347,(R (R Z5108 u78 78) u106 106),Z1347,Z1347⟩,⟨(R Z2159 u44 44),Z5504,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u49 Z2895 49),Z6086,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z748 u16 16),Z4272,(R Z7355 u44 44),(R Z748 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5198,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2337 45),Z5597,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),Z6368,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z986,Z4446,Z7761,Z986⟩,⟨(R u93 Z1593 93),Z5325,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),Z5711,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3451,Z6584,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3767,Z6836,(R u12 (R u8 Z158 8) 12)⟩,⟨(R Z1198 u88 88),Z4719,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1945 u40 40),(R Z5436 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2778,Z5964,Z2778,Z2778⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4162 u78 78) u106 106),(R Z7130 u44 44),(R (R Z506 u76 76) u78 78)⟩,⟨Z1376,(R Z5127 u78 78),Z1376,Z1376⟩,⟨Z2230,Z5526,Z2230,Z2230⟩,⟨Z2965,Z6134,Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4316,Z7520,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1487 93),(R Z5228 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2412 109),Z5620,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3233 u64 64),Z6414,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1003,Z4490,(R (R Z7826 u44 44) u64 64),Z1003⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5343,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),Z5739,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3500,(R (R Z6650 u44 44) u64 64),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3547,Z6660,(R u65 Z20 65)⟩,⟨(R u24 Z1008 24),Z4500,Z7835,(R u24 Z1008 24)⟩,⟨Z1712,Z5350,Z1712,Z1712⟩,⟨(R u49 Z2589 49),Z5749,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z183,Z3794,(R Z6849 u44 44),Z183⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z5057 u78 78),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u104 Z1962 104),Z5442,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2783,Z5986,Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4168 u78 78),(R Z7154 u44 44),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1383,(R Z5133 u78 78),Z1383,Z1383⟩,⟨Z2238,Z5532,Z2238,Z2238⟩,⟨(R (R Z2995 u106 106) u124 124),Z6148,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4326,(R Z7546 u44 44),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1492 93),Z5242,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5633 u106 106),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3245,Z6428,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z6720,(R u1 Z38 1)⟩,⟨(R Z1040 u88 88),(R Z4563 u106 106),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1789,Z5369,Z1789,Z1789⟩,⟨Z2647,Z5784,Z2647,Z2647⟩⟩,⟨⟨(R u8 Z260 8),Z3860,(R Z6880 u64 64),(R u8 Z260 8)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R Z5076 u78 78),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u103 Z2016 103),Z5462,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2822,Z6022,Z2822,Z2822⟩⟩,⟨⟨(R Z561 u76 76),Z4196,Z7242,(R Z561 u76 76)⟩,⟨Z1408,(R Z5153 u78 78),Z1408,Z1408⟩,⟨(R u45 Z2305 45),Z5553,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3044,(R Z6208 u44 44),Z3044,Z3044⟩⟩,⟨⟨Z928,Z4364,Z7625,Z928⟩,⟨(R u29 Z1508 29),Z5275,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2480 80),Z5659,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3311 u124 124),Z6520,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,Z6753,(R u65 Z70 65)⟩,⟨Z1120,Z4616,Z1120,Z1120⟩,⟨(R u104 Z1849 104),(R Z5399 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2682 49),Z5813,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3885,(R Z6958 u64 64),(R u103 Z341 103)⟩,⟨Z1327,(R (R Z5095 u78 78) u106 106),Z1327,Z1327⟩,⟨(R u45 Z2084 45),(R Z5489 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2868,Z6058,Z2868,Z2868⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4247,(R Z7313 u44 44),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1426 60),(R Z5181 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2325 109),Z5580,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6272,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z967,Z4406,Z7724,Z967⟩,⟨(R u29 Z1566 29),Z5312,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),Z5693,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3339,Z6554,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R Z6805 u64 64),(R u65 Z117 65)⟩,⟨(R u24 Z1155 24),Z4692,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z1879 45),Z5421,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2762,Z5864,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z447 65),(R Z4142 u78 78),(R Z7036 u64 64),(R u65 Z447 65)⟩,⟨Z1354,(R Z5114 u78 78),Z1354,Z1354⟩,⟨(R Z2211 u44 44),Z5511,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2933 113),(R Z6098 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z758 80),Z4293,(R (R Z7382 u44 44) u64 64),(R u80 Z758 80)⟩,⟨(R u29 Z1469 29),Z5206,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2363 109),Z5604,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3196,Z6384,Z3196,Z3196⟩⟩,⟨⟨Z992,Z4456,(R Z7778 u44 44),Z992⟩,⟨(R (R Z1629 u16 16) u64 64),Z5330,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R Z5718 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3458,Z6596,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,(R Z6670 u64 64),(R u65 Z24 65)⟩,⟨Z1019,Z4512,(R Z7848 u64 64),Z1019⟩,⟨Z1737,Z5354,Z1737,Z1737⟩,⟨(R u113 Z2603 113),Z5759,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3816,Z6854,(R Z191 u76 76)⟩,⟨(R u24 (R u8 Z1209 8) 24),(R Z5062 u78 78),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1969,(R Z5447 u106 106),Z1969,Z1969⟩,⟨Z2787,Z5994,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z519 12),(R Z4172 u78 78),(R Z7166 u64 64),(R u12 Z519 12)⟩,⟨Z1390,(R Z5138 u78 78),Z1390,Z1390⟩,⟨Z2273,Z5537,Z2273,Z2273⟩,⟨Z2999,Z6160,Z2999,Z2999⟩⟩,⟨⟨Z905,Z4334,Z7559,Z905⟩,⟨(R u93 Z1496 93),Z5249,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z5638,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3261,Z6436,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z6731,(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z4584,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1809 103),Z5376,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2661,(R Z5797 u106 106),Z2661,Z2661⟩⟩,⟨⟨Z267,Z3868,(R Z6894 u44 44),Z267⟩,⟨(R u29 Z1260 29),(R (R Z5081 u78 78) u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5467,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u103 Z2830 103),Z6029,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z568 12),Z4213,(R Z7247 u64 64),(R u12 Z568 12)⟩,⟨Z1412,(R Z5159 u78 78),Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z5558,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3048 u124 124),Z6218,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z932,Z4370,Z7688,Z932⟩,⟨(R u93 Z1528 93),Z5281,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z5668,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3315 u124 124),Z6528,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3674,Z6760,(R u1 Z89 1)⟩,⟨Z1139,(R Z4654 u106 106),Z1139,Z1139⟩,⟨Z1853,Z5404,Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R Z5842 u106 106),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4124 u78 78),Z6990,(R u103 Z345 103)⟩,⟨Z1333,(R Z5100 u78 78),Z1333,Z1333⟩,⟨(R u109 Z2122 109),Z5494,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u104 Z2874 104),Z6068,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R Z693 u16 16),Z4254,Z7323,(R Z693 u16 16)⟩,⟨(R u60 Z1431 60),(R Z5186 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2330 45),Z5587,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6286,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z971,Z4416,(R Z7729 u64 64),Z971⟩,⟨(R u93 Z1580 93),Z5316,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),Z5698,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,(R Z6565 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,Z6812,(R u65 Z127 65)⟩,⟨Z1167,Z4704,Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z5426,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,Z5930,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z463 12),(R Z4147 u78 78),(R Z7067 u64 64),(R u12 Z463 12)⟩,⟨Z1358,(R Z5118 u78 78),Z1358,Z1358⟩,⟨Z2218,Z5516,Z2218,Z2218⟩,⟨Z2946,Z6104,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4300,(R Z7397 u64 64),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1475 29),(R Z5215 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2386 45),(R Z5610 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3207,Z6396,Z3207,Z3207⟩⟩,⟨⟨(R u24 Z996 24),Z4468,Z7789,(R u24 Z996 24)⟩,⟨(R u80 Z1644 80),Z5335,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2556 113),Z5723,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3465,(R Z6632 u44 44),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,Z6680,(R u65 Z28 65)⟩,⟨Z1029,(R Z4526 u106 106),Z1029,Z1029⟩,⟨(R Z1760 u106 106),Z5359,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2613 113),(R Z5773 u106 106),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z218,Z3821,(R Z6865 u44 44),Z218⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z5067 u78 78),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5452,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z2810 u39 39),Z6006,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z538,(R Z4182 u78 78),Z7184,Z538⟩,⟨Z1396,(R Z5143 u78 78),Z1396,Z1396⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5542,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3009 60),Z6172,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z920,Z4346,Z7582,Z920⟩,⟨Z1500,Z5258,Z1500,Z1500⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z5643,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3294,Z6494,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R Z6741 u44 44),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R Z4594 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,Z5381,Z1822,Z1822⟩,⟨Z2673,Z5802,Z2673,Z2673⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3876,Z6906,(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1292 93),(R Z5086 u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5472,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2835,Z6034,Z2835,Z2835⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4226 u106 106),(R Z7275 u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u60 Z1417 60),(R Z5164 u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2317 109),(R Z5570 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3054 60),Z6238,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z941,Z4378,(R Z7704 u64 64),Z941⟩,⟨(R u93 Z1535 93),(R Z5294 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z5675,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3320,Z6533,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3697,(R Z6778 u64 64),(R u1 Z99 1)⟩,⟨(R Z1144 u88 88),(R Z4666 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1859,Z5410,Z1859,Z1859⟩,⟨Z2736,(R Z5848 u106 106),Z2736,Z2736⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4131 u78 78),(R Z7016 u44 44),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1342,(R Z5104 u78 78),Z1342,Z1342⟩,⟨Z2156,Z5499,Z2156,Z2156⟩,⟨(R u104 Z2883 104),Z6080,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z724,Z4262,(R Z7346 u44 44),Z724⟩,⟨Z1441,Z5194,Z1441,Z1441⟩,⟨(R u45 Z2334 45),Z5593,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3158,Z6358,Z3158,Z3158⟩⟩,⟨⟨Z983,Z4426,(R Z7752 u44 44),Z983⟩,⟨(R u93 Z1590 93),Z5321,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z5704,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3434,(R Z6576 u44 44),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z6830,Z141⟩,⟨(R Z1195 u88 88),Z4715,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1930,Z5432,Z1930,Z1930⟩,⟨Z2775,Z5958,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z475 12),(R Z4154 u78 78),(R Z7121 u44 44),(R u12 Z475 12)⟩,⟨Z1369,(R Z5123 u78 78),Z1369,Z1369⟩,⟨Z2223,Z5522,Z2223,Z2223⟩,⟨(R u60 Z2958 60),Z6120,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4310,(R Z7500 u64 64),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1484 93),Z5223,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),Z5616,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3228,Z6408,Z3228,Z3228⟩⟩,⟨⟨(R u24 Z1000 24),Z4478,(R (R Z7822 u44 44) u64 64),(R u24 Z1000 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5340,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R Z5734 u106 106),Z2575,Z2575⟩,⟨Z3495,(R Z6640 u44 44),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3593,(R Z6700 u64 64),(R u65 Z32 65)⟩,⟨(R Z1036 u88 88),Z4546,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1765,Z5364,Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z5778,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,Z3830,Z6875,Z244⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z5072 u78 78),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5457 u106 106),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2818,Z6014,Z2818,Z2818⟩⟩,⟨⟨Z556,(R Z4187 u78 78),Z7224,Z556⟩,⟨Z1403,(R Z5148 u78 78),Z1403,Z1403⟩,⟨(R u45 Z2300 45),Z5547,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3038,Z6190,Z3038,Z3038⟩⟩,⟨⟨Z924,Z4353,(R Z7598 u44 44),Z924⟩,⟨(R u29 Z1504 29),Z5268,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2474 80),Z5649,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3304,Z6510,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R Z6747 u64 64),(R u65 Z66 65)⟩,⟨(R u24 Z1107 24),Z4602,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5386,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2678 u124 124),Z5807,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3880,(R Z6916 u64 64),(R (R Z299 u72 72) u78 78)⟩,⟨Z1307,(R Z5090 u78 78),Z1307,Z1307⟩,⟨(R u104 Z2070 104),Z5477,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u24 Z2847 24),Z6046,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4238,(R Z7282 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u12 Z1421 12),(R (R Z5176 u78 78) u106 106),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2321 109),Z5575,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z6256,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z958,(R Z4394 u106 106),(R Z7715 u44 44),Z958⟩,⟨(R u29 Z1556 29),Z5301,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R Z5688 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3331,(R Z6544 u44 44),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R Z6799 u44 44),(R u1 Z103 1)⟩,⟨Z1148,(R Z4671 u106 106),Z1148,Z1148⟩,⟨(R u104 Z1863 104),Z5417,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2750,Z5856,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),(R Z4136 u78 78),(R (R Z7021 u44 44) u64 64),(R u65 Z434 65)⟩,⟨Z1348,(R Z5109 u78 78),Z1348,Z1348⟩,⟨(R Z2160 u44 44),Z5505,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u49 Z2907 49),Z6088,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z750,Z4273,(R Z7363 u44 44),Z750⟩,⟨(R (R Z1463 u76 76) u124 124),Z5199,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2338 45),Z5598,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3181 u64 64),(R Z6376 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z988,Z4450,(R Z7762 u64 64),Z988⟩,⟨(R u93 Z1594 93),Z5326,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),Z5712,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3452,Z6586,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3769,Z6837,(R u12 (R u8 Z159 8) 12)⟩,⟨(R Z1199 u88 88),Z4720,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1946 u40 40),Z5437,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2779,Z5968,Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z4163 u78 78) u106 106),(R Z7136 u64 64),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1377,(R Z5128 u78 78),Z1377,Z1377⟩,⟨Z2231,Z5527,Z2231,Z2231⟩,⟨Z2979,Z6136,Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4318,(R Z7521 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1488 93),Z5230,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5621,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3234 u64 64),Z6416,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1004,Z4492,(R Z7828 u44 44),Z1004⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5345 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),Z5741,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3501,(R (R Z6651 u44 44) u64 64),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3563,Z6664,(R u65 Z21 65)⟩,⟨Z1009,Z4506,Z7844,Z1009⟩,⟨Z1723,Z5351,Z1723,Z1723⟩,⟨(R u49 Z2590 49),Z5752,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3795,Z6851,(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1205 24),(R Z5058 u78 78),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u104 Z1963 104),Z5443,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2784,Z5988,Z2784,Z2784⟩⟩,⟨⟨Z512,(R Z4169 u78 78),(R Z7156 u44 44),Z512⟩,⟨Z1384,(R Z5134 u78 78),Z1384,Z1384⟩,⟨Z2239,Z5533,Z2239,Z2239⟩,⟨(R (R Z2996 u106 106) u124 124),Z6150,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z883,Z4328,(R Z7548 u44 44),Z883⟩,⟨(R u93 Z1493 93),Z5243,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),(R Z5634 u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3258,Z6430,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R Z6724 u44 44),(R u1 Z39 1)⟩,⟨(R Z1041 u88 88),(R Z4564 u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1791 u39 39),Z5371,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u60 Z2648 60),Z5785,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u8 Z261 8),Z3861,(R Z6882 u64 64),(R u8 Z261 8)⟩,⟨(R u24 Z1223 24),(R Z5077 u78 78),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u103 Z2021 103),Z5463,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2823 103),Z6024,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z562 u76 76),Z4198,Z7244,(R Z562 u76 76)⟩,⟨Z1409,(R Z5155 u78 78),Z1409,Z1409⟩,⟨(R u45 Z2306 45),Z5554,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3045,Z6210,Z3045,Z3045⟩⟩,⟨⟨Z929,Z4366,(R Z7626 u64 64),Z929⟩,⟨(R u29 Z1509 29),Z5276,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z5665 u106 106),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨(R Z3312 u124 124),Z6524,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,Z6755,(R u65 Z71 65)⟩,⟨Z1127,Z4620,Z1127,Z1127⟩,⟨(R u104 Z1850 104),(R Z5401 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2708 113),Z5816,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3886,(R Z6964 u44 44),(R u103 Z342 103)⟩,⟨Z1328,(R Z5096 u78 78),Z1328,Z1328⟩,⟨(R u45 Z2089 45),(R Z5490 u106 106),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u104 Z2869 104),Z6060,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4248,Z7318,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1427 12),(R Z5182 u78 78),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2326 109),Z5582,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,Z6276,Z3105,Z3105⟩⟩,⟨⟨Z968,Z4407,Z7725,Z968⟩,⟨(R u29 Z1567 29),Z5313,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),Z5694,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3341,Z6556,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3738,Z6807,(R u65 Z118 65)⟩,⟨(R u24 Z1158 24),Z4694,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1894 u39 39),Z5422,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2764,Z5865,Z2764,Z2764⟩⟩,⟨⟨Z455,(R Z4143 u78 78),Z7042,Z455⟩,⟨Z1355,(R Z5115 u78 78),Z1355,Z1355⟩,⟨(R Z2212 u44 44),Z5512,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2934 113),(R Z6099 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z776,Z4294,Z7390,Z776⟩,⟨(R u29 Z1471 29),Z5207,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5606,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3198,Z6386,Z3198,Z3198⟩⟩,⟨⟨Z993,Z4462,(R Z7780 u44 44),Z993⟩,⟨(R u80 Z1638 80),Z5331,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2553 113),Z5719,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3460,(R Z6599 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R Z6672 u64 64),(R u65 Z25 65)⟩,⟨Z1023,Z4515,(R Z7850 u64 64),Z1023⟩,⟨Z1750,(R Z5356 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2604 113),Z5760,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3817,(R Z6855 u64 64),(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 Z1210 24),(R Z5063 u78 78),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1970,Z5448,Z1970,Z1970⟩,⟨Z2796,Z5996,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z520 12),(R Z4174 u78 78),(R Z7169 u64 64),(R u12 Z520 12)⟩,⟨Z1393,(R Z5139 u78 78),Z1393,Z1393⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5538,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3000 60),Z6164,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z906,Z4336,(R Z7560 u64 64),Z906⟩,⟨(R u93 Z1497 93),(R Z5251 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5639,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3263,Z6440,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z6734,(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),Z4587,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,Z5377,Z1815,Z1815⟩,⟨Z2664,(R Z5798 u106 106),Z2664,Z2664⟩⟩,⟨⟨Z283,Z3873,(R Z6900 u64 64),Z283⟩,⟨(R u93 Z1281 93),(R Z5082 u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5468,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2831,Z6030,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z573 12),Z4215,(R Z7264 u64 64),(R u12 Z573 12)⟩,⟨Z1413,(R Z5160 u78 78),Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R Z5566 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3049 u124 124),Z6226,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z933,Z4372,Z7691,Z933⟩,⟨(R u93 Z1530 93),Z5283,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),Z5670,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3316 u124 124),(R Z6530 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3675,(R Z6763 u64 64),(R u1 Z90 1)⟩,⟨Z1140,(R Z4655 u106 106),Z1140,Z1140⟩,⟨Z1854,Z5406,Z1854,Z1854⟩,⟨(R u113 Z2726 113),(R Z5843 u106 106),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4126 u78 78),(R Z6991 u64 64),(R u103 Z346 103)⟩,⟨Z1335,(R Z5101 u78 78),Z1335,Z1335⟩,⟨(R u109 Z2128 109),Z5495,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2877,(R Z6074 u44 44),Z2877,Z2877⟩⟩,⟨⟨(R Z694 u16 16),Z4256,(R Z7325 u44 44),(R Z694 u16 16)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5188 u78 78),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2331 45),Z5589,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6288,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z972,Z4418,(R Z7734 u44 44),Z972⟩,⟨(R u93 Z1581 93),Z5317,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),Z5700,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3422,(R Z6566 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,Z6815,(R u65 Z128 65)⟩,⟨Z1186,Z4706,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5427,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2771,Z5953,Z2771,Z2771⟩⟩,⟨⟨Z465,(R Z4148 u78 78),(R Z7094 u64 64),Z465⟩,⟨Z1359,(R (R Z5120 u78 78) u106 106),Z1359,Z1359⟩,⟨Z2219,Z5517,Z2219,Z2219⟩,⟨(R u60 Z2947 60),Z6108,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4305,Z7490,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1476 29),Z5216,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2394 45),Z5611,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3208,(R Z6398 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z997,Z4470,(R Z7790 u64 64),Z997⟩,⟨(R u80 Z1648 80),Z5336,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2557 113),Z5724,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3488,(R Z6634 u44 44),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3579,Z6692,(R u65 Z29 65)⟩,⟨Z1030,(R Z4527 u106 106),Z1030,Z1030⟩,⟨Z1761,Z5361,Z1761,Z1761⟩,⟨(R u113 Z2614 113),Z5774,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3824,(R Z6867 u44 44),(R u65 Z221 65)⟩,⟨(R u24 Z1214 24),(R Z5068 u78 78),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5453,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2815,Z6008,Z2815,Z2815⟩⟩,⟨⟨Z550,(R Z4183 u78 78),Z7185,Z550⟩,⟨Z1400,(R Z5144 u78 78),Z1400,Z1400⟩,⟨(R u45 Z2297 45),(R Z5544 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3011,Z6179,Z3011,Z3011⟩⟩,⟨⟨Z921,Z4348,Z7586,Z921⟩,⟨(R u29 Z1501 29),Z5259,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5645,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3298,Z6496,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3641,Z6743,(R u65 Z63 65)⟩,⟨Z1091,(R Z4595 u106 106),Z1091,Z1091⟩,⟨Z1828,(R Z5383 u106 106),Z1828,Z1828⟩,⟨(R Z2675 u124 124),Z5803,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z296 u72 72),Z3877,(R Z6910 u44 44),(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),(R Z5087 u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z5474 u106 106),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2840,Z6035,Z2840,Z2840⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4228 u106 106),(R Z7276 u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1418,(R (R Z5172 u78 78) u106 106),Z1418,Z1418⟩,⟨(R u109 Z2318 109),(R Z5571 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3056 60),Z6244,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z953,Z4380,(R Z7712 u44 44),Z953⟩,⟨Z1553,(R Z5296 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z5676,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,Z6534,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,Z6793,(R u1 Z100 1)⟩,⟨(R Z1145 u88 88),(R Z4667 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1860,Z5411,Z1860,Z1860⟩,⟨Z2743,(R Z5849 u106 106),Z2743,Z2743⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4132 u78 78),(R Z7017 u44 44),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1343,(R Z5105 u78 78),Z1343,Z1343⟩,⟨(R Z2157 u44 44),Z5501,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2888 u88 88),Z6082,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z745 u16 16),Z4266,Z7347,(R Z745 u16 16)⟩,⟨Z1444,Z5195,Z1444,Z1444⟩,⟨(R u45 Z2335 45),Z5594,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3175,Z6362,Z3175,Z3175⟩⟩,⟨⟨Z984,(R Z4442 u106 106),(R (R Z7753 u44 44) u64 64),Z984⟩,⟨(R u93 Z1591 93),Z5322,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),Z5707,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3437,Z6578,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3764,(R Z6832 u44 44),(R u12 (R u8 Z146 8) 12)⟩,⟨(R Z1196 u88 88),Z4716,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1931,Z5433,Z1931,Z1931⟩,⟨Z2776,Z5960,Z2776,Z2776⟩⟩,⟨⟨Z476,(R Z4155 u78 78),Z7126,Z476⟩,⟨Z1370,(R Z5125 u78 78),Z1370,Z1370⟩,⟨Z2224,Z5523,Z2224,Z2224⟩,⟨(R u60 Z2959 60),Z6128,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4312,(R Z7515 u44 44),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1485 93),Z5225,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5618 u106 106),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3229,Z6410,Z3229,Z3229⟩⟩,⟨⟨(R u24 Z1001 24),Z4480,(R Z7824 u44 44),(R u24 Z1001 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5341,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),(R Z5736 u106 106),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3496,(R Z6644 u44 44),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3595,Z6704,(R u65 Z34 65)⟩,⟨(R Z1037 u88 88),Z4548,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1773,(R Z5366 u106 106),Z1773,Z1773⟩,⟨Z2628,Z5779,Z2628,Z2628⟩⟩,⟨⟨Z247,Z3854,Z6876,Z247⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z5073 u78 78),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5458,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u103 Z2819 103),Z6016,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z557,(R Z4188 u78 78),(R Z7226 u64 64),Z557⟩,⟨Z1404,(R (R Z5150 u78 78) u106 106),Z1404,Z1404⟩,⟨(R u45 Z2301 45),Z5549,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3041,Z6194,Z3041,Z3041⟩⟩,⟨⟨Z925,Z4354,(R Z7614 u44 44),Z925⟩,⟨(R u29 Z1505 29),(R Z5270 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5652,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3305,Z6512,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z6748,(R u65 Z67 65)⟩,⟨(R u24 Z1108 24),Z4604,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5388,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2679 u124 124),Z5809,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z300,Z3881,(R Z6925 u44 44),Z300⟩,⟨Z1321,(R Z5091 u78 78),Z1321,Z1321⟩,⟨(R u104 Z2073 104),Z5479,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u24 Z2853 24),Z6048,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4239,Z7285,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1422 60),(R (R Z5177 u78 78) u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2322 109),Z5576,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6260,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z959,(R Z4396 u106 106),(R Z7716 u44 44),Z959⟩,⟨(R u29 Z1557 29),Z5303,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),(R Z5689 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3333,Z6546,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,Z6800,(R u1 Z104 1)⟩,⟨(R u24 Z1149 24),(R Z4672 u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1864,Z5418,Z1864,Z1864⟩,⟨Z2754,Z5858,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z440 65),(R Z4138 u78 78),Z7029,(R u65 Z440 65)⟩,⟨Z1349,(R Z5110 u78 78),Z1349,Z1349⟩,⟨(R Z2162 u44 44),Z5508,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2921 113),Z6090,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z755 80),Z4276,(R Z7369 u64 64),(R u80 Z755 80)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5201 u106 106),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2339 45),Z5599,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3182 u64 64),Z6378,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z989,Z4451,(R Z7765 u64 64),Z989⟩,⟨(R u93 Z1595 93),Z5327,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),Z5713,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3454,Z6588,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3773,(R Z6838 u64 64),(R u8 Z160 8)⟩,⟨Z1200,Z4730,Z1200,Z1200⟩,⟨(R Z1947 u40 40),Z5438,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2780,Z5974,Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z4164 u78 78) u106 106),(R Z7138 u44 44),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1380,(R Z5129 u78 78),Z1380,Z1380⟩,⟨Z2235,Z5528,Z2235,Z2235⟩,⟨Z2990,(R Z6142 u44 44),Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4319,(R Z7532 u44 44),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1489 93),Z5237,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),Z5623,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3235 u64 64),(R Z6422 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1005,Z4494,(R (R Z7829 u44 44) u64 64),Z1005⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5346,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2586 49),Z5743,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3505,(R (R Z6652 u44 44) u64 64),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39591 ok39591)
