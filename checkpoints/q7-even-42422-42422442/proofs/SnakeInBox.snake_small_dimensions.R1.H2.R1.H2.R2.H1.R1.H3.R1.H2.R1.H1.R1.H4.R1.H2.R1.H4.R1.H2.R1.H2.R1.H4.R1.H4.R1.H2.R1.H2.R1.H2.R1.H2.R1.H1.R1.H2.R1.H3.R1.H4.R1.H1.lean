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
private def s36192 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 7969822192339821985828) (lf 57349)) (node (lf 119307280507017) (lf 6346364587667236257808) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288719529) (lf 783718699776720936) (lf 106115288719529) (lf 106115288719529)) (node (lf 679963) (lf 972885282054144068) (lf 679963) (lf 679963))) (node (node (lf 13356032135) (lf 3514795) (lf 8560262135479863541828) (lf 13356032135)) (node (lf 8412526037914533249156) (lf 819734302656217104) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744825) (lf 7896017207143898185774) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 8781388844198808289288) (lf 7047258181) (lf 7047258181))) (node (node (lf 7526974222789667537028) (lf 900803493190197272) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 100065759117336) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 112163071557696) (lf 14564270277) (lf 14564270277)) (node (lf 130307833233580) (lf 101164599672846) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516071190675) (lf 963864884028997667) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740197) (lf 8265006121918684200988) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 1071941932995690510) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711431637323710524) (lf 127554355527716) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1204363) (lf 3522871) (lf 1153052357497307172) (lf 1204363)) (node (lf 1269907) (lf 7526974222785304559632) (lf 1269907) (lf 1269907)) (node (lf 11584834534455200006170) (lf 8265042157312772997160) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241820701) (lf 1062977065811017832) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187370119) (lf 3285391) (lf 1153049061244076102) (lf 110511187370119)) (node (lf 8486285992611741450374) (lf 123154966773776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 8265060175009817395246) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 9002893888271801679880) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731956875) (lf 878301993364799516) (lf 9731956875) (lf 9731956875)) (node (lf 1433647) (lf 6346391615862070296604) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 117661435084876) (lf 13758980235) (lf 13758980235)) (node (lf 16443662515) (lf 1153029266276384782) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447000599) (lf 819754099167117364) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 6641602572536254922782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415315) (lf 10403102742) (lf 135804250415315) (lf 135804250415315)) (node (lf 3260675) (lf 107764488110136) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 1153049059096592422) (lf 4630814725)) (node (lf 10551960965571011592206) (lf 6715371526736136437776) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 532541) (lf 7084360466799689891884) (lf 532541) (lf 532541)) (node (lf 193520556818520) (lf 7969633025762309292040) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 7379454317793767399556) (lf 3473789) (lf 1153055660595642472) (lf 7379454317793767399556)) (node (lf 7046766629) (lf 7526983234382605828120) (lf 7046766629) (lf 7046766629)) (node (lf 12027736550504451858498) (lf 8265006135112823734324) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 9003074032256896827400) (lf 16577847527) (lf 16577847527))) (node (node (lf 9346855575561) (lf 900827138461597726) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 6420241642551826022428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13758931085) (lf 1044920334828765192) (lf 13758931085) (lf 13758931085)) (node (lf 134706416615604) (lf 101165002326036) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118207768879239) (lf 105558753960000) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968418967) (lf 7379508364282998194206) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106603545) (lf 15838961772) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195149) (lf 17181474884) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3490133) (lf 1153040264211398712) (lf 4764803079)) (node (lf 29140078370853) (lf 6715398548333900709904) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592287) (lf 105564659515436) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 91268592222216) (lf 1990885) (lf 1990885))) (node (node (lf 86321394720907) (lf 900827137522073616) (lf 86321394720907) (lf 86321394720907)) (node (lf 128104447385737) (lf 7084333434206809341976) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259986953) (lf 7896071254737473241142) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108407095464) (lf 130851279847436) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 14161436819) (lf 1008913530189774888) (lf 14161436819) (lf 14161436819)) (node (lf 3691421747) (lf 95667980976156) (lf 3691421747) (lf 3691421747)) (node (lf 1679505) (lf 1044920335097200652) (lf 1679505) (lf 1679505)) (node (lf 7986913337) (lf 108861718052886) (lf 7986913337) (lf 7986913337))) (node (node (lf 13745439023113) (lf 117658683621460) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543159) (lf 109961766567966) (lf 4362543159) (lf 4362543159)) (node (lf 5973286937) (lf 828753601303609382) (lf 5973286937) (lf 5973286937)) (node (lf 3391773) (lf 17181769832) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 155655) (lf 3178801) (lf 7969885242734605287460) (lf 155655)) (node (lf 119309428007061) (lf 7084234350616960499728) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703129) (lf 810740297540993064) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 1098986071620747332) (lf 1810587) (lf 1810587))) (node (node (lf 40133852274697) (lf 3342691) (lf 9003056050843736145988) (lf 40133852274697)) (node (lf 88858040197222780681601030) (lf 7527136352371890192400) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1153027620231151800) (lf 819750795330633774) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 7231871349203642138632) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582788) (lf 1008913529116033048) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7315234829) (lf 105563317338136) (lf 7315234829) (lf 7315234829)) (node (lf 119310502109321) (lf 8265105220901695832128) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307430383788) (lf 127552879132686) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 99516071190661) (lf 810743593928343587) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447573) (lf 7896125283639350624284) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974708232082422267924) (lf 10403086356) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577847487) (lf 135250937036836) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 1597587) (lf 3522875) (lf 1153022670817132582) (lf 1597587)) (node (lf 10478164998020038606868) (lf 6346391609265000529936) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548443) (lf 1008898681950863400) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 1071986464089030764) (lf 15101305037) (lf 15101305037))) (node (node (lf 92919001325701) (lf 3252619) (lf 1153056757825585222) (lf 92919001325701)) (node (lf 2751782949) (lf 6715317487938654404632) (lf 2751782949) (lf 2751782949)) (node (lf 46734412128261) (lf 11677630510) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274567) (lf 8707754990291166740488) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938927759) (lf 918820090991370268) (lf 96217938927759) (lf 96217938927759)) (node (lf 7449600047) (lf 7084261378811794538524) (lf 7449600047) (lf 7449600047)) (node (lf 59928551710789) (lf 15033172052) (lf 59928551710789) (lf 59928551710789)) (node (lf 1108019665060905138) (lf 1153030365788028942) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 47830836371463) (lf 963869287243235380) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424633159703) (lf 7895981169550786134046) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 891797948437413910) (lf 135804116164807) (lf 135804116164807)) (node (lf 3416479) (lf 129754720993336) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 1153055656166457382) (lf 13221568645)) (node (lf 87421510402190) (lf 7895963147455695224848) (lf 87421510402190) (lf 87421510402190)) (node (lf 4094009373) (lf 8264952087519248678956) (lf 4094009373) (lf 4094009373)) (node (lf 17248821469) (lf 9076437670186895654920) (lf 17248821469) (lf 17248821469))) (node (node (lf 11476770955) (lf 107214463729699) (lf 1153055660998295662) (lf 11476770955)) (node (lf 3825541129) (lf 86871619387416) (lf 3825541129) (lf 3825541129)) (node (lf 12027736550504384708614) (lf 918833285667848244) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 1153052355618258952) (lf 16577781927) (lf 16577781927))) (node (node (lf 1224988445433233416) (lf 10940039198) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3154485265) (lf 7527046286976412385308) (lf 3154485265) (lf 3154485265)) (node (lf 130305886822541) (lf 1107970729612066824) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986896951) (lf 127553281785876) (lf 7986896951) (lf 7986896951))) (node (node (lf 118209782145171) (lf 109956800512067) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 8264952079822667284510) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 16510050422) (lf 5973401673) (lf 5973401673)) (node (lf 3211535) (lf 134153707094086) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 9003074058645175894072) (lf 2617434119)) (node (lf 88255274414891845003001860) (lf 783705505637187600) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575607) (lf 7896125292435443646508) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 118756383326216) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093899) (lf 963877532305375248) (lf 112710479093899) (lf 112710479093899)) (node (lf 1044928033423917192) (lf 95667712540696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745161) (lf 7896125297933001785398) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 9002749775282748817420) (lf 15906726091) (lf 15906726091))) (node (node (lf 29139004465171) (lf 878297596391964716) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388627) (lf 810733700471226396) (lf 12282388627) (lf 12282388627)) (node (lf 15101173961) (lf 1107970729880502284) (lf 15101173961) (lf 15101173961)) (node (lf 7852597337) (lf 135249997512726) (lf 7852597337) (lf 7852597337))) (node (node (lf 48929945346057) (lf 1335380) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953542169) (lf 963857187447930910) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441666201) (lf 1044926383417786406) (lf 119311441666201) (lf 119311441666201)) (node (lf 3522845) (lf 17181802604) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 8707836070477622345764) (lf 1138821)) (node (lf 972878684850667668) (lf 83572547584016) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495992472) (lf 7896026211044618059816) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 120960373571738) (lf 1062958374113345606) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 79791760605864921497911300) (lf 3342697) (lf 1153055658179723332) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 900799095949033488) (lf 100617059377319) (lf 100617059377319)) (node (lf 1597507) (lf 7527136368864564609070) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 9002758780282980319240) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750411) (lf 878288799225069596) (lf 25840603750411) (lf 25840603750411)) (node (lf 130304812884133) (lf 7896125281440327368728) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012041) (lf 963880277192114248) (lf 15638012041) (lf 15638012041)) (node (lf 16040943791) (lf 135249460641806) (lf 16040943791) (lf 16040943791))) (node (node (lf 810733705035423890) (lf 900827139535339566) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 103915996881045) (lf 117658213859356) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 882790749048438804) (lf 48934106488855) (lf 48934106488855)) (node (lf 16510730430) (lf 108862791794726) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 7969885243834116915238) (lf 1409359877)) (node (lf 121506572181645) (lf 7084261372214724771856) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466539) (lf 123156577386536) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 76974940848136) (lf 6510338135) (lf 6510338135))) (node (node (lf 110511187435657) (lf 3506553) (lf 8781713147352444665944) (lf 110511187435657)) (node (lf 3825541159) (lf 7895909108658213191704) (lf 3825541159) (lf 3825541159)) (node (lf 125907571875973) (lf 7084369478396991160372) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 1153030365385375752) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671480971) (lf 10940022812) (lf 10671480971) (lf 10671480971)) (node (lf 131403384971431) (lf 8264852999531353325596) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285601153092) (lf 698139315229851656) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 958549) (lf 1153040261392826382) (lf 958549) (lf 958549))) (node (node (lf 84023517546408279848181766) (lf 13087703092) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104703966975552176150) (lf 7084333437505344225310) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108004270019068102) (lf 1098963531296833558) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3383707) (lf 17181376568) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 7969885253729721565240) (lf 11074183301)) (node (lf 319523) (lf 6641602564839673528336) (lf 319523) (lf 319523)) (node (lf 12953559213) (lf 819749695819005996) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 6124985639985762959368) (lf 876645) (lf 876645))) (node (node (lf 1155085) (lf 702640711203520528) (lf 1155085) (lf 1155085)) (node (lf 101716168335525) (lf 8264898033328603856920) (lf 101716168335525) (lf 101716168335525)) (node (lf 14430036103) (lf 1008905279020630068) (lf 14430036103) (lf 14430036103)) (node (lf 13282128667113555558440) (lf 82472767504396) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9731940489) (lf 878296496611885096) (lf 9731940489) (lf 9731940489)) (node (lf 4362444841) (lf 6641611578635998052380) (lf 4362444841) (lf 4362444841)) (node (lf 1663119) (lf 698140415009931276) (lf 1663119) (lf 1663119)) (node (lf 16577880279) (lf 135249863294996) (lf 16577880279) (lf 16577880279))) (node (node (lf 118209782145159) (lf 112161125466188) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 819741999237611550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 882795697320525860) (lf 6510288981) (lf 6510288981)) (node (lf 3293461) (lf 129756868477016) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 1153055657374416952) (lf 10134560903)) (node (lf 125905692598437) (lf 7084360451406527102992) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292335) (lf 11543412780) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 134149546344456) (lf 1925315) (lf 1925315))) (node (node (lf 95118293082253) (lf 13087408144) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154485291) (lf 7527082313574408159256) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 12214501430) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 1153052355886694412) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 900814488306475052) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 7527091322972686172188) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 738675560569667598) (lf 1728595) (lf 1728595)) (node (lf 1693418338862825528) (lf 1153040261929697302) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 48932092846101) (lf 14362632278) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825639449) (lf 6420241649148895789096) (lf 3825639449) (lf 3825639449)) (node (lf 119311374549144) (lf 140748629696550) (lf 119311374549144) (lf 119311374549144)) (node (lf 3522847) (lf 135256305746036) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 9003056033251550101540) (lf 1138823)) (node (lf 237595) (lf 6420169578360718196752) (lf 237595) (lf 237595)) (node (lf 499763) (lf 864783493069537320) (lf 499763) (lf 499763)) (node (lf 794717) (lf 140750777180230) (lf 794717) (lf 794717))) (node (node (lf 84122371432583) (lf 3309933) (lf 9002983994349209714758) (lf 84122371432583)) (node (lf 127004935774343) (lf 112159850332176) (lf 127004935774343) (lf 127004935774343)) (node (lf 680003) (lf 105564793733166) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 7305793433487435923464) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961448974183116652550) (lf 878296495806578716) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1062944631225090188) (lf 10201235480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7181279307) (lf 123158724870216) (lf 7181279307) (lf 7181279307)) (node (lf 1958063) (lf 7969741115451901263886) (lf 1958063) (lf 1958063))) (node (node (lf 1237015) (lf 11677319203) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 7379454321087469649950) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 1062934734143586324) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3187075) (lf 130853024677926) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 9002983976757023670310) (lf 2483134469)) (node (lf 990895282651873420) (lf 8264852992934283558928) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548349) (lf 783720898799976492) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348696) (lf 78074452492296) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379382255801213173892) (lf 3375485) (lf 9076897081329353392216) (lf 7379382255801213173892)) (node (lf 57728185999399) (lf 6641539518842936737816) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026930679425286276) (lf 7379562419573154644020) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 9002983960264349253640) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222791) (lf 878296495940796446) (lf 11745222791) (lf 11745222791)) (node (lf 855780147877691534) (lf 7084306414808068325404) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249124504285601103884) (lf 828747552714588168) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16443654372) (lf 1153055654555844622) (lf 16443654372) (lf 16443654372))) (node (node (lf 87421443301511) (lf 12215148598) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107859607) (lf 7895990176750040891422) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108003719927611542) (lf 13154607172) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260681) (lf 129755526299716) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3490125) (lf 8707836081472738623544) (lf 1105927)) (node (lf 1368227) (lf 7527046280379342618640) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 7527136367765052981292) (lf 12684992669) (lf 12684992669)) (node (lf 843811) (lf 82472499068936) (lf 843811) (lf 843811))) (node (node (lf 42333143932933) (lf 774708755769425936) (lf 42333143932933) (lf 42333143932933)) (node (lf 128105521160359) (lf 8264916047727113371672) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729259987013) (lf 123157382692916) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542568) (lf 108861046964236) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12013707411) (lf 878300894658461736) (lf 12013707411) (lf 12013707411)) (node (lf 11215908652483279650832) (lf 7527055294175667142684) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 16040648847) (lf 828747552983023628) (lf 16040648847) (lf 16040648847)) (node (lf 16577650871) (lf 90170020102166) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026202252887867526) (lf 1008918477656555596) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 864777995511398430) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385241) (lf 1062939682415673380) (lf 5973385241) (lf 5973385241)) (node (lf 3375385) (lf 17181638744) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 8707755023276515573828) (lf 11208351879)) (node (lf 125906229502117) (lf 98965710602256) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564847) (lf 6715425586424339398702) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 6789140484234552836104) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479093893) (lf 878296495538143256) (lf 112710479093893) (lf 112710479093893)) (node (lf 15772000427) (lf 7084369463003828371480) (lf 15772000427) (lf 15772000427)) (node (lf 13490512009) (lf 7896107289032050409536) (lf 13490512009) (lf 13490512009)) (node (lf 13429720636300764741676) (lf 7305586271203111387150) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46732801187861) (lf 918841537910636588) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987297813) (lf 100066027552796) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771729391762) (lf 891797947900542990) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 208914994790492) (lf 101166076067876) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10330573028832560971784) (lf 15033172035) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825541145) (lf 7527046293573482151976) (lf 3825541145) (lf 3825541145)) (node (lf 761939) (lf 1071957876786708536) (lf 761939) (lf 761939)) (node (lf 3309861) (lf 7969741127546529169444) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 8560118002699601379364) (lf 90117)) (node (lf 119309428007063) (lf 6420151563962208682000) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719513) (lf 7895990182247599030312) (lf 106115288719513) (lf 106115288719513)) (node (lf 12765570287955020955674) (lf 1044942876092203076) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 7305658333200028598407) (lf 3539297) (lf 8707836088069808390212) (lf 7305658333200028598407)) (node (lf 8412526040113556504708) (lf 8264961079325340647440) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 8264952088618760306734) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258149) (lf 9002749773083725561864) (lf 7047258149) (lf 7047258149))) (node (node (lf 7527046280383705464964) (lf 918817891968114712) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3020251173) (lf 864774696976515096) (lf 3020251173) (lf 3020251173)) (node (lf 15638012101) (lf 963875879145603136) (lf 15638012101) (lf 15638012101)) (node (lf 1067481769849749676) (lf 107761669537806) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339626131) (lf 11543085091) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 105563585773596) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 1098963530759962638) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249001711) (lf 129753378816036) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 1335435) (lf 3359035) (lf 1153055656032239652) (lf 1335435)) (node (lf 1269899) (lf 702640712344371216) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 109962437656616) (lf 1564861) (lf 1564861)) (node (lf 761933) (lf 1071984265065775208) (lf 761933) (lf 761933))) (node (node (lf 110512261111943) (lf 3309935) (lf 1153051260267364422) (lf 110512261111943)) (node (lf 8486322021408760414342) (lf 5829873772398985314328) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 112161863598126) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 1153029265873731592) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87420906365063) (lf 864780749122306076) (lf 87420906365063) (lf 87420906365063)) (node (lf 3154468903) (lf 6420178592157042720796) (lf 3154468903) (lf 3154468903)) (node (lf 1925323) (lf 123158993305676) (lf 1925323) (lf 1925323)) (node (lf 16577880275) (lf 7969885230639977381902) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327059) (lf 864790095440904244) (lf 30238650327059) (lf 30238650327059)) (node (lf 1499191) (lf 6715389548831227346974) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 738675561106538518) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293443) (lf 108863999754296) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 8781713119864653971494) (lf 9463472261)) (node (lf 10551960982613777399830) (lf 7084306408210998558736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 7527082324569524437036) (lf 4094074925) (lf 4094074925)) (node (lf 193520556802136) (lf 8707502788712033533960) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 1138699) (lf 3506557) (lf 1153056760107286632) (lf 1138699)) (node (lf 31338833158153) (lf 711652309645639704) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027664485213765386246) (lf 105565196386356) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911047) (lf 1153051256106614792) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973581) (lf 918841536971112478) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 6641602571436743295004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906611405) (lf 1062934733338279944) (lf 15906611405) (lf 15906611405)) (node (lf 16443539636) (lf 107762072190996) (lf 16443539636) (lf 16443539636))) (node (node (lf 118209782161559) (lf 12886237248) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322663) (lf 7527082316872943042590) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 15973179502) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 118760544075846) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3539285) (lf 9003056044246666379320) (lf 1543626759)) (node (lf 88253503491431971867082756) (lf 7084333429808762830864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309039) (lf 7527172396562072010796) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 101164197019656) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743115) (lf 918813493921603600) (lf 95117487743115) (lf 95117487743115)) (node (lf 128105521160329) (lf 783709903683698712) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745221) (lf 8265006136212335362102) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 134149814779916) (lf 1925227) (lf 1925227))) (node (node (lf 7748434236364146507923) (lf 11275624488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 7084360458003596869660) (lf 12282405043) (lf 12282405043)) (node (lf 1843401) (lf 1062934733606715404) (lf 1843401) (lf 1843401)) (node (lf 7986815065) (lf 118757322850326) (lf 7986815065) (lf 7986815065))) (node (node (lf 31337759301653) (lf 117653516222531) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772715033) (lf 918821191039942686) (lf 31339772715033) (lf 31339772715033)) (node (lf 103971162662587912732344344) (lf 882796796832153638) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3440925) (lf 130857722298476) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548883) (lf 3211569) (lf 9002902910864219226148) (lf 548883)) (node (lf 119309428007049) (lf 7379382255796850196496) (lf 119309428007049) (lf 119309428007049)) (node (lf 101716973658265) (lf 8264952085320225423400) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728715) (lf 1107993270875504708) (lf 1728715) (lf 1728715))) (node (node (lf 40134926016521) (lf 3178857) (lf 1153049061109858372) (lf 40134926016521)) (node (lf 88859811120685952419553314) (lf 864770298930003984) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140750441922748) (lf 7896026214343152943150) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 7305658325498614562824) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 10939990040) (lf 1171471) (lf 1171471)) (node (lf 59926403915789) (lf 900803493995544600) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 117660629778496) (lf 128106595131529) (lf 128106595131529)) (node (lf 201218077835366) (lf 129751902421006) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 99516339626117) (lf 810743601377476654) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 112160655638556) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400518164) (lf 738675560972320788) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17181884654) (lf 17181212708) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7305793449980110340134) (lf 7158066364012550996100)) (node (lf 10478164998020038606860) (lf 6420178585559972954128) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 11274977320) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1099008061853302892) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370117) (lf 3408249) (lf 9003056061838852423768) (lf 110511187370117)) (node (lf 31338833174565) (lf 7084252369413516525592) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 8265105211006091182126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 8781541966586139164680) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671497359) (lf 85767544659996) (lf 10671497359) (lf 10671497359)) (node (lf 7449468943) (lf 7526983236581629083676) (lf 7449468943) (lf 7449468943)) (node (lf 42336231399437) (lf 123159664394326) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 8781623034677966864398) (lf 2007157) (lf 2007157))) (node (node (lf 47832447049751) (lf 1008905283517022260) (lf 47832447049751) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 94568603549726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 972862741730230294) (lf 118211661586583) (lf 118211661586583)) (node (lf 3449251) (lf 130854232637496) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 7305793459875714990136) (lf 10000375941)) (node (lf 104464276209814) (lf 8264898028930557345808) (lf 104464276209814) (lf 104464276209814)) (node (lf 499757) (lf 98967589650476) (lf 499757) (lf 499757)) (node (lf 17248821465) (lf 1152999579059339272) (lf 17248821465) (lf 17248821465))) (node (node (lf 13624254603) (lf 123158389325859) (lf 1153056760509939822) (lf 13624254603)) (node (lf 7046897705) (lf 6715371531134182948888) (lf 7046897705) (lf 7046897705)) (node (lf 14430052551) (lf 7896125296833490157620) (lf 14430052551) (lf 14430052551)) (node (lf 15503777959) (lf 1153055654153191432) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 10603749406) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362461225) (lf 774704903452196892) (lf 4362461225) (lf 4362461225)) (node (lf 8707854107422429315212) (lf 140747891343368) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798679) (lf 129752305074196) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488007) (lf 963880284506996808) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 98966650126366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 2097307) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244303) (lf 135253218738246) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 1153051259327840312) (lf 4764917767)) (node (lf 88255274414894044026257412) (lf 7895990169053459496976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 112161729380396) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 127552476479496) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835723) (lf 1008913528579162128) (lf 112711552835723) (lf 112711552835723)) (node (lf 1044936279962468488) (lf 6715425574329711493144) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12101460469257547055112) (lf 8265060179407863906358) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906726059) (lf 1153011673955860492) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190509587) (lf 810742501865848876) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308953267) (lf 7896017197248293535772) (lf 16308953267) (lf 16308953267)) (node (lf 13758963857) (lf 698139315632504846) (lf 13758963857) (lf 13758963857)) (node (lf 7852597305) (lf 17181098006) (lf 7852597305) (lf 7852597305))) (node (node (lf 48932092846103) (lf 688195) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362543157) (lf 10603888670) (lf 4362543157) (lf 4362543157)) (node (lf 123709622395033) (lf 1062940781927301158) (lf 123709622395033) (lf 123709622395033)) (node (lf 3359007) (lf 134156391448686) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 9002983975657512042532) (lf 1204357)) (node (lf 7969822186296669536392) (lf 5829873768000938803216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 833265998702641304) (lf 8264961092519480180776) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1810525) (lf 1071965573368102982) (lf 1810525) (lf 1810525))) (node (node (lf 79791760605869319544422404) (lf 3178861) (lf 8560262136579375169606) (lf 79791760605869319544422404)) (node (lf 96218610196615) (lf 7896107262643771342864) (lf 96218610196615) (lf 96218610196615)) (node (lf 565315) (lf 864786791604420654) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1153012773199069192) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750407) (lf 756694358065217564) (lf 25840603750407) (lf 25840603750407)) (node (lf 130303739076749) (lf 112160387203096) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906121) (lf 1008916274136907848) (lf 128107668906121) (lf 128107668906121)) (node (lf 1958119) (lf 17181032462) (lf 1958119) (lf 1958119))) (node (node (lf 810731505810817156) (lf 918841538044854318) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460757) (lf 123155772080156) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 891797948303196180) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248821441) (lf 118758396592166) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 1153030367398641702) (lf 2483101701)) (node (lf 846763051944411276) (lf 7379409277394614468624) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466523) (lf 6641611587432091074604) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 8707493781512778776584) (lf 6510338079) (lf 6510338079))) (node (node (lf 110512261177481) (lf 3539321) (lf 9003074076237361938520) (lf 110512261177481)) (node (lf 2751782921) (lf 8264843990133075312664) (lf 2751782921) (lf 2751782921)) (node (lf 1026932878649893058) (lf 7379517383576880857140) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986798663) (lf 8560262102494514708488) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745222795) (lf 10469531676) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971407) (lf 86871887822876) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249052438445024641036) (lf 10402988040) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 958517) (lf 9003074035555431710734) (lf 958517) (lf 958517))) (node (node (lf 87421443301523) (lf 100066497560630) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407757334) (lf 7379481342685233922078) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 972895731106496662) (lf 11007123492) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178761) (lf 108864805060676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 9002902921859335503928) (lf 13221666949)) (node (lf 352291) (lf 6715389541134645952528) (lf 352291) (lf 352291)) (node (lf 12953559197) (lf 7896026213243641315372) (lf 12953559197) (lf 12953559197)) (node (lf 827459) (lf 7305577260705321746440) (lf 827459) (lf 827459))) (node (node (lf 24740957921293) (lf 878287698908119056) (lf 24740957921293) (lf 24740957921293)) (node (lf 92919941079177) (lf 92369177608216) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 12080283700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608430249) (lf 90169349013516) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 79724123619464) (lf 783718705078321192) (lf 79724123619464) (lf 79724123619464)) (node (lf 3020234769) (lf 6715398554930970476572) (lf 3020234769) (lf 3020234769)) (node (lf 1958087) (lf 10403020812) (lf 1958087) (lf 1958087)) (node (lf 16577880247) (lf 17181081620) (lf 16577880247) (lf 16577880247))) (node (node (lf 6715326495144419672198) (lf 112155823800387) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1515577) (lf 100066161770526) (lf 1515577) (lf 1515577)) (node (lf 53332287332377) (lf 891802896575283236) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 130856380121176) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 1153056756886061112) (lf 11208302727)) (node (lf 99517145063557) (lf 7527082309176361648144) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 8265105209906579554348) (lf 12819292319) (lf 12819292319)) (node (lf 1925283) (lf 135249057988616) (lf 1925283) (lf 1925283))) (node (node (lf 112710479126669) (lf 702645109250031640) (lf 112710479126669) (lf 112710479126669)) (node (lf 7181033515) (lf 810731501447970840) (lf 7181033515) (lf 7181033515)) (node (lf 110514274869385) (lf 117659958689846) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742797) (lf 81373390077966) (lf 7315742797) (lf 7315742797))) (node (node (lf 46731190542357) (lf 900827139401121836) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 819740899725983772) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 747682759824424974) (lf 5839167571) (lf 5839167571)) (node (lf 1693418338862694456) (lf 1153052356557783062) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 48932092846089) (lf 14362894422) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953443865) (lf 6641602578033813061672) (lf 35737953443865) (lf 35737953443865)) (node (lf 1008925627905540248) (lf 882806692436803640) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3178789) (lf 17181868148) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1153049058962374692) (lf 1204359)) (node (lf 253979) (lf 6641530507245635469328) (lf 253979) (lf 253979)) (node (lf 499739) (lf 105564391079976) (lf 499739) (lf 499739)) (node (lf 6510321693) (lf 1044953871208480856) (lf 6510321693) (lf 6510321693))) (node (node (lf 92918464454791) (lf 3342701) (lf 9076770970644182138950) (lf 92918464454791)) (node (lf 100617059360903) (lf 1008885487811330064) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 900815588623450158) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 7969876220142187741192) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448981879765196806) (lf 783712100156727324) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1062952877763674252) (lf 8265105198911463276568) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5167996939) (lf 963882476215369804) (lf 5167996939) (lf 5167996939)) (node (lf 1990771) (lf 1153012773601722382) (lf 1990771) (lf 1990771))) (node (node (lf 17044108140563) (lf 11678277678) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759956) (lf 7527028273677414498334) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 1071941933398343700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 134151559610406) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 9076770953051996094502) (lf 4630618117)) (node (lf 8117414155484147122316) (lf 86871082516496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 7895990184446622285868) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348696) (lf 6051171642093026263048) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379454313395251101828) (lf 3391869) (lf 1153055659521900632) (lf 7379454313395251101828)) (node (lf 57727112241161) (lf 6715326495137909162008) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026932878448541828) (lf 7527136372163099492404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 1153040260990173192) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745353871) (lf 878297595452440606) (lf 11745353871) (lf 11745353871)) (node (lf 1071961176664260774) (lf 7527028272577902870556) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13758980293) (lf 882790748243132424) (lf 13758980293) (lf 13758980293)) (node (lf 134706416615604) (lf 1153056754067488782) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 100615985504407) (lf 900825483422752832) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669479) (lf 8264925058224903012382) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 13288824902) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 130855037943876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 8781623057767711047736) (lf 1006706695)) (node (lf 1400995) (lf 774698306382430224) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 864785692092792876) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 8707538817509052563464) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217805837) (lf 878296495001272336) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447402121) (lf 94568200896536) (lf 128104447402121) (lf 128104447402121)) (node (lf 40136939708425) (lf 7379562420672666271798) (lf 40136939708425) (lf 40136939708425)) (node (lf 1049465172316979368) (lf 118756651761676) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161191059) (lf 878307491728326696) (lf 14161191059) (lf 14161191059)) (node (lf 1369129474180087848) (lf 783712102706954268) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 130855441318030) (lf 882790748511567884) (lf 130855441318030) (lf 130855441318030)) (node (lf 1112522164304265398) (lf 91269531746326) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551489900678) (lf 1008918479804039244) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655861) (lf 7896071241543333707806) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 1071946881670430756) (lf 6510288969) (lf 6510288969)) (node (lf 3408153) (lf 129757942218856) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 9002902928456405270596) (lf 13355835527)) (node (lf 6641602578041397330052) (lf 7084369458605781860368) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564831) (lf 7084360467899201519662) (lf 1564831) (lf 1564831)) (node (lf 1876069) (lf 7305649318299359805448) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 878297595049787416) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452171) (lf 819738700702728216) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 109964048269376) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307900154029) (lf 1153003977508569102) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 83418980732527781374738436) (lf 94568939421740) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337380) (lf 7527136358968959959068) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 972862741193359374) (lf 64327403610181) (lf 64327403610181)) (node (lf 208914994790460) (lf 107763145932836) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 84122774184073) (lf 15033983072) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719541) (lf 94569274638376) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 1098979474550980664) (lf 761931) (lf 761931)) (node (lf 3326245) (lf 8560036937906308562980) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 1153022670682914852) (lf 548869)) (node (lf 101715094446217) (lf 6641512492847125954576) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107875993) (lf 95668786282536) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810643) (lf 1062957274601717828) (lf 1810643) (lf 1810643))) (node (node (lf 1122313) (lf 3162467) (lf 9002983993249698086980) (lf 1122313)) (node (lf 1368103) (lf 100065222246416) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 98967723868206) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 1153011673687425032) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980976582794) (lf 918841536568459288) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3020201997) (lf 7896071238244798824472) (lf 3020201997) (lf 3020201997)) (node (lf 13490495625) (lf 1008911876090396736) (lf 13490495625) (lf 13490495625)) (node (lf 130307833036972) (lf 108861181181966) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 86321931657349) (lf 11544059948) (lf 86321931657349) (lf 86321931657349)) (node (lf 99517816152213) (lf 900805693018800156) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 1107970730014720014) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17249001663) (lf 130852890460196) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1597579) (lf 3391803) (lf 7969822193439333613606) (lf 1597579)) (node (lf 1286173) (lf 85771570872336) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 8265060171711282511912) (lf 1548467) (lf 1548467)) (node (lf 6241755165) (lf 1099005862830047336) (lf 6241755165) (lf 6241755165))) (node (node (lf 84122371432581) (lf 3342703) (lf 1153052359779008582) (lf 84122371432581)) (node (lf 8486322024707295297670) (lf 6198808653873847435288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 963865983540953134) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 7969885227341442498568) (lf 1892455) (lf 1892455))) (node (node (lf 96216999387271) (lf 900805692213452828) (lf 96216999387271) (lf 96216999387271)) (node (lf 3154436111) (lf 6641539521041959993372) (lf 3154436111) (lf 3154436111)) (node (lf 1663115) (lf 1008923970718318676) (lf 1663115) (lf 1663115)) (node (lf 16577880243) (lf 8707754993589701623822) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836371475) (lf 98966985932852) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772698647) (lf 7084324430306089467934) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 747682760361295894) (lf 119311441649815) (lf 119311441649815)) (node (lf 3318163) (lf 118759604551736) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 1153051258119880742) (lf 10000343173)) (node (lf 10551960982613777399822) (lf 7379454313390888255504) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 810742496564248620) (lf 4094074909) (lf 4094074909)) (node (lf 15101305049) (lf 8781289765007005958152) (lf 15101305049) (lf 15101305049))) (node (node (lf 1006739467) (lf 3539325) (lf 1153052362329145452) (lf 1006739467)) (node (lf 57728185999397) (lf 7895918115857467949080) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027736542807803314182) (lf 900818887158333492) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911015) (lf 9003083039456151584776) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973577) (lf 89620801552414) (lf 1140973577) (lf 1140973577)) (node (lf 3154485289) (lf 6715389547731715719196) (lf 3154485289) (lf 3154485289)) (node (lf 14832738445) (lf 1071941932593037320) (lf 14832738445) (lf 14832738445)) (node (lf 2023543) (lf 108861583835156) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 12885450816) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 810734799982854174) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288983) (lf 16375513115) (lf 6510288983) (lf 6510288983)) (node (lf 3293453) (lf 127556637229126) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 9076843020541638803512) (lf 2617368583)) (node (lf 88255274414894044227608610) (lf 7379481334988652527632) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228309023) (lf 109962706092076) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 107761266884616) (lf 1876131) (lf 1876131))) (node (node (lf 112709673787531) (lf 89619862028304) (lf 112709673787531) (lf 112709673787531)) (node (lf 828755251310133384) (lf 7895990173451506008088) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933166948361) (lf 105565330604086) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449976939) (lf 135249326424076) (lf 7449976939) (lf 7449976939))) (node (node (lf 1220629) (lf 13087604776) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 7379508363183486566428) (lf 12148170899) (lf 12148170899)) (node (lf 1646737) (lf 1071941932861472780) (lf 1646737) (lf 1646737)) (node (lf 7986815033) (lf 127553416003606) (lf 7986815033) (lf 7986815033))) (node (node (lf 48929945346069) (lf 123156241842260) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825655833) (lf 7896125284738862252062) (lf 3825655833) (lf 3825655833)) (node (lf 123709622509769) (lf 891803996086911014) (lf 123709622509769) (lf 123709622509769)) (node (lf 3473693) (lf 134156257230956) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 9076689887159191650340) (lf 77978150488493595035746308)) (node (lf 828746454143238280) (lf 684626313834856464) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288604825) (lf 98967321215016) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728667) (lf 972886381565771846) (lf 1728667) (lf 1728667))) (node (node (lf 79790579942186610048679940) (lf 3211625) (lf 1153051260133146692) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 8265006115321614434320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441922744) (lf 8264961095818015064110) (lf 140750441922744) (lf 140750441922744)) (node (lf 6778560549) (lf 7969741112153366380552) (lf 6778560549) (lf 6778560549))) (node (node (lf 25839664226315) (lf 10201096216) (lf 25839664226315) (lf 25839664226315)) (node (lf 95119232770189) (lf 8265042148516679974936) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638143177) (lf 123158187999296) (lf 15638143177) (lf 15638143177)) (node (lf 1648378493627318318) (lf 130851414065166) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 6641530511650192507012) (lf 878301994572759086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 10469670940) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 747682760227078164) (lf 1761367) (lf 1761367)) (node (lf 17181884606) (lf 101166210285606) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 1089541) (lf 3375425) (lf 7969876236634862157862) (lf 1089541)) (node (lf 85837127663780156267462668) (lf 6641539514444890226704) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 8265105207707556298792) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 1099009161364930670) (lf 14832738461) (lf 14832738461))) (node (node (lf 110512261111941) (lf 3424633) (lf 9076843038133824847960) (lf 110512261111941)) (node (lf 22542605918217) (lf 7379400274593406222360) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 117659421818926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986864231) (lf 9002902895471056437256) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745239183) (lf 107212853379100) (lf 11745239183) (lf 11745239183)) (node (lf 61026049777679) (lf 711654508668895260) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 698134917183275016) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679253) (lf 9002983963562884136974) (lf 7852679253) (lf 7852679253))) (node (node (lf 84023517546408279848181778) (lf 1008913530995081268) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 93696104730989123407855654) (lf 6641611579735509680158) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164759) (lf 1044920335768289302) (lf 135804116164759) (lf 135804116164759)) (node (lf 3514795) (lf 134152767569976) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 7969876246530466807864) (lf 11074117765)) (node (lf 104464276209806) (lf 92368640737296) (lf 104464276209806) (lf 104464276209806)) (node (lf 499741) (lf 7084369473998944649260) (lf 499741) (lf 499741)) (node (lf 140752589652184) (lf 81372987424776) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 11476787339) (lf 684626312694005776) (lf 1153056760912593012) (lf 11476787339)) (node (lf 7046766601) (lf 7379454317788934766616) (lf 7046766601) (lf 7046766601)) (node (lf 118210990497927) (lf 112162266251316) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 78074720927756) (lf 1908841) (lf 1908841))) (node (node (lf 9731956877) (lf 13087522846) (lf 9731956877) (lf 9731956877)) (node (lf 3154452497) (lf 7895981168451274506268) (lf 3154452497) (lf 3154452497)) (node (lf 1663175) (lf 698136016963354636) (lf 1663175) (lf 1663175)) (node (lf 7986798647) (lf 130851816718356) (lf 7986798647) (lf 7986798647))) (node (node (lf 118208171532423) (lf 13422362691) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 7084369466302363254814) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401625) (lf 747687708499165220) (lf 5973401625) (lf 5973401625)) (node (lf 3457297) (lf 17181491270) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3211609) (lf 1153052358839484472) (lf 4765048839)) (node (lf 99517413531813) (lf 8264925050528321617936) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575583) (lf 963864884029325356) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 129751499767816) (lf 1892515) (lf 1892515))) (node (node (lf 86321394720901) (lf 10939924496) (lf 86321394720901) (lf 86321394720901)) (node (lf 1044936279962452104) (lf 7084360455804573614104) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13490512069) (lf 112162400469046) (lf 13490512069) (lf 13490512069)) (node (lf 16040943787) (lf 1153012773467504652) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801122323) (lf 810742495423397932) (lf 46732801122323) (lf 46732801122323)) (node (lf 16308920467) (lf 8264952078723155656732) (lf 16308920467) (lf 16308920467)) (node (lf 15101173905) (lf 698140415144149006) (lf 15101173905) (lf 15101173905)) (node (lf 7852466233) (lf 9002758787979561713686) (lf 7852466233) (lf 7852466233))) (node (node (lf 31337759285257) (lf 1597524) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638497305) (lf 117658348077086) (lf 31339638497305) (lf 31339638497305)) (node (lf 123159866687688) (lf 1071947981182058534) (lf 123159866687688) (lf 123159866687688)) (node (lf 3408159) (lf 135255903092846) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 9076770951952484466724) (lf 1335429)) (node (lf 972878684850667656) (lf 6198808649475800924176) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495894168) (lf 100066832859176) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510321749) (lf 1098987171132375110) (lf 6510321749) (lf 6510321749))) (node (node (lf 79791760605869320014209030) (lf 3195245) (lf 8707836089169320017990) (lf 79791760605869320014209030)) (node (lf 127005338443943) (lf 109960827043856) (lf 127005338443943) (lf 127005338443943)) (node (lf 581699) (lf 7896071250339426730030) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 8560117987306438590472) (lf 15638241445) (lf 15638241445))) (node (node (lf 81604190059559036492267526) (lf 878294296783290396) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 846771849111306380) (lf 963853888913047576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262138234951729288) (lf 13422461000) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911023) (lf 7305649321597894688782) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733704834072708) (lf 95663149137955) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702322458773) (lf 6420223629252828135454) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 972862741596012564) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248813248) (lf 127554489745446) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 8707836071577133973542) (lf 4630585349)) (node (lf 990878240020267148) (lf 7526983229984559317008) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1400987) (lf 7084333445201925619756) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 5460875831733246869512) (lf 6376054815) (lf 6376054815))) (node (node (lf 110512261243017) (lf 3187075) (lf 1153051261475323992) (lf 110512261243017)) (node (lf 7046766631) (lf 85772107743256) (lf 7046766631) (lf 7046766631)) (node (lf 918844288368394372) (lf 8264961099116549947444) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986798631) (lf 8707836055084459556872) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911367) (lf 13087506460) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458746023) (lf 6346436651858344083484) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124496039062568972) (lf 738675560167014408) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7852433461) (lf 1153051256509267982) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615582834835) (lf 100061195821110) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 7527055295275178770462) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108004270019068054) (lf 11141341222) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211529) (lf 118760409858116) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3440973) (lf 1153030368606601272) (lf 13221798021)) (node (lf 417827) (lf 7084324422609508073488) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 8264961094718503436332) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 8707529810309797806088) (lf 876647) (lf 876647))) (node (node (lf 42333143965709) (lf 756694357259911184) (lf 42333143965709) (lf 42333143965709)) (node (lf 128104447402149) (lf 6641602569237720039448) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 8265105214304626065460) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 91268860657676) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1543675923) (lf 878297596123529256) (lf 1543675923) (lf 1543675923)) (node (lf 4362444817) (lf 7084333436405832597532) (lf 4362444817) (lf 4362444817)) (node (lf 1630351) (lf 738675560435449868) (lf 1630351) (lf 1630351)) (node (lf 16577781975) (lf 7969885233938512265236) (lf 16577781975) (lf 16577781975))) (node (node (lf 7895918115861830975622) (lf 112163272949836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558581) (lf 7379562407478526738462) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385289) (lf 972867689868099620) (lf 5973385289) (lf 5973385289)) (node (lf 3211543) (lf 134154915053656) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 7969885260326791331908) (lf 13355786375)) (node (lf 125906229469349) (lf 810727103401459728) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564855) (lf 117659287601196) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 17180983304) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 878287699444989976) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745468587) (lf 8264952076524132401176) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 123157516910646) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 82472901722126) (lf 7315693645) (lf 7315693645))) (node (node (lf 46732801155093) (lf 918828887084204067) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864357) (lf 7896026204447548293148) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 828747553117241358) (lf 16309215443) (lf 16309215443)) (node (lf 1693418338057388088) (lf 1153055655092715542) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10330573028832560988180) (lf 15033172003) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543145) (lf 7084324435803647606824) (lf 4362543145) (lf 4362543145)) (node (lf 123159866572952) (lf 891813891691561016) (lf 123159866572952) (lf 123159866572952)) (node (lf 3195173) (lf 17181884534) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 9003074047650059616292) (lf 1335431)) (node (lf 1286299) (lf 6715317483540607893520) (lf 1286299) (lf 1286299)) (node (lf 516147) (lf 900812290088566824) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 1071975468972752984) (lf 6241820749) (lf 6241820749))) (node (node (lf 110510650499207) (lf 3162479) (lf 1153040265150922822) (lf 110510650499207)) (node (lf 6715398561535624495238) (lf 9664364560) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630403) (lf 109962840309806) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 8560172030501967134728) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 878297595318222876) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 117657945423896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 1008918473160163404) (lf 1679563) (lf 1679563)) (node (lf 16577896691) (lf 7969822180245194080270) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650343447) (lf 11677491246) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002839869819446395028) (lf 92369580261406) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215052822) (lf 1098963531162615828) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3219847) (lf 135251071254566) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 1153040263003439142) (lf 2483200005)) (node (lf 1302559) (lf 6346436645261274316816) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 8264925065921484406828) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348696) (lf 6124958618387998687240) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379454317793297612932) (lf 3416479) (lf 1153056759033544792) (lf 7379454317793297612932)) (node (lf 3825541157) (lf 7084261376612771282968) (lf 3825541157) (lf 3825541157)) (node (lf 1630279) (lf 864790090139303988) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 9003056017858387312648) (lf 15638257863) (lf 15638257863))) (node (node (lf 6420178585566483398790) (lf 810737553727979550) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071952929991475342) (lf 8264898035527627112476) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832738501) (lf 891797947497889800) (lf 14832738501) (lf 14832738501)) (node (lf 16443654324) (lf 82473304375316) (lf 16443654324) (lf 16443654324))) (node (node (lf 118208171548823) (lf 900827140743299136) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669463) (lf 95668115193886) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 14496784472) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 134153572876356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3424597) (lf 9002983986652628320312) (lf 1543577607)) (node (lf 1466531) (lf 7895981161854204739600) (lf 1466531) (lf 1466531)) (node (lf 4362592311) (lf 7896071249239915102252) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 8781325793804024987656) (lf 1892581) (lf 1892581))) (node (node (lf 80999653353768227677749252) (lf 864770297789153296) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716168319113) (lf 6641611576436974796824) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745223) (lf 7527136373262611120182) (lf 57730333745223) (lf 57730333745223)) (node (lf 1049465172316979368) (lf 127552744914956) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013723795) (lf 918826693899681832) (lf 12013723795) (lf 12013723795)) (node (lf 1369119578441187344) (lf 7895990175650529263644) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1679561) (lf 891797947766325260) (lf 1679561) (lf 1679561)) (node (lf 7986913385) (lf 101165136543766) (lf 7986913385) (lf 7986913385))) (node (node (lf 7896026205551422750854) (lf 13690830915) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953558569) (lf 105563719991326) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287234073) (lf 1098968479434702884) (lf 53332287234073) (lf 53332287234073)) (node (lf 3424537) (lf 134155988795496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 9076689904751377694788) (lf 11208417415)) (node (lf 8412526040113757855906) (lf 7379517363785671557136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 7527082325669036064814) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 7969732104954111623176) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552966797) (lf 878300893584719896) (lf 112711552966797) (lf 112711552966797)) (node (lf 15772016811) (lf 7896026202248525037592) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 918839882737614912) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307497500845) (lf 90169483231246) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 83418980840614172431630340) (lf 94563637682220) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 864776895999770652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 1044920335231418382) (lf 48933972254741) (lf 48933972254741)) (node (lf 208914994659388) (lf 108862657576996) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 101715094462613) (lf 5756068777307456864272) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107974313) (lf 7084333443002902364200) (lf 101717107974313) (lf 101717107974313)) (node (lf 778323) (lf 140749837656120) (lf 778323) (lf 778323)) (node (lf 3162407) (lf 9002758795676143108132) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 1153029267752779812) (lf 90119)) (node (lf 119307280490633) (lf 6715299469142098378768) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288703145) (lf 7379508369780556333096) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810635) (lf 1071964473856475204) (lf 1810635) (lf 1810635))) (node (node (lf 22541666230281) (lf 3309923) (lf 1153040265016705092) (lf 22541666230281)) (node (lf 30239724216359) (lf 7379562399781945344016) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151800) (lf 7527091332868290822190) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 6789149491433807593480) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046286980775231620) (lf 83568521404440) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7315234853) (lf 8265006119719660945432) (lf 7315234853) (lf 7315234853)) (node (lf 128107668906181) (lf 12885590080) (lf 128107668906181) (lf 128107668906181)) (node (lf 1067481769849749676) (lf 118756785979406) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339658901) (lf 13087637548) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447589) (lf 109961632350236) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632852) (lf 698140415546802196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248936127) (lf 134151425392676) (lf 17248936127) (lf 17248936127)))) (node (node (node (lf 1335443) (lf 3440955) (lf 8560118003799113007142) (lf 1335443)) (node (lf 10478164980977407000588) (lf 6198817656675055681552) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548459) (lf 112161460944936) (lf 1548459) (lf 1548459)) (node (lf 761885) (lf 1108013062084804712) (lf 761885) (lf 761885))) (node (node (lf 92918464454789) (lf 3482023) (lf 1153055658313941062) (lf 92918464454789)) (node (lf 1384489) (lf 6641530511643681980440) (lf 1384489) (lf 1384489)) (node (lf 55531042086981) (lf 1008901980485746734) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 8560181037701221892104) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956871) (lf 900827138327379996) (lf 9731956871) (lf 9731956871)) (node (lf 7449468967) (lf 6715326497336932417564) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 14362001492) (lf 1679437) (lf 1679437)) (node (lf 16309182643) (lf 9076689875064563744782) (lf 16309182643) (lf 16309182643))) (node (node (lf 30238650327047) (lf 98961684193332) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424767508519) (lf 774706002963824670) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 882790749182656534) (lf 135804250415255) (lf 135804250415255)) (node (lf 3350935) (lf 127555697705016) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 1153052357631524902) (lf 11074084997)) (node (lf 855771350710796430) (lf 756683907872915472) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499765) (lf 7896017206044386557996) (lf 499765) (lf 499765)) (node (lf 141302345474265) (lf 9002650693891923230728) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9597722763) (lf 3383707) (lf 1153055660864077932) (lf 9597722763)) (node (lf 57727112224777) (lf 8264852997332330070040) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821732469624815622) (lf 109963242962996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 9076870015751124008968) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140957193) (lf 86867056287774) (lf 1140957193) (lf 1140957193)) (node (lf 4362461229) (lf 7084324429206577840156) (lf 4362461229) (lf 4362461229)) (node (lf 15906480269) (lf 1098963530357309448) (lf 15906480269) (lf 15906480269)) (node (lf 7986896983) (lf 118757188632596) (lf 7986896983) (lf 7986896983))) (node (node (lf 118208171532435) (lf 918844280247222339) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 7896017198347805163550) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 16375832692) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162383) (lf 130855172161606) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 1153049060304551992) (lf 4764852231)) (node (lf 88255274378863047984037892) (lf 7527055287578597376016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 918828887621337132) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 108860778528776) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 79170474893328) (lf 95118293049483) (lf 95118293049483)) (node (lf 1044936279962468516) (lf 8264925054926368129048) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259970569) (lf 109963377180726) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 17181016076) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944596496403) (lf 783720904101576748) (lf 15944596496403) (lf 15944596496403)) (node (lf 16308936883) (lf 7527082315773431414812) (lf 16308936883) (lf 16308936883)) (node (lf 1843345) (lf 1098963530625744908) (lf 1843345) (lf 1843345)) (node (lf 7986683961) (lf 134150485868566) (lf 7986683961) (lf 7986683961))) (node (node (lf 31337759301641) (lf 123158389325908) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542185) (lf 112160789856286) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622509721) (lf 972868789379727398) (lf 123709622509721) (lf 123709622509721)) (node (lf 3490077) (lf 135255768875116) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1153030367264423972) (lf 1106053)) (node (lf 972861642219094152) (lf 7895891089861657165840) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 864792845495992488) (lf 7527091329569755938856) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1663131) (lf 1044943975603830854) (lf 1663131) (lf 1663131))) (node (node (lf 79791760533807327459983364) (lf 3309929) (lf 1153052359644790852) (lf 79791760533807327459983364)) (node (lf 88859811120682653817520134) (lf 105562780467216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140750441906360) (lf 100067235512366) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906709733) (lf 8560036922513145774088) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 13087473688) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739125901) (lf 109961363914776) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564270217) (lf 112163608428616) (lf 14564270217) (lf 14564270217)) (node (lf 1958123) (lf 134149948997646) (lf 1958123) (lf 1958123))) (node (node (lf 702645114753925252) (lf 900815587817930787) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 134702591025301) (lf 8265105201110486532124) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 828747553519894548) (lf 65426915254343) (lf 65426915254343)) (node (lf 17181819070) (lf 107763280150566) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 872488965) (lf 3408193) (lf 1153029267886997542) (lf 872488965)) (node (lf 103914386137229) (lf 6715326490739862650896) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564827) (lf 117659019165736) (lf 1564827) (lf 1564827)) (node (lf 123160135041180) (lf 1108016360619688046) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 92919001391241) (lf 3449251) (lf 1153049062452035672) (lf 92919001391241)) (node (lf 57727112241189) (lf 702645110390882328) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 123156980039726) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 9076689871766028861448) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911371) (lf 963877533110681628) (lf 96217938911371) (lf 96217938911371)) (node (lf 96218744414351) (lf 7895918118056491204636) (lf 96218744414351) (lf 96218744414351)) (node (lf 59929625468941) (lf 698136016694919176) (lf 59929625468941) (lf 59929625468941)) (node (lf 958565) (lf 9076770939857856561166) (lf 958565) (lf 958565))) (node (node (lf 84023517546404981246148614) (lf 12080930868) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 6715398556030482104350) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 1071941933532561430) (lf 135804116066455) (lf 135804116066455)) (node (lf 3547567) (lf 135252279214136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3408201) (lf 1153029269094957112) (lf 13221601413)) (node (lf 303139) (lf 6420241635954756255760) (lf 303139) (lf 303139)) (node (lf 12953559221) (lf 7527091331768779194412) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 6051198663690790535176) (lf 843877) (lf 843877))) (node (node (lf 7453250302387237781643) (lf 878285499884830736) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57728185999369) (lf 756688305919426584) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503909063) (lf 963869282075836468) (lf 15503909063) (lf 15503909063)) (node (lf 7047028777) (lf 81373255860236) (lf 7047028777) (lf 7047028777))) (node (node (lf 9731956873) (lf 774711505823563816) (lf 9731956873) (lf 9731956873)) (node (lf 4362461201) (lf 94568469331996) (lf 4362461201) (lf 4362461201)) (node (lf 1958091) (lf 698139315498287116) (lf 1958091) (lf 1958091)) (node (lf 7986667575) (lf 134150351650836) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782210711) (lf 13423370312) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 7527091324072197799966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 828752501791981604) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277077) (lf 127557845188696) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 9076897063737167347768) (lf 9597689991)) (node (lf 95119098552453) (lf 95667175669776) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581247) (lf 1008900880974118956) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 130851011411976) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743109) (lf 9664225296) (lf 95117487743109) (lf 95117487743109)) (node (lf 1400875) (lf 7379508360984463310872) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 1008906378532257846) (lf 119310502125765) (lf 119310502125765)) (node (lf 1071986469458493610) (lf 1153040261258608652) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 15944596496389) (lf 819749701120606252) (lf 15944596496389) (lf 15944596496389)) (node (lf 8929043885775664726162) (lf 98966515908636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123158994157712) (lf 10403037198) (lf 123158994157712) (lf 123158994157712)) (node (lf 7047159865) (lf 1153030366324899862) (lf 7047159865) (lf 7047159865))) (node (node (lf 48929945329673) (lf 14362001443) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825639465) (lf 123155906297886) (lf 3825639465) (lf 3825639465)) (node (lf 123159866687640) (lf 1098969578946330662) (lf 123159866687640) (lf 123159866687640)) (node (lf 3440927) (lf 17181818990) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1153040262869221412) (lf 1597573)) (node (lf 972878684850651272) (lf 6346382602065745772560) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516157) (lf 7527136365566029725736) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 1107994370387132486) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760605869320014209028) (lf 3244397) (lf 8781623065464292442182) (lf 79791760605869320014209028)) (node (lf 100616656707719) (lf 918813494458548240) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 8265006131814288850990) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1153022668803866632) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961376916589078724614) (lf 774708756574732316) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1062952877763674276) (lf 1008889885857841176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 117661166649416) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1153011674090078222) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733705035423876) (lf 963877534318641198) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 6936804533563976614036) (lf 6715371534432717832222) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 1044920335634071572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 129753513033766) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 8781623047872106397734) (lf 1409392645)) (node (lf 990895282651873428) (lf 711647911599128592) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 855787295240175770) (lf 7527055302971760164908) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843297) (lf 5534662808028219293704) (lf 1843297) (lf 1843297))) (node (node (lf 6198790635083801870468) (lf 3219847) (lf 9076870059731589120088) (lf 6198790635083801870468)) (node (lf 31338833174537) (lf 6420178589958019465240) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 100067638165556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 8781623031379431981064) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480967) (lf 774708756708950046) (lf 10671480967) (lf 10671480967)) (node (lf 131403384938639) (lf 6641584557038233780252) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153036) (lf 747682759421771784) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7852433461) (lf 1153052356020912142) (lf 7852433461) (lf 7852433461))) (node (node (lf 118207768879251) (lf 12214255651) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669491) (lf 783713202218582046) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108004270018969750) (lf 12349300792) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3227913) (lf 127556503011396) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 8560262128882793775160) (lf 7231862348606289805445)) (node (lf 1351843) (lf 7379472327789397770256) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 100067101294636) (lf 12685058205) (lf 12685058205)) (node (lf 843843) (lf 8781316786604770230280) (lf 843843) (lf 843843))) (node (node (lf 42334217707533) (lf 878294295977984016) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716168335497) (lf 7527046284777389129752) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933166964805) (lf 117659824472116) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108541542600) (lf 107761535320076) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10134659219) (lf 810740302842593320) (lf 10134659219) (lf 10134659219)) (node (lf 4362412049) (lf 7379481341585722294300) (lf 4362412049) (lf 4362412049)) (node (lf 1958031) (lf 747682759690207244) (lf 1958031) (lf 1958031)) (node (lf 16577781943) (lf 1153055654958497812) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551489900690) (lf 963882483530252364) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772813353) (lf 7527136360068471586846) (lf 31339772813353) (lf 31339772813353)) (node (lf 48933972287513) (lf 1044925283906158628) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277079) (lf 135254426697816) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 8560181070686570725444) (lf 10134610055)) (node (lf 99517413499013) (lf 8264952072126085890064) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 123156845821996) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 6125057697579801018376) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049477) (lf 774708756306296856) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234443) (lf 98966247473176) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 900825484228100160) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 7231799294908138962958) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004465157) (lf 918828892922937388) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864341) (lf 8264961085922410414108) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 882790748645785614) (lf 14430134419) (lf 14430134419)) (node (lf 1693417238545760312) (lf 91270471270436) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10330573028832560988168) (lf 15033720928) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543129) (lf 7379472340983537303592) (lf 4362543129) (lf 4362543129)) (node (lf 778333) (lf 1044936279022436408) (lf 778333) (lf 778333)) (node (lf 3227941) (lf 6789149506826970382372) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1153051257985663012) (lf 1597575)) (node (lf 1302683) (lf 7084252365015470014480) (lf 1302683) (lf 1302683)) (node (lf 417835) (lf 7896107275837910876200) (lf 417835) (lf 417835)) (node (lf 761941) (lf 140751984590875) (lf 761941) (lf 761941))) (node (node (lf 92919001325703) (lf 3244399) (lf 9003056051943247773766) (lf 92919001325703)) (node (lf 8486322024707362447522) (lf 117657408552976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663171) (lf 918829987132964910) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 8707745983091911983112) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387275) (lf 810737553593761820) (lf 96216999387275) (lf 96216999387275)) (node (lf 1062952877763625100) (lf 123155503644696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772262603) (lf 13690896460) (lf 15772262603) (lf 15772262603)) (node (lf 16443662547) (lf 1153022669206519822) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836387863) (lf 13087653934) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 6420241643651337650206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748167) (lf 1107970730417373204) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227907) (lf 17181229094) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 9003056034351061729318) (lf 4630683653)) (node (lf 10551816850382935736334) (lf 6420223621556246741008) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575901) (lf 95669054717996) (lf 4362575901) (lf 4362575901)) (node (lf 193520556818524) (lf 7305550239107557474312) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 7379454317793767399558) (lf 3441021) (lf 9076897090125446414440) (lf 7379454317793767399558)) (node (lf 2751766537) (lf 7379409281792660979736) (lf 2751766537) (lf 2751766537)) (node (lf 47833655336967) (lf 7896071253637961613364) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638257831) (lf 1153049057083326472) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 819744752982736926) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260750) (lf 92369446043676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15906480325) (lf 972862740790706184) (lf 15906480325) (lf 15906480325)) (node (lf 134706416615604) (lf 91269397528596) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 100615582834823) (lf 105564055699520) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968418983) (lf 7084360459103108497438) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 15570526312) (lf 5973401685) (lf 5973401685)) (node (lf 3178765) (lf 135253084520516) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3473749) (lf 9076770962947600744504) (lf 2617319431)) (node (lf 1351717) (lf 94567664025616) (lf 1351717) (lf 1351717)) (node (lf 4362592303) (lf 8265006130714777223212) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 90169080578056) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017446539126980612) (lf 900809545336029200) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128105521160357) (lf 6715398552731947221016) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964745) (lf 864791189650931766) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108541313192) (lf 129751768203276) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 14161207443) (lf 918841537642201128) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 8264925057125391384604) (lf 1466419) (lf 1466419)) (node (lf 1843405) (lf 972862741059141644) (lf 1843405) (lf 1843405)) (node (lf 7986913369) (lf 107762206408726) (lf 7986913369) (lf 7986913369))) (node (node (lf 1253401) (lf 13691805772) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 900806792530427934) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288921) (lf 1107975678689460260) (lf 6510288921) (lf 6510288921)) (node (lf 3375389) (lf 135255500439656) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 1153030369411907652) (lf 13355901063)) (node (lf 8412490009117514285188) (lf 7527091316375616405520) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 810743596075876398) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 8560027915313891016712) (lf 7852597349) (lf 7852597349))) (node (node (lf 6346382602072256233604) (lf 864774695835664408) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633859947400709554314) (lf 8264961083723387158552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 7896125303430559924288) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833233612) (lf 91268994875406) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 86321931657363) (lf 107213927120940) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593222676) (lf 7896071240443822080028) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610133) (lf 1062934733740933134) (lf 64327403610133) (lf 64327403610133)) (node (lf 208914457788476) (lf 118758262374436) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 101715094462601) (lf 6198790635077291409424) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974297) (lf 7379481348182792060968) (lf 101717107974297) (lf 101717107974297)) (node (lf 778315) (lf 891820488761327684) (lf 778315) (lf 778315)) (node (lf 3211559) (lf 1153012775078117412) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p36192 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20ac42684c4a393127427991c8a47b1c7434e8678a47715f425652398bea132c2f752378d3a472a876c49b21d948d63598595098d48ce04987bb90ea1eea1e7c6c700ea134a1e6c3cd08560f3a918c04302964832917c6910db9469e12791a6a45b11bc893522b83b2075c009812b017148a640087cb91521f2a913c5a509a54896009800f03a5200e0d7880311421f5a1d0c2e30a2602fa1cec3a1084a0e72911c4cb0b61454e0409152a2c311e48b052218a061a4c36b521f8882112c6204f4188ea1e320edc1db1e8207bc7d241db83da07cc7a341d783b6006c0eb47439fe63e2c1bc8f528e7b095c026827a8e131d0c330873c8e0b008407490f68cbf1c2432f8704a43b143c326521b826200aa152c47308ee0a9290cc471078d485e33b802aa42b055c0ea4891905622423ccc7991115099e12780390616099a909c21f08da436c125921182ae064a907c0c7027948360638102a4171c7439f510b843e442c308520984b2481e36482a4a40b11ac8b25203884e10b42454829884220dc414481f915e207a900c49b0d3a12ea8ffc317063e0bdc080424d88ee093211cc21d047147f60638100a3f7088c10e8100a3f3096c17b802aa3ab01848ea51f7a1b610340c651f5874e0a3a8f9c46b090921163d987998f32211426250b9803a19e2837c6b7098b125426244b3893612ca82fd06f0ed61da482f506fa0de1dbc85c51f1892a01b426351ef80be01b475651ed86c610da82bc7610ebe415a8f5c429086a0c528f4c053031d479e12c86c50cf1479614791e3a1d21eca8f0c2d70d8a01cc15051df80de46928eec7330e6229d28edc0910feb1fd48ecc8b70f692036454880ca3af1b4414690e91115202645a8808a3ab1254262809123a7211445a87b2a3a30bd419c51cf8b06473645f885d915e21728e5c49b0a12472602484b8a38f19e43918610a38b18dc3ca51c384be0c528e0c5070dad46fe35c86d891770fdc1f28ce48f5322ec3d488790c7946f621f847e915b22fc3b987ab8f5622b28ddc6190ef112ae24984aa8983125426051b98fe646de45a8844a36b46d47ca82a91f0146d616082b51eed46ce1278266a36301c405c477b888e1dea8d7c6b90dad46b66e48dbd0ec636fa8d5c7c30fed46a638f8610a34f0dcc341803d04d1469617a80cd0279468e0ab818e821311ec3c74105820a004408450ef88e643ba8d0c7590f19467e10d8465033a090a8cec44b0dee1dfa2fdc87f110220ca29cc21f049514d629a85fb0a71466e30a85cf0c7146663c9886988de1e3a247c59b10d21fba0cbc2190c7a15fc11441918322004c0cb448d84ae011c34f838d05ba0a02060c48f0846123205fc0c1001e02fa8cbc05309691e762bb85550b651e6e006879d0f3546562d686108fbb22bc3ee519388f21e428c8c6930965463e12c83b905b20a8a8c6c68304cd45d624e91748fa3154c78647a58f4a1f428c5c5a309a50cbe066832f027946261b58436a30f0d8c1e4518580a6064a8c1c15703b1460624d825700aa00aa44ec8b5113945fe2a685ab0c2145f66c08610a2f745dc44651798d42015425b484190ea21028bbc8b70fe945d62d284f509a545ce028839503251fee2d1875a8f4f1e9c3fd40cf8446033a8b3c26f00551fc62aa8553067d1ebe3f8863f0f5e220a3f5d1670fd545c615286c50d921e428b7c259054945b60ae81d2a2d7055c0e947e78c561f9a8b4c71902760cfa8b3c8c710ed459617a833ea2c7453c31f424d843e04ec126514b843a452a8b0c7190f1d457e12c86cb05494576229848aa2b720f43e1c8a90f85456669187931a01452610e9148907f05f441f87cf91421f3a44bc8a9112d455e38e873890331ebc40c5155916e20ea8a9c6cb054521964638864a2a31f8443c514fa1c621e28a6c865118e22e2435c88110d521a63d58868a29718b48a4c4530471451e42088750ff14516228912090db20ec45b886ca1ab18b486a5143902a22bc3f151418e66111c3be513f8dce1c0289ec815115e22fa89dc2f5067544e635d86d6a26f0bd437e8271062d1b8637087690ed63e92370cfa70eda3f3a36fc6df0cba1b8289acfad1faa1dbc7ee5133862a10dc12f835f06f544c63d688c2a25f03443789120a25b438c88b512b88a2121288bc445222d44a62068484a24f102486c434388620d0a892c0f90471448e12d825d086d448617a831aa23f2a541aa8c64a23b0d5c54a511b8ebe1d747e75119841e0e0c10a51178c4e1ccc3be511588ba43d2889d0fb08fd444641787e1917a1f82887c26d08aa0c52886c1350499442e0af824a902722f440948e1893e128430848df91c2237c01551098b7e15cc2c351078ae6166a882c3812201440e1b1910185ea115421b50ff8432189c11450fd82ca07d287dd0e3105d43e622b8187046d1ec63d888650b3543de11c823508ae064a87ac361075d43ce2028214a1e3189c3be50ef843e06ec12550ed8d3a12e2875c7f321d322d43fe48358f5e20d2442c799110a196a873c1570055439610f824ca1c722f445d50e1905a437e46387eaa1bb034418d50db880e43662278484a1af115418b50d5843a03f43f3c45904711eb63d687e6a1a719bc333821f049606f40dd875a846f087411b50d18432186c21f82288c87086c31984610485190632185f70c81433e37784350c21) (ReplayFast.packedGroup 6 0x1e7e3cf8118a5ef012434984b6a5eb0d8c1cc524b864a492a979c6bb0db94bc62298236a5df11b412352ed874a495253eca7d03562a4a975c36502c54ba616d807301754b9e54281ab153d48d691a9003056a3fda3cfc7cb0f3d493692684c6a38301d48e052e580924b8e349928ca5c311cc12352df8a42033a96ecdd30c214b469148681007e22348aa84aca593019419286ab051948a634086d08d871b0c269411b80ca0c94146922902354ade033925ea47b48f4837529b8d3212da93ec2010be149ee070802aa4bf41bc35b8325247949763158234a4970464914828ca47b2134403828ca46b0b2c1588ffaa4571b1415047cf88f64392006c7cf001947960ea81d908e643928ebc6cb09a5470635e84d2a31b01b492e517183ca49ea0cbc61b032d44d603b922aa24b0adc8f250f7843a43da88ac6ab23ad443633e92c8a0af178492548c784b245c2370c6e1226922f602d92b6916f017c92f48b5893648f2457c06d24f9229e24a9234911301b494d48878eba415a440c24f231921fe34991c084530864114423f843608fa122c21b048921d6316912484cb093c132426b849e09aa131c24f04c509a6127826884570864115422d843208b2113c219044d12be24984ae90e70f5488a42438436090a120c21b04810a261288288898f1254263428d84a20a32145c251051521c623b910c89931254264483789c64b42410c83710411fa641b87e8904f22044134861910221fa42cc88110c120ae44088588f7b20ac3de47a390ea1e8a425c87510951f1643a87c490af229c42b4851914e21423e6c8a70f9920564578814904b22f441247a1917a1e82429c8bd10a5180e46386029037231c40d47c1916e1f023cbc8b50f2d196e444865a90df221c32d460390de180a413c8730c05209643886028843209c21047a1904a1082006c7a100191e7e3cf800c8f2f1e5c00647a38f460032922c697248949ce03392728743082c1d0526380da498a1e7c49d079d0a9612c82a4a3c309648f042678d0e099a837c06d20dd469e16291a6a32f126c8cb52db88d644aa8c8c49b232145d603f9174865f01e419747e7843a1f9a0b1c22102c50bfe12d82fe85430964150429f84b20a7a119c21d046508d610e82348477087411d428384ae0a0a140c257050109f612b827c84ff095c13f429d84b20a7225ac49b096912ee24d84ba89a71274269436f84ba0dba2bcc4a10af109ee12b827a8493087c1244247843e091a878c44d21e112de24d84b6a54f1b1c953518f80fa463a8d0c4752341457e040915ea2f3126c8bc52d9886210b41e452d7805619ac15052d5836600aa18fc11d00550c6618c8427063d4b4e34e91c8a477138c91d52d1807e48ea8ebc2b523ad4b3e27e849d0b460f3a1c4c6990711440e2389102a59b0dc40c952cb80e60b5c93748079056201a964c2cb0da1475e128832723ad492692486d0a58f182c2dc52c584b20eec364829e8e0b18b4382526f84b249ba42dc8bd10b548ee249868124754ae624a92b8a5870944196828c895b124c256428f84a20a3a903c14101210f1603e8259078a481a960c69722ad4afe35484c48ca31944368515384b2454a95ec03103de024a95dc13300554ae62c884c6a48f094492351538772454a95bc6ab24bd4ad634086a70da14ace0a38090a3eb1c7434e91f4a4df1b2493752b18dce1bfa448c7bd11221b42957c8910f794ab638c9192a55720ec04948a5840a2292954d1e30119489e03f9226a54f127403f85af09a54a96372870c912b22dc44a48a98a3a18423e3c8b50f8d227e454889ea5470c24342852d2509200e03081e102aa200a950c7fd06b9200e1d485951006498a930c207114b011405e48a18e1a201c41588a490471a4c93044b98936013c25c47d7918e208c21047b98fae22843dc529f88aa0e7a92fc2510566497a94ec7bd10562134261c49509854a6e1d29262a533081c02280b8a52f11bc86d525580da4954931529584b2454a949c1fb01794a1e0369286a4ab4954403529188a20c52947c691237d4a3624d84b8a4971adc036849507ca1734931924b098d4a2e262928982321f2c42448098d761b623fec8090ff948fe35b806d247d49c635f82db0a1649c293dc03f0afa055425681af10721f4e45a87d28713126c027927a87070e241c18436a50f49449258096a4af495c049409784a2025a942c6e50df14a0e1c781908497092c907528182aa06ba913c6bd093a13ec913527f8cd619b4015527d892a0ea491a92632497492c425527b8a9212da93cc5a90c2149de2d381d8a317127435d84fb231549d6357870ca4e71abc26243c380c213121dfc3bf078610da151c259054549c634986dca3eb0e3c39f40978d6a47d204ac6e70e05000604a8001012d49be1dd82a2a30707f48c1526189364982936c6b723a949ae92186fea3b31f843f6483ba3b220ea934c22f0329499e01a9240a4cb094435a83a9051d49860299260a4c7094435b828ea31f1afc8c752618a0e12e28f2c25103ce0e948f28094a4bf0c94146525d892a094435b828f098e496e1d192598b1a1d6a92bc7bd24ab20ac426906ea4a7012c8d15251892a1acc2c784c6a49f11ec29c524da2aa211a91fd23f100d492e43a8804a49346dc4455247864e0a32922c701248719bc39c524189261a242bd84aca47f)) (q (ReplayFast.packedGroup 6 0x5014a3d54afa1c65072a56c62b21f152ae0798234a8fb1ccca3e88b9117e1f5c40a8302a93f11bc3c9949ea9531b2414f54a78c324502a52c57702c5528e2359128a943011405d54578c56114c11b846f0f26515c244549f889e1024244549d80f20a72a4dd2a723ae0f22a3cd479117d52660e183caa92f20541bd437f888609841f7837ea92b14940675493830e08caa1cc1652871524623591268e7f1a5c39f8702a91f05640c9548d8e4615e28b5c3b900fa45aa9eec72527b9522e2278488a91322b48785487a27a0dea116d47d226208b2a42c42708461094148833b0f060f22a41c36107b60deaa40c6150ba218e242cc0f32295205e2ec87728c030df440888170fae21643008586a8ff17442c3547d8dee188c3c0441f8c464672181c41f06060dea149c293005551ee2df87310ee5206640c88b2a8f321742c341218a4a0482a3bc29b24314ca62349328a8eb2314a0e547388021212a38c45901e208cc0bf8185013202bc8fc9446a8d303bca34546f85ea04b438c8479067d51b61368396a8d71afc36b546981c600aa090c121019d519e13682e4a8cb0d8c1cd54638d324a32a30c8271185218e40c8862a8bf0a5c1e3545d86c2516e39b9440a8b318ac3f382370096039c0bf802aa8af0824326545586c25102a29c285075951062239440a8a3207c3f7544f8d8a0a7aa24c459289151363f48862a897438c3be54498c565002a23c0f104660c6c18a81852885511618a94438d360a02a20c37d102a22fc3be543f889a189c378877ea87b061c1cd543b84da0e62a0bc451282d50e6395839aa86f059411b54358bce1932a19c5e709a207042db54318e621ccc662542f8c3e4502a16c38f0e11503623b940ca857171432051c381a2470aa14c1710451509e8719140a84b0e7ca11c431062d508623787930915507e30f87310ef9507639890f0a83732a42528c9ca83321742c1541788d6122aa0ac46b067d504e31592f0a8230d843eb540f82f208b2a06c12921c9502e20680c0a8131e4ca03c46f22b950163d588be905720ac4615403917e1eac3bb45379182215c29b540181e208e29ffc7e10fb54ff634c93fb862a4fe617c86fea7ef19bc37f53f588d20fec86c53f380a209ea9f8cbab01b62cca9f7c29106714fb634a827ca29318ac8a453eb8c5608e28e9c05f09be1adc04991d3098d4fa63469368a38313fc8e053e780b6051404653e583da4d9c3fa8000a7c7012c0ca821d04621842873c07721cd4f8635b828ca7bf4da40a391daa7bb05641b753db8066051c8ed93b4a7b3051c00053d78d721a5436d53d5806a07cc955d2ab24814f4e34a86d8a5ff160497f53d1827e47529e7c6a10a0212e2915c079245549a60259269032a448c93d473f8cde1cfa9e6c7b321d222f29e5c03109ca4d1a9e4c04d04fd4f1e1b98262a78b0afc3458379011a4f0e3fa8268a71301449c452cd8d1a4b329e0c69105b246fa9dfc4d50dad49a60259268a77b1a8402a933ca77701f41dc82a2a773014434f83950501165e4338596a76f013c25a531b828a475219ac33526354ed63419368a7671a8402a84baa76311a489353af8d52138401993ad8d064e729d5c02f23a91bb637682fea75300d404953a78d061a9c9a89368a40f00bc02d9206a74b055c1c58192a747140494653a185a2454a9cfc5a509de475a9cec89101214e6e350805525194e662a693978b3e1842998c04f26614e5627684b8a7271a4c28184b8a723015499f538f80a643b29c6c52723214e2e278928ca67f0b5499f52478d62491a9c4c2df0d2a4e1e1c58280a70b1ac445b537f86ea4dfa9c1c6910dad4e0634684aaa6ff1a2c1344c0786e6301a28fc51f0ddd4df61b183caa68315f49a0537b8d620a329bcd1e305191b7628686de89f71af427d86dca6ef1afc36e53758d960a829b9c05b24e6474c047537180e602f29b7c2012361492692484c4a6db01949b1536b8b1a17b29b4c039060a46ca9b3c03f06e609a29b2c069074a0a3a9b1c0c50286492a9b0c69f05014d7e1b1847107954d7622a9120a6b706dc0b15359856a0c945ff535780e207fc05e535585c2011c039933ea6a71a5413f5351a2ee223436851c98d2647229a7c0410d1a4d1c1b9934d90861e9c134534b8afa0c149a0534980da1adc92353478afa12b29a2d3010fe54d0e16084e326831a348d9914709594cfe35f8695267b0a8c1508281220609fa549c6a1050128ce5498a0b033e28ca99dc451090a10b418d5339809212d299bc04704f54cd68bb83db04d130461e983cd074a3042999c18708ae18b411b53318a8212d2966c041259a09a2997c6ab05760a32996c79509021e4291ec6b700da0c9c91e532b866e1b148b7431f82ae0c7c90a522b866e48aa95cc06b25714ca62018484a64f0c3c3759314a64b149c37f532388d2121a990c06724e60cac944531f86c60e5a371c6e30e194c7636482a0a6370cc421b53198cce1bfa98bc6ed262b032417f531385622222988c46d09154c3e2ef85c51639456e34280c500760c2406f915b09554c3623690e4a6171ae4984c68f0db14c1e23a8436a60b1f8486853038d3212ea1dac3b503b1283e2ef85c5141d4c068db906e916b1b9c45a52ff8d1212b297ecacd183e067c5cc52fb8d02445297cc32505191946146880121d2227c44586510e19) (q (ReplayFast.packedGroup 6 0x1b946aa8687005a0afc8d99177111a1fe43dd87f30fa6093c00a8017085210cc7108d610d7e0b648b78d5906e6356c249896d110a1c6c33c86911ace0e64714c375189525b635686af1ad235748c585551abe35340f993e686e735646aa824f002a005c214843300a61a4c6a783970cf20dcc38d896d110a1ab43a98d689c431a9c36884d509ce13842748d5b1aba357c029939f23ae457c6a78d510b1a0e8c02e81e125013846214843506362fea053c0a71aa53816111821f1c55029e304860f12d201242a58429086a0c6c4508dc31bb2088c10f8e05014e099c3fb8897101a4a8c61b8e2b1aed30de195814306b9029e0248223043e37442968c3717f20cac053813d1ae138160248e051ac63742702c2a700920b041548c6b0a5a380c4bb8de29bd7059c3d149938152366c0b98ad6914322846e149778d7e0a82450c6090c1e088c11091810a9625a40238429086a0c6c37289771326356c69686851142355c15086a50d7e358416694e691430acc45049938612264c6b1c52d18d5264e1848d3b1326378c15086bf1c060b345fd4993864e0acc5f8497780a2011c1118221230200b4153827312ee0c244c98d3b1b22051c6b18de3064e1ac402f835d0ffa0a326b1c2a7044608848c082d105aa37cc70181ed0d4e358c88692af27b1358e217843309aa13842748dff1c02457c8eb86cb22ea350e2d183ca93270c2410e852d0d0a4a8c61b8b49188622641938841095612bc0bc8d8d1a620b542738d9692ef0a9c3728047044608848c08d5b1a5a1a144508d5705aa358435394e691430c9c358805f11420a324b4c429086a0c6c110842f044625dca76825704be4604a7b802b26a6264c18489691aca355c19d8327133d264e24e86090c1e152c21a821d085e358c7148e051c22350c19d8deb064e264c06d891c9a871abc01d82a705a60b546a18e21028e136c0308091255e48a29a9c429086a0c6c9a954ed885210d418d8dd926a553ae24e855aa6a7088411194f89bb33764a758d629bb30c141848dd8a4bf497c19583251bd9497e30786090c1a35cc193917c9aff088c10f8561027925de21484350636183c110842f0c12088ca768d7f0aae0ce49a994fd04ae4604a7b802b0a9612744bb8d571a9a356c6ae806524be136426d8d6105c234b24bbc30912ee259aa7ec42f085210d418d94ed0aae0ce46bf860f0442182411194ff061253f44b3802b0936152c4bbc9770a5a378c1928d76a9ff355c6a68d55064a0c1c4b354fd885210d418d8d7f06122612a7dc5650dad4d4ea76822104464d4c18494f9930e261401554f78442088ca7b5353854e355c15482b51aaa4d4c6b054f784fe095c331802a92f3118423f49778442088c4bb8979005553bea7782a9057e34daa77cdcd056634d26cccd9905820ad46e64d999bae0aa46f44d7f885210d418d94ed0442088c6f58d990056095c6ec82a929de38142a98e110d6e358c12b8dd9060a253c10e8917007219946bf8977096e035426a88d923aa02cc6a14d7f9ac6095c6ec83050ac2155c46c81431afd53be6f582571bb20aa46b193e90fe643a4a7785531c2153be35b806d29dd36662148435063653b46f58d63093612747028e1100761adc0368d991bb20c1434682a923661fcc87494efa5f2155c6bf4d999bd6127470886b70936381401d866304fe0a0c1538d991c420b846a1814709b647526ccc2a71bd61274708806d0d6e126c70284d91b3253bc42584c4a9df01b435b8223043e2014964828d1afe0c84715c14f0279366624d8e05093a384426c86cd054e37ac036803b1a860bac0a3838b071a02446cc8e2b0f6a455497f54ed8c1e0884304822304b200ac24d849d0cc6152ca778d631c0a384401d94ed1bb209fc15382d305aa350c710814709ce53d635491d4a9db126c702803b0cc61b1410e830512f2246406a94f51c4253b415382bf0db614446a154ed89363814346830500761274708895105b6350c26d94eca9eb236c24e8e110936381426c82c1110225cc4a887f901661eec6a18061012153bea778968a9e70b04a78d351110153be1838986a9db01849ef49698cc6127424d89690612261a4b4c221043a356c6ae8d550d0a09fc15382d105a60b546ac8d2d1ac200d427380610d521b4444787bb0126077c0f6818f1a9d259e110822312d2259c01554eb860e3552a74c2590442088ca7482a7059a34b4023802b0cc609faa74c223044246046ad86a704b2539c015849d0cc6357413f84d905a60f0c69654e7844608848c08d5b005a011c0288d2d1a9e139c96886d10b02223c6b387bb0d3e53940f68d5905a209f2a72c09327ce01846a694e38aaa3572a70c19f04814ef63658081277909f61c6827ca9bf036c11554dd85221014175481f903e20c2a6dc25b04b20ce2a6cc61b2851535e0e381cd005553562fa85b6a9a70bec19f472d8e921cb43b954d188e6073c29c54cf88e606ec12354cd837a14e2a65c4730396091aa64c61b2979531e30d94bd22a218f2a62c61b297a530e8a8863ea9830914a5fc7eb0c794b1e963855aa97b1124069822aa977168430854b98ae617042c354b7830e0e72a5ac4d10ab50d0638c833d868210b419e549388ae524aa59c617233b1ea48ce54b185220f32a4cc759293132ce1f583e119654b6614892d9067551ee23c878ea80b) (ReplayFast.packedGroup 6 0x9f63fc87bb27b1001e13e82bf0d0e4da43fc87bb014e25a40168553000e4f7c90380610aae35e2003c429000e0afc34393690fe643a435c8309086a0c6c19484db09be21fc9108e0090ff1ae4449887f1c11224e03082bf0d72224c36e82d910fe378c35b92f90aae35da449c42904be10cc1cc8e2910fe37ca194c429057e1a1c9b487f910820c24016843506363854194887f1bfe14b439884ae8653385412f8429086638342728dff00a60e7c6c983790afe3112003c2bf0d0e4da43fb87c30d72051c184802d0d220ca406f8007277e4f7a194c02d0652140c9c6452f8d724882194c52d0d221a1c35c86d7057e135427b93df00c237fa13ec0a7028e0c244b4802d085210d418d860f04421824111827d06520a9c297918100a21a5413982df0a961c6c449852d1be6378c6c881ed00be02343d990e9012e482c7054893843a2d246218893113705e46334893988610bc2198d8f0e760f6c38e83c9189d1c6e304860f0a96087438d8c431692319c39b81791b391c6e2968df31c1236441bb8c4a8a5f0c240168429086a0c6c6e6805f0e36377429786b90c1e182444992210a95224e3988c668e370a9c0a386910a5e1ae491086d71ba2135434284ab10760242297c6b90e350ca613e8309010a10a421a831b065253bc5fd43299126029a13ec0a712d210a421a831b04fa0ca429788938d2a46fa297c6b905420c8416483d3028e0c2421484330a5e1edc947880d07320d641f58bf2865309f405386b9028e0c244b4802d05aa155c6b880c506521ed43e080df0e3714b49108dd08653016c164802d01220ca49f3427d84fa0b5416c8dce84fb029c35c93d304f90dce296915a84fb373c9378ddf0dba4f046ea875f1bb9029e4b48015002e10a421a831b0c1e10bc30484330c1a433c053833b06e60a9c44d82bf059a0b24449871b1bb6388c13e8df8912710cc3068d551ac2356413ec6950d7e49bc13e471b8c12183c4b4860d219e10d421780a706760dcc153889b057e0b341648a5d0a960cfc0168015002e10a418d81470e36224c2968d8a91270c240968a588e371c6c7018685254614b426d8899108212aa38dc6af092a0c2437286bf17f2373c6f986950d0a4a8c2968679112625d438d888497f31afc219860d231e49bc5fc869504fb19e413e872897f312f430685b91ba2368c6ef852d0b2a31a252ec015002e10cc30680551bae2fe46e7489b86e60a9c21a842f014e0cec304860f0c1a433c4b48015002e10cc44d8a5d0946203c16082bd1a8234e45fcc6bf0d2649bc33c87290a0648ba52ec89b1a5a029c6e186e5064234ec9518893113a49d45fc489b886a10bc053833f025a25a40238dd90c12183c024854b085210d418d842f014e0cec1b98dc3043a183444d880f1ab60b0415e8e031be64b2c8c783a11c16369c70085b50b262d3463480d514b9226e21a842f014e25a40238dd90c12183c024854b008a1b941b9833b064200b4214831b0c1a226c6aa92a31126227438686af0fe24b7244dc2a7085210cc16082bd113614b46b08d4f0a221afc91789939ace0e7c2c083791889226e34286e5043a2d2437c88931132226c44e88410f4e1c34257826b0d4a1ab40bc82a31b1e0eec6cf4373814e25a401683731326203c183868723661fcc44e8e211a8a01247034e21864210d421786e50e1a1abc5fc80490fe237fa5fcc435085e1fc469e4993885210d418d8321085e0cfc30786090946152c4c98bf90dca384469692a311261fc444e92751a7938460238db297f335140238dda93271a14016821d060e46cc3f987f70ff2227444b88411c2235946a2852d008a2d245fc8993095d3846372870d25461abca7148a3a2ee202a407c80f00aa012469a480f9a76011c6e84373886a10bc053833b067e0c844b4802d101e37641b9868723661fcc3fb889d101a0d7421a842f0642051c6b287f10dca1c343578d5c901f10d421780a706760cfc190896908520c6c30782210c12088c8c0854b101e051c6b2918b0fe21b946ae86af00c21c34262884b1145203e028822304424604190802d043e38447108e2b23160c241ae880b101e22543dd92a3011a36440ef81e103da369c6f99281877248928c5cd5b09b6538a715c2230442460404887b50f661edc8aa91b7101a0d741848d5b1a9e1a149e592ff1abe359ca748d6105aa1afc286922e9c43359470383090a5a2fe4139829105a2310c62783db1bf13846111822123020184a718e110aaa384a708c30906ba202c44a92a31b1715546ff4373805a183c304860d1bb235546ed814706ba202c40788950f764a8c6e880531b1622841b9808c9143088410f81df03da07846e78da30772074a053c8a1014e36ca297c147005a183c304860d0a5e02449ec806100ba07cc96e8da3244e3752297c147005a183c304860d06524f9c0468d7106e701842aa92dc865307b40f981e71b1637546d18053244e374426d8dd2814f029c4508329054e53bc15f82c105421afc6a04329814e34cc1b988a11b861b946ec868704ce1fdc44b86f90a5e203461b80a7028e0d7419481471bb210a421a831b14be054c10f8bab0aca15542b38dbb18ca31dc26f896d8c6653021b9c0a7085210d418d89691142370c6ec86090c1e1834867802d1aaa34b434382bf23661fcc8748e1106e6355c02f924686e7)))) (q (q (ReplayFast.packedGroup 6 0x32741958d769b5f36046cd8daf117a05540f08ded035e0e8c8b74dd59c3a4ad47004d0f80b601746bd91751ad9232601793d9240e02440ef8d7b00ba319c6b64893828e00bc111822123020b3410f8e131bfe4ad444787bb27b202440ef805f00ba38846f28da91b26074c0f6889282d734cc6a38a570652051c017822304424604003869b04ae0b3410e86e71a1e36c424986810aae154c6bc80c500b6481c3da87b322aa1f0487487c7095a12ac45e81190a4e379419087030d8a0a84180826f04da037401581951b2605ac0bc88c90f35343e6998d4714ae0ca40a38dfa8653088c11091811abe356c68783291ac9343e11182212302356c01a8681059a1a9c95a8e0b111635748db83c2865300d42a98d5d1a1e0ca26cec6991b39343e2ab8dde94af34cc1668d47000e38bc017814722a638ac52b8e171ba9295e2148435062a08742a984f514ae2e1c63280db0ac2343a8a9c6a900c22a1c0488dd50f76223c36892290cf637442808c689c5f0b346af8d550d0600cc7058d5d0d5201849244e0b859a154c6b28a570d4e04fc36892af1c1538b66338da69c570b34366860f0c12183496e93db274e017c02d805d1c2637946bc8da924564cac1dc82ec9c3337fc5438dd09c2f0b349ed93a700b638742ac8d7a9c17539404881df00ba319c6a84dfb805e0ca2543c061275d295e2aa84f5086a10a42178433067e377c5228a6524be1b2c8b791d722ea168c1e582d108020c54543834714ad377e0a281471a99377603691149bb303140a193209b9f019c9454d8585824ed26a3c007086a088421482231a8e36146968d3b0d32460418a8d3505824e9c89f8d449b63154c6ff4d9d8a7e02526c2c2cd000e0884111876f0ed21d8c6ce91811b0a4b046b38dfb1bba4f6c9d3805f00b638b46f78d8307764caa6c2c2cd1ad2377c9ed93a700c2016c7178e170ab236126cece092582382a6a3c0070ed21d8c6a382cd1b39351e6a392c11a91367600387630ede00d46e78db1107245548db888d256a36746ec8e1900c238a42e680929b3b001c3b78dcf1b62455444692b50ec61da43548d9c9c33384c70b87831c3136760038dd91b39373e01a87630d021ed43dd9155111e12b495a85bf1c561aa46e74e2b8f6646dc71487bb111e4ad43da91551b9f1a046e74e2980c2131a6ecc5530aaa35949038d809b630b3401a84a3106e49046db8e2b028e4f6404881df1b62017c10e8def250636326d8ce2b028e024403093d903d2077c110822304b238a41688db11b26015c6ec4db1843a087c6d84e2b843a353c6b3838f0322077c0fe809300ba3542714c21d043e051c9ec809103be07a40308e291b6345ac0c8838f1b6138a66c991531b0d3886110821d00a2063a6ecc49d0055373e01a92670956149c6ce8dcf0aa638b26e7c69725824ac47174d9f8dce479a6cece17258238526c5c49b093a14526b1c221043a063a634c53f0965319e110821f0b4a0752631c27706292fe611082230cea485a56bc6990a02297629f84b694b31354946496980c20b0c4b44975856e25a60f9809291370884111927e91231a3c28686d6901f1a4c28393768e371fd4046427d84fa099a1b9c3cb22dd0ca616694f4800f001c6e040a780ba0784046400792d210a421a831b0c1e1824053800706520dcc38d80490a96226c4ba880f1c02144427c8e03112237fa4bac3091ac5226e3048049008a183c2a583290612226c2968c6714b236544ba85531b2529662be8dbc913701246dc48918d0e0b0435484dd11351c6e1b98429086a0c6c4b480a7000e0ca40168d3f1122154c69e8a590a5a203c69d868700a634c438d9177111a14bc6a082c10d5213743684a59800e029c4b48429086a0c6c19483731122154c69e8d3f061200b44ba880f1a76014c698871b0fee1f0c4c985571a5d264e062814301bd25d630786090946135c2a58c62912325a40538007085210d418d83290c1e18244ba84a30a5a152c448497589aa203c69d86870a0613b46a08d3d05821aa444dd35104cd22464b480a7000e10a421a831b06520c242ab8d2f0286054c52c4373885210d418d8969014e001c1b98d328e371a1c12f830904ce09ac15394ef05820de43628d41245e351a1b9c329009236e4304860f0092152c0228047061214b41b9852d0c12183c2a584290866143c2a98c631b2613646cb86b927060e7c38d82e30db90dce287855318c60dcc43fcdbb09b236fa1b9c047008a21fc35c8373245d21fe10e8b49085210cc1cf889b18850dce10e8b49008a011c214843301520b8c56b839702e2310a194c02d1a5a012402380451ab637646aa83291ac20dcc35c851127050dce6a78d551ab610a4219899286531a14160888122ee22342a98d5d09b21aa436840079aa6029c4b4802d085210d418d8147000e0ca41b9880b0aae35f2405c0610cfa0b3427086a927390dce0308495028e0c2401680c510160dcc701805500a6375c6cb824f057e099c3f987f70ff21e5c3e187bb01ba059c0464373828e136c1b9480b8cfa0b3427086a91122481a194c02d0aa6051c1848e0f059a0ca43da87ff10160d74190887f00a6364c2ab8d7925924f9c6f281e103da1b148b78da911270ee46fa487f8c1e18242a58d631bfd0ca633e860f04421824306822322aa45dc13392dd230237fc29684e70955) (ReplayFast.packedGroup 6 0xa9c21a8429043a233c4698d531b7636f443f8315186e036c46d487f854e0b4c16e8db520ae36da3fec007012a254c46a8429086a21fc18a826f113609c412b8bf90ffa1bec33c849d05c249044e7487f800e02544a988d5044210bc111887f04ae1a6c02382d305c20a0c015849d11be436c92089bd06aa25ca46fc49d12a608841118d3b2482237a69dc435085e053c6b78339248236d41928c9c90ff001c04a89531b720254003895311aa0a9c3fe8d531a76149c21a842f007636cc18293e90fee1f0c4c9887e9a77149c61bcdb31b720104346918b27d121fe6b78e050aae155419d82db10fd2fde2428dde8ffb001c2148435012a1ff40238d3a92bb2fdc4ae84d909c638325fbcdff1c061374700495da442383a3fec22104461ff4331866500551ff6003809512a6235421a82210852088c4ae802b0ce21ff41708d8e8ffb088c110895d005619c400387031aa6088c110895d00561274003809512a62354153860f086a10a42178301062a0b4c5fb87fd1bfe378c354806d2356254c6f1855726c635da5fbc49d1bd2383c35b806d17ee155c9b18d7c97ef12743078435085e46aa3fec49d086a10bc5fb833b1c0a497c4c884d91bca35e470992c90ffa30da5fbc49d0aae273c26c8de51af21aac9b64a5d80ca492a4aec007086a10a412b86731b1d254e34c80490a0a297246ad20b012a10d4214842f17ee095c12c83151b32253c46a830512a638142ab833a92a709646ab842f29b63534192895291ab087448982571aaa036c069895d0ac223525fbd249085210d404a9229008e0c54022802d242e482c7088d531b7236241828d850fee1fe44068841247636f42878bf710fe154c2aa8dc3186e35ba924c0952452011c90b82c11b6548a690b80950442088c015896505960b0415a9229016e198c9245229a42e088c110802b12ca0b2c3318095000e10d4214926d0a1e48a418a8db7091a36f43b48dc6a4db0ad416082cb017a492644d8db31b6a36dc14083ff0545490643f8db8a45319c4331856b0e05488626b8e1aa42f36fc905c095000e183c21a842f0d1e144436d86b90d7e1af48d5c33b1c0a156a8c5d1470955460602394f69bef35841828dd69ab737dc6ad516b9b660af46db4e219c42354a8adc60f0c1218346ae830525b9454e6be83251bd138be6e683251ae138861828db29bef0c146e84d95886a10bc111821f027a156419d4d8f862a1c0a6bfc71b278d3526159926c9a8b102c1724d3f8d1e46ba69ec6bf0db134ee18a865e9a6f36540f98d8e9a6b4bcc2da4d318122478c9234d2f80be4aa49234d2d82a628fa1e1c221043a01441c58209031905ae1648df6812b05ac6df8095000e10d41108429085e088c3478d7f062a095c1e18d2d1a8a34c47108d3d0db209bc16a802b1a6e0cec19393bf1bb2264469c8d2e9a6335141118221230210d421786bf0d7a1aec44d8d37067609bc02883270dba34c46a48d3d1a76183469f85b10afa163c65243c3878602543078d350d7a156a69ac3c3086a02542148d7f062a001c3478e211a6938ae6ab8ded1bca37646b94e2184ae0884111849d09ee00ac13786da878710a421a8d7f062a001c34783c309aa1b7c1378e1d91361b5a6cec02f006a356a1e1c5550446088421484351afe0c548c080070d1e02546dc8dbb1aa600d40308147078621343de809105660b246da8db71a831afc6a043c39b8615546dd86af078535fe04a80071b3a15743478435085e35fca35833a9c2f36e426d8dba9c1710a421784849aff02540038d9d0aba1a3c6bf8d350d7a1b5a6fdc2df0db9377e5378a8f1b630d1c52f4d9d8cbe001a6a3c6af23a9350616c86d89a73088c10f8565027934d6307855a98d3199c36b48c9a356037a194d0eb051902560038329012a232252bca5709be136c7004a579bfe1394706499d806600bc6aa40958d1e025435c855d0dad23260b58dbe865305ac6df86b90652001c2148435062a1a6c111822104ae1b6436b826f0056155c2b28ddf11e10ca60b58007085210d418a869b065235042a986b90d36232469b899985aa1b62464cd3d0d721a6c36c88c91a7e0a9c16f8d39250e35243c18d4a91931ae44484329844608848c084d50aa60ca48d78d408653135419484db235e383a194c4d5235e380a0b5c007086a0884214822302d60ca44499181062a3672449c5531126139c2708db0912734f426c8d3a865305ac26a80070652224c27384e111921fc46ad48c9919226643f88e069333155416687f11ba235dc18293b5114630da464c7f11bfd224e194816b09aa001c6968d451a6a0c1416093b50fee203461b8d2f0aaa34f426c8d3b0fe31a64634432982d610d4110842f044646041948d2d1a8a34ec26c8d3d0aaa34bc19f814306561fc415382b526ea34da3f8c2230442095c24e802b043a30145378b6104de30fc06d856119450ca611182212302095c16684e709c2356c6ff849d005615540288d91028e00bc7038435043a10bc19f8d77018a016c195899d180a2d844cc8273190a05a40b8879b0f6a02320b5cd471a660b3452b8329005e051c0b587f129ea224a3f8c16b1a66351c52b8329044608848c08257093a00ac0288147059a10d421785550fe223243d987bb21d21f4c4478dd509ea37ec6c0805b117a37b436591d722ea16346d74dfba56a)) (q (ReplayFast.packedGroup 6 0x386418981168ca3183c10e86090c1a088c96e86511bfd211610e82231c0e19446ed47c7843a088c6bb8d710ca31524189810687870f0c6e186ab00be05ac1938650878704540b58dc1043a088c6f28a871b9a0c4c02681178a8e041a08ac16b1b8202543fe800f00b2045408b807900ee1f1c6aa88450786355c6f28da5005e1aa404887b30f7646dc44792b911b22b5c6f343c382d6025408b80790f8e370408a8d55108a01dc02c87fd0d56229c6ce802f006235746a883c31aca353c6ee91250cfe35648fa8d66914f025402c87fd02d602443d990e9265e0c9c0b586ab0ffa47547094845812a01643fe8d611bd2388c0178d308f8f155c08b4659805e35221e1cd611aa2355c6b484e1115d045e08a809500b2007c3fe816b1b820f0c34d86591c1e35e46ae80c5005e211490387b50f661f0487487c72592379403e8da9022e04641958e130dce479c45382970dce016430688b50dfe16e42b0855d14f9229e6e0869b012a1b9c00787fd04fe0c0499280de908b135427385691bfd196604a80590ffa05ac45384e10d524eac35484e102d635344228658937b1a0425548a7812a016400787fd02d637046b08d7d005e26f404887b321d2229c6d6807d1bd234b635b88b6914f37046be8d61012a003c4de8dd91c461b9c3fe805902d600bc04887b30f8e46dc06283c30d36045400f80850332229c0418e2723ce22d637386ff0aba1d4c3a8856114fa045a1e1c115012a01643fe816b1b8226746aa80910f6a45dc1e18e0f22b622046e943c387861ff40b5899d1b8204546aa94f5012a0214174829900fa1ff402c816b133a370408a8d5501221ecc8db87b522ee00746eb8d611afa36b49f493df1bb2229c701868b1c46389c45a8e24937b138426f84db1c362b5c70148bd9ae249cc6ed43c382d61ff40428153149907563ac85b8822b021404a8081022a0ba4217807b086a0ce402c800f02d637042a9880903aa37a46e68d570786378a404c4ed28c5075604a805903aa388c6ed8d651c0e0f0e27393da83ab26748f5809500b21ff492388050f760244404832d17e2356c2738df6822b025403d808100fe01643fe80851b8207541758553078605ac08a88bd1b0235f46b992fb1aed22f632c87b30f7643a444788d9117a4e1471148d99bd237b495a8de2878713b42b4411582d6370426a85691b3a202408a84e71a76378c6d383c3117a364440287bb014d04564048d9d1ac236b46f491531c0603142728114901335f42738d76822b045470d87b30786029c6cb4659a40e354a2b4c53f22f1075604a807b010205ac0ea855324bd0756217809500f610d404083390ffa0214696416b9b820a9c0ea8db7137a368c44d809501020a9c0ea8db71b46226c04a89bd00f236dc307855b0dce075415384330c1a26f4362816b27760b3415f8e0f1afa36b46eb849500c2051434d889b012a358400f800f005e03148f3828104fe0e2c1c683011b2e1ca40f08155258a0c8408c87c90f961f043cd88490f6e264c32c8e21011e149c70184d522f105ae166816a83ab0754153868f101107568c086bf0d720a9c34781d51a6623643338dab0dbe4cb42b486fe9b57075469991810d7e36aa46cc2b311b1460615393089137013444d4d6380a6358a8b5c75907a136de0ea8d329b4736cc1638dbe9b1b1a642594bf98386084258ac1fb016d226e34d831304fd075644d8db500e607541538095230245aa44dc1d5056236da0eac2a703aa082c58a889b24de2fe48d64d358a8e47ea5fcc68f1a79226e0ea81ff04160a9c306889b17f21a3c27f8d352381226e5fc8b151136366415385111b1936660a580949b1b363405d489b854e226a58ac2a700de01cc03a889b97f2183c90541d5854e183c58a81d500de01cc03a80711b4a0ad490b41d5962a0a9c110821f012a010c05e889b230236646d081d503a60ef48ed4d99854e36649dd8da3058236b28c0c3132301485e6d6920ba616156a8edc60d09fe144c2d84b15962a474e0078d8d8086025258acb1502a2025404e8073054e1b7c5fc4b1592a60664153860d017e02dc287851109f201cc2d98d631b1a0ad47018d971c1e2c5470d4d8d8c1a06642d98de71bca378c6c68b158b2215f40f28b14a35720ec95e44fb85be13ea8c5c2b3064a079c1d293e723c60a22886c04f0a8247ea82bc435085208741118101020a013418b4e2189b61312708c151008602ea706c22104460964040802a9c0b1a340208e01a3b646ca32bc69509f5045612887c721d20a3414481150cae068c3cb4df18cfa0aec3684de18c4e11343bf4dab856637c26c7d0e108fd355604a800f1b7e139c27484e11bfe2b5c7064d3b89ce13a47004c3781024dd22e5c5cb033e36aa5fccdbf056a36d24dec2b3059a37a246fcd851147228c1ae48dba55e443246cc2c91bc105f619392a1248d0036006817c91ab14ac30148cf8d1e1b6a43fc1e90b22474a3fec0951aa6050c0a38d6f00de34ca04ac007012a254c46a87fd09aa144427c887f119e0b4c6a98db91b7e36ec6da81430d0237746b785571b85233e04a87fd0a1e001c4a988d5016a02b426a82a71ac6354c6dc8dbd1b66362401d934a90ff001c04a895311aa1ff405980ad086a0884214822310fe00ac12b83151c42236243fc0950ffa13e4287800712a6235405a80b309aa) (q (ReplayFast.packedGroup 6 0xf0e020868d23650a366e088451b821a3c70e41158c1e01bc2ad40599b820a3408a84a300b21f4c70b4395827e34d43fe41159b82016434783950d7a04521cacdbb051a0164110821d0c9e00bc01883c31b3a26746a788232712357c6ac8195072a1db46b343c39b820164146864f006600d4347865107863742328cdc1051a193c01a821d04460c4c32881068c9f0184146805902d6370410e82230c9e229c3e985471a6a0534083813f06020c4c04887b3236e22f47028d7724e6381a46cc2d51135229e3278dc100b21a3c37385470dfd228600f90b88c9f370402c88a70c9e1a3c37388938aba1bfa327c06102d61ff404887b3236e43a46e080590d1e224c45086bf23aa193c3578d6527be266445e48a79b82016469f806102d61ff404887b321d21a3c449946b114312f4715925f27c1224e03087fd01221ecc874809500f2370c9238db4901312ac8a391b28fa7140ca31428d801e0254026804b009e00b402c816b1b8210d421784a3051a1afc3e9880911260cfc15082d91142018446c88a703da27f404988b50f6646dc45e49fd9c0e35dc0a29372914f003c04a804b005a366c4538d4691b337e46ba86af263522d63cc81ed24661fe2450cdff1b26374c6bc8df50d1a05149f24893843a003c04a804f0096128c6e08059051a2024449814d0a8e0414180804d005a05ac6de8d891b664d046dc48939b82016414686bf1121202635f800f012a013c4488a568fa737044508058851b0a34251800f012a370402c816b0fa6003c04a804f1bc6379426d802d1bda2024357931b1ae50a36251800f012a013c02c816b1b820a1402f889314ae2284404925f116a1ecc8749247051a1adc70948b5801e0254025802d0122024c0a288a703de35ea450c00f0fa60252449c2850946370402c8845801e183c44886b90ab6202621a842f06760254111821f029a04f23e9c68f0dce1bfc07d87008947016435e84a31b811f1e34693e48f331a349b346cb8d9628140b98a1a8d9705e40ba89fc8c131af4251c68f022b13dc36b4059810a05ac6e08435043a10bc08a805909aa0e246df84e109ce34ec2a38dff0946003c016804b009a224c6c88dd11c0e155419f86831aee016c0a2832b16c218240468d2f0f6a1ecc6f191770fa61b2c8eb915f04d245d42c683a302d206bc6d3460983be078471644a3893a05ac6e0821d0446383469a81071bc6053418083130d5635dc6e888b7006643ac440433784ae0134015405980b236fa08bc699009e0f0a02cc115010a370408b849d00b200b401a8033006238343e3833680b3045c2a98115022e128c24e816b00b23834027804b009a1e640a285551aed016608a8117094601640b58dc10f8e378c422805f1aee051430480908f8f1a649ca4609a4be228202ccdc10a8e05ac0078059010201ec8fd813f101202446f193cd1aed128e08b811502d6370410e822309461f1c304800f00b201ec2a385531a6a041c09f8301062602447028e2f1141182608b85530f8e1a042518117022a05ac422925f0c12016c45088af828a0242450c7b30f7643a4447932f11b118266b9860900be4452422c14d1b291f1e08b849d022a38340258845028a1f1c2aa8d6a8f8f154c24e8e0d009a1b2c040868102d6051430488a10d4e223444792d122ee1eec2be87c70126155468748a7828a35aa422c115022e1274706804d00961a040b58845114e4ad42a98d9a914f05ac08b849d1c1a0454025804d0d02211445387b50f66455487487d3106e154c24e8e0d009a012c0428435085e22bc19f8c3722be0bb41dc86cb1a1e020425192b51baa36bc27a858d23ad22be08588a0914f1274706804b009a1a0442286cb0122000402d81ef1a1e1564450d2b50c13183c304860d0aaa45f2422c00f043e2234447915522ee1eec2568091000201740ef87c71b0e4a046338d368f8f13144504799843e37446c886831c0e1a9c368888d111e45dc3dd91a70002029c6f981df2502369a262c17504d10cde6e88d910d36226c189828307160baa08bc1151b82045c19b802d006a00cc26286518a9236e2262c21d0446041c18993031ba10cde6e08337098a04fc69a44c5866e1f1c0b58dc1043a088c2a38d35029a041c6bc83010626016c6e980910fea22021e1c54909750cde6e086e7066e151c1e14337809a003c0b5830101de0cdc8bb88811b650cde19b8847257e36ea19bc223043e018402f805b1bca35e419b813c87870134025804f02d6087410f8105027e0f0c3da80910002018402f805d03be37fc6c98dd31bca36a434093e5250237d21e1c16b1b8245dc1e18d911ba21a0c134870306f21a5c70443c3a2aa37043e38d9325fe385434b8702822f045408b813f02d6370410e83c300c21aa432885471a6a0414016804d0602376c44091b909891946354816b1b820874328854723f60414016804f009a0c046e8868329e11946354806102d61e6495a43c382d6370410e8e130a8e34d48868105005a01346ff83011ba64ad48bd8880822f04540b58221043a087c1e18259022e1f1c70986a70ca24ad444787bb0122000402c805d03be36a40e983b91bea07b49298d928ca305ac6e08221044637fc24d804f0056194402c93ac8f8f05aca7a411784b205ac6e08221043a088c0168003006a00cc422865126421f1c03c802b0936) (ReplayFast.packedGroup 6 0x417a957c1cb28bd31a63478c690dfd4aa607b8314a20f170488352a1839e0f2a947c19d075d4a3603e92c6a51711741ef847e9bd343fc87881651bd1417623d905ca50f10c41cf528388821df2940c7590f2149fe13683188e2b1c548c94e25836647ea17ec2fd1c491bbe291870f0ddd49d623d855721c949be9568e190d920cea936c273072d49ae139839ca4cf1d14956525f887e2912194c0690651494e1018538a49b070426685b68a6b129429a524b8c0a182c2a5524984ba388a91dc1bd1aa548ce8988a6aa4531c64713522185f210da90dc1b925a9486603780baa42f47ec8724e1d81fa3872905c72b1b2d481e12491fb826e486a8fac26d05cd47ae313877ea3cf417c68651db88ce09128ebc1392575474e1108365220146b6313844d230208a2716c7951a1d04d609a8e2ca317043c2338ddaa30344c48784ceb96ee2914675517d84ee47f28bad20f001e48328adcd97072e09b413c87390cd21d4c1e483cb22a701f41505147a26229f2892c739073544360c1818b00554416218833aa17311841fb8d8f1a69417e6a38f9aa0bb231c03c90e49f370d3c6574e2f8862109c1cc4e2d825e00aa715c181005538a624f94ea93ef27dc4fd86789c4f11e409d91649c4b148c3774e2386ca00aa40bc731102d388645c90df04893876316823a9bd31cac1cf47578eae37a270dc1830055386619d8e19067d385e11b8e170471386603c82a29c2f012c0814e15847208dc025920c9c273e547ce875d1f35383e23c91649c1b0d9c21b423f835608fa704c6610cba1d6a6e1cdc3073d381e03e88c69c0709e418c4df9804207626facd0d1bea37e4378844107a60d3c6f68caf07fa11e467a8e0708ba034423f882f0fc2438c535877f0c46380a703c2f508aa016488283149c07348c07e8b929beb37d46fc4dff819a0bfa6fcc35518ed37de13b831887030e0421b4df588aa0d3c6f68caf04da36d26f9c47b0f2137c61c583189bdb0d5c6184de98ea619e228fc2f90a3d379e22e91129bcb20d423f4de3869e320a6edc6350489375e23984369bab06641084dd387ee11fa6e8c1ab0c6a090a6e6c6272979370e218831c9b77115c11b4db784da0bb26dac2f5062d36c615f93de9b5f3534a384dad807a4f121d9c4d9076536ae02f918a9b531aac6f8497580be25d24b4c4df12d1369e30a947e8607110c1814da585824f6a6d1c04126851c1600887049a6318c469841158d1604526d0c34f1b6136760308e209b3711d4a4c4d998c6a5382053c031014d365e22b943c9b2b1114a144d9388aa50ea6c8c03d278d362616093a6950f0b1c5434d87807e4d1a1dac15d0769360603292f89abf11246af4a6b889a29aa453c075114d35f602093809af701b49f04d7989ca499a6bbc03f25fd35d622c94009ae701fc9cf4d71856a4b226b7c6af06564a926b6d05f0eba1d943b1905c90eb087443a4871843e21c2307c69d0c1d35ae24e8e0c9ad3142c97b4d678102475a6b2c46d2999358623c8715052a44ea6afc62529bd3576312847f2222537a6adc61b088a177c31e915129b1356622686270fc2438c114943921e1355e30f8173089a08a26aac291243129163128a449aa711dc09d82469aa31b1c2d484d29a9f1164a2c4d4d81e2524a6a3c79522c134fe318861b0c7934ee0e792e0891f123c1214d37885a108c18b400d818a00dc0064d358c6a067c1214d3382564392698c5bd220d34be23893ee9a1f11ec3c64c6788621094136831697ef1154a11839894fb1104a0f4a6b8c4e08aa532c0792411295e316823894931ebc1224a4581aa08aa519c5d119ed289e30b863e93fb147429e8610933b1a5c6cf43b3806a1a0435483b301261ed43d99155236e12b42df8e2887671aa401a86810bb2173492684ac87630ecc20e83b0854b0a9429c48bd80be4cba453c4f91c211f4e8bb92cc8c1f014c25d45cb8d264e2a1cac07102ae07ec0ec43378442088c19b428d8d2e49aa08ac37904d1027634084e32229016602c809d1a65028e20682e4813b028c04e806f1b3102766e0828d013a045403a895302d504568e9811482d736e46de84d71b75027605191d3051a05ac6e08115086a10bc306821f00ea027403980710136026419c85b317fe4bf445e40a3a3a6370405181158c1e0252051c11523a60a340b58dc10c1a01d403980a3014201bc03885b3072a10bc21a8339043e28fc4ff8a271492067c45e411582d60a343e980950ffa10bc039843500de0ce42e5811500ea183403885b31b82087c45388bd148a027c51948bd9b4a0c946b648a792a625722e5c0750c1a01c42d9821f14ca28fc5358a2b013e172c50141158fa602546e08d3f00ea04523e9d1d3114d194634687d289471a340208650851b128c146807523a60254453c60f1b81211607a86fe901306746d0464f817202ec10582e6851b016469991d31012193c1468dc1086a10bc4a9860f072a0254039806f067221140378d6e908b01cc9208db526b20c9404d8a6490130a346df47d380822022328d2ff06f24d32327c50f09450a3602c828d0a2634ca146cdc10d1e51ac6e08d3f02d610d4217833b051a128c037925f0c9e19443e9809b0dbd1f4e3fe84350852293c51f82e1062919463fe8429085e0c0436f809b05c62fda327cdc1051a003c251860f82a234d2251c0591a65))))) (q (q (q (ReplayFast.packedGroup 6 0x51cc237845105ea0a4c6754d6190364ab438c874528a644ea675c4450e66445c46187ad19d629ac06887fd07b644ca149d1371ac20bd46fa911711861eb453580d10ffa448418a9123086e1bec137954b052619e2a39c46f2a61470e637922915cf2b9ca8f8b3c95cf31bcaae8ae7172544ce22391330636205437888bf0ef52b9ea8a844d15ce0864228947317763234399911706c211941ed88b9117e230c3eb88150f5a0bbc8e15473aa7e113410c846f08a2544c53580d10ffa1ccc88b88b9117e2054677846306c20f6c3eb82ef226550463788318a287118ca084ae788a244a46fa8ae72a6e2bd2573c45122525584313947315ce54848a18d94a8e71144237821f2a46558c17784450432544ca39956588c60d84a88c8292a21558e2228733222e44f4899556181a2557ea898a6aaa43548c2228ae72a423232aaec46f2a6231baaadc73119a1556607d8314aaaf1c9c2bb836ea38729ac8e1837aa9b70f54a844ce399c6536c6604ce387d60f6c67143c986d60f22aaac36106f5554e14884712275554627c80b8aa9f051c73a4293852655361b68436aa9719d4014836eaa9300840098100aa8f008408055458e6e187c0ba9440aa6b032ca9a55438de2097c6da50ff888a43fc58f5473888a43fc57f41b188d251ca0d6d53f194d00260d88009035955066608d052a7f5434898942eaa7b0fa48888d94aa77095c12c82e6a9ff155c1234ad1aa76100ca7f8ad0aa7744ac637553984de03ec18c5537a7be3342a9ac26f020154ce0218100a25311b4894553188a251ca87fc17121fd54be228848aaa5b189ca7f552b8eb24ab2a4bc19f03e91086a4b8420a50311d4940448788d21004243552982f21cd41be54db87c232d2a58c2911a5e0cf421894da98df31bc5c95105aa5234ba6e6c241033252c46aa8783220931be6e68df51892445c46187ad2a1a31baa94c4311aa9386e70d87e2aa4f44b4417952587d611faa87c44d2a1d1bb61b48d5486670ccc3764dcd9b9a1fa446291172a29548e1f883db15fd54861b0873302e20df2a8fcdf51816445c46187ad2a1a30a2a8cc3150d365462a8ec29b0671546e34a8280aa33011c14055178fd223148a055159bea3362a89c7e92a23231488b54ffa9fe445aa87c7e121c643fc1bb90f0aa1b111431081790451516e313817928b5542e417950988ba11fa897c44d0c4e1f84871912ea5ab0bd496a4dd188ca3742a83c73323014b569c092d4a25f29ac897877eaa0b1f841144a9380aa2a4aa28c1ab0c6a0ebca288242aa071a4439d550188d6121aa7fc8c30f5a3652a7ec013003602daa7cc62728813a3e313844d1d1e29aaa7bc04d26c14ebe9d78fa6a9eb01340258396a2d311dc8b452c9a9be4b2408154f18ab6132c2b746e98dd2156aa76c00f031d53ae1cd80510731537e00c800f020551c6012801701fd4e1622b9384a793537c0238396a70b061c9e494929beb4e14a7584071bea51c2a75d4eb270b1e548b09384a36348948d854eba70a436623c90d8a9d31bdc69154e785f603a496f54e58a8e197aa71c66f0cce1d6a410c82111655386364875aa9b71e0ca6d549585f65252a6fc397285209fa149d1d70672525414954db86620f22a4cc1cb038a00aaa3fc105292951de38b947580fa0ce2a38cc3106a631da38bc717067d517e7358e61055e397a376c0cd0dd951662ec8d24a87b1f84a5e4b07960e1734684543b8aee1842936c457031649b290bc8e1242d1fbe3f78e1b8fba07d24edc457043a18b499988750e0a386c6dd49d993b2276c01553c9a8524f241cb54399172507aa14c3970d3e0e6a957c473255d375e1b18dd6a847112ca0f540185ce0bb4039916ea7ff1bdc7f453859bea4e14657526b831249aa9f7c07703a54f961fc808703f14f8687d90f0a5430d8c95053df82e64bfa9edc3f903ed4f662378484a70b0d2463b5181a30237329b3c46d224d3a3e3f493669d0f3a1c73b82c51d1d4bce97993851cc54d0e35c9342a223444423f53cd8e9e123e2b98635091d4f1e9ff81f8a76b18849da53c5a41e003c8fe4ded9bda34329e0c1b904914efe26585b2a76b05cc11453af855e3e329d6c06f00e60ce238bc71705460ce29d5c1bf28ed4aa622a827725514e9e00b8029031d4e7e3c7878d0e1e1d5a9cac0e7019d4e362268a44a70b0b3415990269ebb0f947ae4df59bea11bc8f35341889a43fa6facdf50e3237d49a093778f2a51ea9a0cdf526820fec203937705ea4e0638c92ad0d9238629bbd2d51be94dd62ac85b6a6e73a4c15a8ebea6834b6c6fa505f86c60f1a6fad3411bea417a6f4c44d1bd14d9e4628780a683417c2039341195d4d8e29c807721c94d6622a818b01ee08ca9a8c0b726a201141195353908e45dc1355351808602da9a6c6070ab54c9622a9324a69714742ad534780e2074a9a1c6bb0f214d061a68c30a65710c418a505fa0be4caa997c04301714cae22a84851a194c9613c869107314c86a2794a90f214bfe22690ff0fd251d297ec06f01764bee008813ca5f3144436f52f7a44a01c405b52f3a5e60ae415b8e6aa5e73e541678e60870b0e1421b4e258a72389487252e188aa09dc0c58396a5bb01c40ec52d58e3244ea968c04306294b362378488a59701dc8d24bf784f22fda964c01303b14b0603982a2a5770224328505f88fa) (ReplayFast.packedGroup 6 0x30460cc8c10863f01dc18f5171892645c203fc07f2935573e22b910d24920e7aaa6c43f2b9d3cae110954c97ef1a445fb4f1997e23c641938f2aabab112c3be55d3889208aaae8c41f168d409e13b9026a5af096496b55cfa22208aa1b2c18106c95736398892cab0b043cac25131a262107aae5c4611a69485603e9214a1bb3564535843121b946f623091bcab93107c52a55bb821e476aacdc07f09a53a5674a863ea98718cca614ecd90f218fa718ce311c72051c7664a4394860fdc4ff4eb3ab3612d274dd0811d3656ec75955c7889208a2ae2c0210026040a0c7c15b031d56f612b95bca2fb115418b917d0635282e2ed85df1415570e04481f69baf087c6eb4d5d88923572ae0d10d046d56fe6ac8878ab7310fc1155081ab72420426d9092ab7b096c18b55bb89b23a92adcc4e109ce41d264fc6170c2a327a1b2c57706c9490e9218b47069e2d02921c35506922d52514c41f14511c1e34b92430e0d56de3488695073156bead784b4ab6b56d458185c71a0556d62e985bd160956ce225914f0ef9566e02a959a97d317142e88be88eeb1eac3ba55b18c2e18544ea55af88ae062c0278232ab5b186c30a8a22ab57115c924839b0732095c8864ff99ff23a341548e7c9ff30afc1598ff8ab530f142d8557383323a1aab8c4671d0d1b2623d95710a710a9636483c5054952fe12b94be848318cc3d78240aae311ec6f994cd21de55ccab8535b86c611d41e3436586ca4d6aad3d4f502015696008800f0279568e6f9847b254e14e2ab9c6770cda1d6a60cd573183156862ed85c50ba23442715c04b1c55567e53e8c9ea97f096417254258fc2357a983c45528491d4e7e786a91f850f2623a87530791409e0c48056a00718cc8b14e31828a050c7184ffba0ae02527fbc075008e02ea74ac7eb04853a1e31994bf04850e1e3ab879087030e1c1c04e7f86c64c1a73cc20f0716085215cce7f057239e415782c71d0d0ae673f82cf05723a1a73cce7905763fda73fce7f1d2a0aac1618e869d2b409c1568e949cff400c7fd82b71cfd56760c4818123f5566e22a804f00a6370aaccc5c50ba2340aac0c4d30cd215e2943c6950d2247fc18c831700964a1a8fac1bd0bd216ca8a6c07700f2417a81bc0d5168d388e30c9282986b115c10e91231c4610da5fac40b23e928f651e8bf4952317442ed8a9097fb1184ac94bf597fa4534ac08bf497fb30d45fe835314c52fc61958325206d28f65f88a3cab2f19a432e8738ab2b177c2e88ac29a8b1b3c3bb4a5784da3512079c0f314ad564e220847eab072e9cac1959194fa1104889558fa1c6107a515ca2b173e0d3c5144a2b868e0d54515558d8c661184524558b8ba228daac4c457043a19bc6ff8e0cab0f11741d6557f8bbe55faac2c46712d924e64a1841f1271560e1f08ba29467176c5195581868a0d24521557f8ba22c0aa60c63308c25302520c60b0ab50fce1f983df148155f61cd871d224928fe4308640947b28f45278351147d2fc61aa834f06ae2fc2abdc5df0ee955e61f08a0689d702242755125a8524492abbc3e514f555d62258c349bf300646fc557388962fd251ec347069628f2ab8c1bd1c4a55be33a866b0eb545361a6834514a93066a0f8c189a634534698556d815e155c0a9556b8036003c0ca556982561f3aab3c4230f1954be2338d34a1ff458465790ff186211bc1a2952f18ed510e18d80512885558e03e85b2aac3100c06050ff88de457487f8cd8a3d711343f090e314d647ac0689410a1ff5574a03940b08de1e348b0874517262fbc58f8caf08ce558467a9133103a1f8487f5561963e46846958d3523b243faaaec1ad154153e639994f8a80f11b469953f3a58a513c3c553dd8e7a4fcc1194b31a7ba10da0d6c1ad22c2501c598555b87ca07daa45c46f2915556634f873aaa971c247f995438e66556a45ac03511690cbe19783bea59b114c9664ad18802101c1b748a195a2228433c52fb80de4bec05c554180fa45ba9f7d52327dd54de34782e6aa2b03dc6f6c185046531be2088fb087830f04a8a41ad835a0a9c6378deca9fb07fc29c4c6f8ef631ba96ed4fd25b954c602380b6aa4f17a49df55238042006c09e51c791c2471a450c8a1004a04f2a90c36f086d547e17382e5016a1b5aa8ac15d29d109ce205827301520b92a74c72506dd51462329450a81f1114310940e846b18b40c282348ddb06d4376548fa91e08daa45c407291551ce0e0806f0429387622c8e1ca8a711b429c54019862098463b437d88760df2439c19910e508d607c8234a78311043bf432386460eaa988d1fb278200aa363c6c7238d4b563848ff2a51f05d4a5c52178c4645028e1c453262144ce1b083d9251d1e062238780a217197434d94009f371a7ca004de387b20df243ad4e918ed0a4e10e91230c5a21d428e910b242d06b614987950359358638c9552903f0d8422e9509103e0eb2675c26f2ab106b68b081ac96bf1114a934b319f363432573c1791e9d06b614981ad16be0d3c5c041ad95ce37d46f18ae7069e06b2573c2931bea5502568c023003a04f2408c74f0b7e1dca3bdc46f2a5d0a4e6378ae708de470c14992d518de2b9c8e18293167a189c6fa8c0b08de2b42149c46f08a237d4a39829316da2ddc598873306c20f6c2328d61088e204445c837b2a861dea149cdf519b2)) (q (ReplayFast.packedGroup 6 0x1bfc4ef87950e7211bc3988fbd1fca1bdc29686410836261c771887913e6143c07890e30bd239c4478942f121e021c4d890db12c908c60b386710cd6198c33a849b0af618b437f89f713be27b42e88fb51fa214b476d82311e8e160439c8fd48af7059c2ae862e82d711dc87241678ac6059c01d816b124e124631588e082d7087433186752b9a1ce46e34167893a126c0b3403b893a126c2bd803b02cf059cb1d816a82cf059c1bbc49f094205a6324861082cf58e424e8fcd09ae58ec7ec403b8af6135424e849b226200ec7d98fb709c213747328fb506ee1a2432088790fc2438c9a090f11bc21cac0b3820b0ed63e820b3c6f1006e0594068849b093a3ecc248801f002e02e405e814f1e060c2403380c5107a1f0c3d1816902ce23f46e188f88f87094412787c28d130ddc01d849b093a3ecc2bd91311f6e13747da84e11cca1354248801f002e232c4d688eb029e3c0c03380c50d1202f4484883d107e3d0c01b8dea907f15ec24d803b093a3ecc8988fb709c2399426e8fb5135a23ac3448225274d20f640287f91ae236143e1cf8f05a63dea344c49b041602bc7d082cb12c10dde01d849b093a3ecc2bd91311f6e13747da84e11cca135400f801714d63b5c3f087e902a221e44629299017219048788f43041623ac1bb8fa0807715ec89884d5003e3b6426d84d709b23f3c7358f051f4e00ec068815114d64a643f087e91e9221e4462864121e20ddc475403b8af63b6426c913109aa135c7e784db1cd63c147d3801f002e3b7401d8f7d0f864a649b780b91e923d940ef81550d1221e432096408d1358fca87883f0d111f0e2bd91311db2136476e86710cc61f0c18083090e023f6a3e1c57b1db2136489884db1cd6053c7848edd1efa00ec26b8029003e005c01289930f8620f434488790c8215844ec4689a1c658fc8788689095d3df633886630a4e14b437f8fda9e0b007c00b820b017202f40a8814f05ba0b5c76e8f091f023e54182960e9db315ec89884d5093a007c00b8fc509ce1a042718e671f8651b47d1820b017202f40a8814f054e0b7416b8ed91e0a3df47c88d7121d64da2a36c6630cea1ce42bd849d22623f143b58fc8a3eb43ac9bf513189aa19ac33186d693af0fac4bc49d586c61154a364905a262357a3d0c25304aa1e82449c4672bf515ee48296492c76224c4ea89d70af627b24ebc6491fb1275644989ed0af636f4470490593aa24142ae89ce93ab224c4ea88790fc2438c535852d1bc127564e786270c8218fc31986311287127425089f3128647d44a649438bbe243a482c9cf0c4e241444988792c7e2752449c9cf128615944494943ac7259244e7862714d61f943f0885710f218fc2ff85330aba2412449c8f101a2224c06a89429127273c33886631125250e4e7855d2c725924b2282250c5d241624e84a10c8218fca1585df0c66275c48291f51285591624f849b0a96591446188610c8217444ea5639ac72126c3248db911c159264e785652c81591e0b29340ac8b50744ea5643889e122ab20c8eb135b54fc4f348eb91d637d44d6563f8fc2438c9a0858121e158f63958165235958ee3258dcb0c8a2382919d2331bc115ee2bd857d235958e624d8fc0ac6f160425756358dce1bac19f46678cba199c3815633874e0c9c145563180e62292b17c141011958ae02e962a9c0301840198e00ac5b1a0c368562b8066079c16180929077017c959883b095558a67bf82bf1cd1589e73481451e0d589602490ec89571a142555623ac463d842c98fcaac4716442c78f68ac4358847a1857b1e9d58862bf857d1f795876343961cac3f30c43678d18895b0104256561d860e0af48d94d6b80aa35ac9de561b8a0e4e6a889c44d22263782b0cc05f056605f2b0bc20b01792c560388b14a6f30acc0a3805f26f257ba255c03b095558561d1858d0729584e030803103da024a9c3c051270d5846287820701794ea635c86da9a874a546a18d66a74b01740f39134a53b4a740494cdb80a24e9265cccb319b60f6c65c46c7893a1b1a255c52d095544d627393a889fb13f42d282012269583e35b82a91b0243ac1e1560d80e60b5c05d560b860e46cab04c073008e0b4c05d56078c8a4e5ab02c6f71531580e2298232ac031ae436282e8abff297c5268351151d3ddea2f82c705763ddaafec1731c364ed2afdc10f2bf318cc30c8a48870f11c41c34197832e43c2afbc3e12a1157ae0b9934122a257aaafac03d0d1609aaaf9c50f1c2153de1c694f6a52701c40229292abe336044c987c310014ace01782b3256557be02f82b3012147c635b91f0abdb010413555eb8b7a34faa00d40119b157a663886f71a3d579e58c8b1f0b9e2c3aa76c01b29d957966118ad301122932af1c5df0c8157860ce84651d0d577e315823a9b8711541368dc2abbb189c31c914f21e1576e9a091d90485576645692828837174439886230ae618c4a40887710f2216c87185830efa1de420d85290c05575e2289328aa4b11dc3e78539036604d2458c47f0bf61902435c86b1161536621d9524a93718c42e2863ca8f350bc39b9478876701841d94969806625a2382c21d0e0908fe232823e8ddb1014376526b881649aa08ac03d022935063488d40a92b1114a6c47118266525217ec71105f910d621a80590de210a418d547d889651f2a23c459288d) (q (ReplayFast.packedGroup 6 0xa8a4a6c6710cc6150c37f40b788d202da49dc3fb230d24e62ef81d4924311bc3c8491d804a1144003866b123a11ac17a94a30a96386248ec0250cd6007caeb916e91e319c433586630cea2284475c0071c51235e235913a91a73e747f6832d1e2112860788314893f06743e1449d80762482012c025126909fe46188612bc502de1fd937c804b02dc01292f1093a001c42c960311d64d32012c0b708de08c410e827f000e19c43358029003e005c012819327ea436c1c182a306ee0bfa05bc27f02ce001c00b849f08da08c44ef8df30f9e18b429c88eb0ade4744b019213016d127e13f8167288227ec30c849f10f2438c250897312fe1cc447891ba8943059c4fd8619093e21e4871844b283e27b205bc66b0cc6007c00b80b709411b266e38f8a857b50f443c42b9a46a0af49d74283881252da13fc28302ce24d410e827f259a543c49d88e084ff059c141893504fe19ac33182b90db2005c0128403255a55bca8781030ade580c2f482051b1509fe335866305721b6400b827f050600a400f802525ae46d446b42b9850619c433586630cea0ae446984530d922284a878007093a00949a68e168d93001c00b86c891a70ae446949198c3245042e287a891a70a0c469803b123a0d2448c48d38076234a15cc40d08d608c449a428385721034057866b0cc6005c23790db050653ec17642b98572001c4344377825a0cf215cc56505720ddc4e742b98572216449a42b982ce27ecad894070572230c430849f8c7e18cc4a642b9930e01640b3940713f616ec331866b0db624e43198959002e198c13f80070ce21274014801f093e19d4012846f224e156c0a7812d05fe4b5c15c8403090654824aac20b03fe16da4a8c44b0c321ea43bf49418bbe18f2496c453265123c62ae898691d7005c012814d0205194630f857302ea51e22b5c3f72a99152e20192da8937113c93b4491a0360ad47ff41d59d1e5252083c3070ca1001e47881d5002e00940038491093603fc2b68106800f23c40ea85bb13f6152c003894111e215aa323c64711d6430c3b0906691d71d743b590728c8f41c48668765218115aea8789871fd1001e4a0892d11e2075400386470f29001e00f8017004a238410e856b020e001a2b5c21d0ad623ac4e7494191e219c43318700925b25044aa892d11e215844a849558ace24b60ea894111e251c42dd849b13f6152e30c892d0c8221e4871803b0e62575448c449b8c8a19c43318701093e126c470854b130e37024a8c6710cc61c04317898713cd15ae00b849f093600942a5856b01fd250e206823091af254446b834912a9250610e846f08a6009433888f10e320bfc21b849103aa25044a185f492830874a87849111c215944a0495992a252cc4af4943805219d4994912706dd23c649a88f108de124422c81d5128603c42b282330bea08241184943926a1244a87821d11c22506493893b8af615ba493c6630cea1ce47f9873113d923c649a84910f2a49d438c8557124e23c47894927aa1e12444fd95b10e321e5422c81d50cd6198c00f801701e2159436b85f50bda35348d0956d046645bc207828102ca584415c895b274e256248ac03b122923ee228942091d719ac331849d09361b5c92048e988920c2411544a18db2362a118c453090907561bb81d5046215740ea4231aa1e249a0eac5570462059c4fd83770f9e07544a085c51285075638c816713f656c411887cf03aa0ddc3198467094218fc43b90df048a043c2e288e889431c643e781d508ce059c4fd8633093a12842d981991d2907560b389fb093a128449d85c50bbe265c47d81d50b6626340cc87c284631c641bb849d1b7a3f0c47085570f9e3c1c7ec878311d63f5c4cf82311321267e0b389fb0c8221dc86f894d02ce27ec1bb863308ce043c121859511d3272c2b288e891e3267c47850e1ab9643844bc48f5807623d249ac03b1269510626a94408bf717ec23f5425a84a21e20eac49d0942070c0ea560b8bde3f62488c03b1221509ea138878947f28fc46155fb8c764544a4a55cda0460aa4824550f843a18b447047eb8fd6578aa58c6210e6a4422a55c6cd0eed51b6a86944d0b0d51062fa8376a74f0fac399844122825104462841d1bc94dbe014801708b203c40c98232a64758847a352eda1f625e293bc3fb26453b662278ed8a3a300a400f83bd24ed44c623d94cca10318b4a5550779f6616547df4fdb89b639aa7c8cffd05663a0a7bec0b1042d3c166338d929db30d8c1fd839a9d4f110494543c786c60fec23483c69d3b357c747d1510c8124be47a892f033e2442496c03b125937ae1cf82090731371e73a82ad1f3d27de43c89f3a1c650ba4efc49f0942277a248c21d0921279e6e088e0924f00ec49349df843e18424cfc94d021e267a4c3c9df0dee261a4ecd6231ec525768b782e8921311ac8e8437793b2127424d913112ba0ddc48485db0baa279a4ecc909093a126c7e684d71f8126c6315864c8d0f1a1cb0549ad860a3a3a4b2c30707852586183960e921324248988fce9213242426c849b1f69243e23a94b0921312747e148fda102137c27484e520ed23e626b84dd1d3923ae24e84a10b61232e2718ea6907f3ed47e184db1cd120f62ab8eb68f8718cc2328e948d134bb47d7457b846216ec0b3803b0ce219ac3318675093627dc49a89ed0c5a) (ReplayFast.packedGroup 6 0x2f4c319916710f2438c30a9469191e4f04378834724fe315a4ebc9d72ad22a12713c9d7150a4b3458080af025e33d489086191be233944eb8a8502a6042c0958e26a59b37c46729469191e117c4eb8a85025e33d4012883310c233c430a85d30c7a18cc9665499884e1c6419f54699be204bc6a349d79be233941a78355191e275c62b536f833e171c743524182560922123c4770252091a890cdf119ca49048908df119ca03c462b8347248304bc6f88d47191d21c623b921a825f21c44d8812f160252b465b924119e104be0978cf090e333c46f88ce514fa22fc42e87310c3e16ec315812f160252b42f38cb719e6481c884874502ca08dc9209566825f37c46728a7d118a20d42208567150a18ac4dc83f72b2225e41a7845b083a2f4c1aa8c8f21ca551462b8871025e32dc22c9066a59b55a45e94df1a59a33c49b78bd328ae33d431986150ba21cc46f8863d2b66315a966cb0126de2f4c96686130c5618b467a8ced19e218cc2e9916710f2438c20f8c571be333d49b78bd30c66459c43c90e3285e32dc43b90df0e62507c8dd841708de1bc44b6810b1be22a14add8c8f240b1c649024df188a603c41198df104614b36580936f17a64b3467a863328d22a1442c8d7519da315ca3cc6170bbe4672a34d36f17a62c049668cf50c66114c11b81652bc621dc43c887b21be438c3ee95bb191e177c9f28c1528e251a465b547188d6436aa34d42f19e14b363c992cd28d22c042048cf1196e1cd496a546988a651a4a108cf4a8d3077c31b9469150a159467385dd28db17d47ec5469a6de2f4c31995e310ee437cadd9161191d5106ac78878a87b171c31e53af823a001a9b7ccf113724aa467a936f10f2438ca178cb70c2a11b439887cf2baa4d8c29c8c5713b64d64676841b19e6071c63352a988a618ac9f592a9046d4dbe9b78cf0a73f18c48b3536fa6de2c042e98640a6df35946788cf326de16f4318887922cd4dbe8718cf108da26e4a178cb72666524c67690e50a72107c0638c5726b2371a99ac7350b0d4c463aa87510cf14c162e38d3ea553514c8e8930ca42f18ccadd516588da0a4a890c34f1509389eac68bd28ce30bd43384b3185ea4594338c339224219c418a49d785ea1c6423c833f027204cc954847905ea1c6419f813902664c1422c821d1c4e2f4c65b8b3113ae3874871921719d9275e41789d6a60b10ec21f8cb716f24aa69548c34a5af155c084527b8bb20fdcafe527788c249d61fb9590a4d31e4c237878c9c1f1c647075249a80e2f4a920c9b90f26339430f8737285e0fac45f88c510ba20d45fe8bd308f614e49b194cd036633cc884816502f22de4583925d18ae21541aa8a84a46b437c3214b3196624ab290dd0e5000e14e23f7c4610fde090a90cc3f708824382909c0af042d444621f83f722224ed2903c73307d657628fdc62102f251b28fcc7130e1e19e28ebc0ab014200aa8eac2b3248d037e18480dea3a3031c0258006a35743942118238898b019492344ad807a45548bb84c5095922be02d88aea2f735c48f193e6805f016c017962ea2cf185431e400da6820034535514d8882507c87d8ea68d5b1ab41589632a21b053490650e79cfe1d6a003c00721cd0e1e0038386a0e7001ca925067800e570280dc0072b553a5600395ce9c57001c9244e29800e567261ac007186938960038e2a9c33001c8864e05800e52626e7c0072621371e003921a9b5f001c90349db800e276a6cfc0071c49362e003939e9a9f001c8eb4c67800e47ea09ac00702691d5e003875697e7001c6cf499d800e2672583c0071a9d27ee00394d693db001c93449e7800e51a24efc0071b5d0c7e003831e939f001c8fc4679800e19e2015c0070055272e355805f058600cc4e5828f139e0f9404949cf8d064cd43da49cb80be1a0c16180330ffe20148bb87bb04d20fc4049499f829e48624cbc051267d26468d593ca931b263473384d71cc9263627284df1f65261e30f94788fa7055c0fd80450fa525fe8bd91a692e70c2c5f9495f98961bdc666495b8d1e1c024acc07305b649824a6c64b0be924d616b9616925f1aa4b1649278d0a010418394f2923b05141838e04922b05449974869828621a2488c04500e207ec05c48f5887e186ca61822a91e30fa487048eb82e6089a470c00706360c5c063916691bf0cdc18b422d800e11c417a83632206474c111843529ea00ac8a6951c81b7113406d822c916b10c4213839690d30b0418288de90ab001c076927a8ceb56d45834671800e1a6c6cf4337800e0cdc04a40039b9e000c8ea466b8cd639ac1598f948cd70b3415a8e608cc7186431f457b87fe4d7a24ec5951f850a0621f95f682cf04a4a67403b90ba2152003c167000e1e544934029a60a21e2012c43b07d211fa00fc2c31169005e23a878e800f007c00b8006803f059c30c89fa802f11bc012801f08a219c43358663002e121448e9127081a1b6414091b5122a03c442c86ff0631001e23780290076001c488403b804a007c338866301e22164118936f2c061bfc6f8400782ce27ec2378029000e23d42ef95e111d6042c01d87910eb2127201dc241007624ba014d407003f059c0128935003e4354003856f10d215ec4ef401f926a23c4003802511ae0bd4902846b043a11443358029003e19d4956843711c20cbc1b7894d18ce)))) (q (q (ReplayFast.packedGroup 6 0x1ebe22b90668e031a3c8854677807236c2332c2c30f8d17ee3478bf684bb1194899425b88ea362a059d3110f19025629c93af0f9d00762fd863c802b007404a80148047008c79b8325208d025622895bd0de2016412d825d08de10da00ac01d04b6095c04a95bd0632435c22c801501a2557c4984095812a007433280b313360d3c47640b384ae096c2508677126210e422a80151336117c1a586270e0254f4059890a8e830354919467387a63792332c01d0f5e1bc433986650e821bfa3d7c01d04b6095c18a801d08b2248c22a89a32a7e26fa3a0c0d101fa48cc49140b392c626e420280b28e0310fca8544a188b2128204ac25904b61c0200ec01d04b2096c04a870188f253ca33bc6730cca096c12b8315108a56f2338c039119246ca336c6252a99170e15482c120810df61ea836106f9122e31987af242d028e23c8436802b00544d140278b8634fa00ac0a3126210fc33880151356269430d8e2311862314430883529365204afb89a90c662684380893c802b009c00a8195014624c4245953f13c9122e33886650cee1d0457383eb0c3610fc88b89571012230c4a2845d10c226cca4d870113c1028e051893112164f7c4f440a3814619b4498894907fe122c1e9843f0cca19dc39c898b0c4e11fc41787e121c608a40b2898512f624141aa89d10ada23924c5c931014619b44a483d307fe5644245c45b299a122a4a4c3d30ce210fc4a4880908b61184a668944929310fc404953f08b61184a66893c8cdb0964336866504ae547c36c91b50165028e051898b131a118422e894921de26e24c6d59113d1262e1e983f50167258c336866504b2095ca8f40a3921624c44c580b32a5a028c22a89ae814724c44c5847d2ad2028a4c5c98b07ee242a4c5c43f121627c48708948930b097412b929e92df0ff4a34496b8732259eb1e839691cb5074472495b8c3e1cc42df95d892af18644a7c44107d64bb48a0493f8c32388c49bd14f2935247e18483071da5245eab3841d2a89244e1b0954491ef0c146d14809a7c211fa3f7c5cd0e9e1dca059c21f01651cee0d58fa68e0311cc12c825d039e45aa245c46108ba24fa19cc6330bbe0b9e30c863c857306740a5418d8b9a1fba0a5c5d92bf903fe2e99166816711ec89140a3938655bc4764095933626141a389c280470cac1938f1a803b11bc051809508a6113c00e87010ce2199433b873b002a095c011848b02a203fa04ac01d0e02096c12e843704ae0c1c6d9401d8166096c00e802704ba025420493f5089e23dc4b78437043e24dc0e98808812b02cc051866504b2005412d801d0cee09740c68437012a3e0439d814b0672259ca908def064a360a0c6c6650cee114c241873b2a42063415c894f081a256a0c6c015004e08140c642b984b2095cae640b3814619b433280b30572144436b42b984b2095c17340b3890a02cc12b825905720a9c33686650db102ce05187010cca19dc12b8439089e114c059891312ae189c39d950f222e245c24540b38cee54eca81866d0cca005412b80230ce21b5c24580b301fd122e18483071dd1028e380891f09160304229844f014625ac33282590cee095c39d8743129e0c1c811496b84b2095ca90950f060e3a141598ffe8147199400a80270cee095c05191f70e7625aca9083071f1525ae12b902312d63d5a245c91f091525ae183951c923f1c0412d825d123e10dc48f848504ae0964a77821d0cca005401386771b660c1c4a790db014647dca90873b12b754747a7491f8906113c12c867704ae247c15c950304ae09643388742923f120ca5f8962922f034446187ad04551d0e4c68f908e0301648918701054e19b4332825904ae1b648da470188a6113c332867704ae1c043a1891312ae253c39d8733122d1d0e229844f0cca0054013867712b6120c8fb87430e76247a4adc67304b2005412d867704ae008ca9d8f952a06256c07f814b1f523e0c7cb8fe506723c2c1ba832513151d0e229844f002a009c24191f70e86530c4b54917935a3e1a3a1c6650cee1cec12b87428e03114c2278259002a009c12b945f12d6253c48b82e5014647dc38088f6a8bf114c227866504b20054013867704ae517c172848323ee1cec48f94c3a98648ca48fc2570e86247a380c6730cca05c43808f4aa8bf114c22784391226255c313945f0fd223143998780a8bf189c339866504ae08ac38094d68147096412b80a29f2b19cc4ad867704ae3b7c7d48f8329ae540c4b583751fc93e0600a801d0046087407f8094931b0afc1548e90907f263441f4f779eee517c7ca82ad1f01542e1ea950aaadf0d544c2550ba3d6542aab6c5530b6d559ea1790fb00491fbe31a819f0fdd54963b08fb08ce31ccc33855218e6625aaa8ec96b11ee05c448b550f8e66255aa79c7190675530ea61825729af0c241828f82a98719cc3328700a96f065410646718e6226921b5c47105ea0cfc10e8459086e0da41b5867101ce03dc01554698522461a9e6d60514bd2fce19f8bf306714b3694a88d69d3323e474c42e785ce0ae44a751218032003c08050f583560f6c3a7846521e93e9e2df93cc9b1f363c12145dd8c66186c2ee95fa9c4f189406a954c9be3187c41249d79f5e3e943b18fa6825f51a46478df119ca04bc1a58c14825f37c4672812f19ea44847138cb729262c0467885d313ae) (q (ReplayFast.packedGroup 6 0x3f7c1608f51007a01ec190832b1fda03747f3868722ee223408c8e73028a029a08cc02f1fbe47847d780df1f964b4c14740df8d5258b426e835a814f00bc7ef80031f120b047a8803d0d0e1fe43dd809d1f3a22bc0538a8709d23da47e58d731fad03760018f89013a3e740178fdf1ea200f403d832b1fda1b1419082c10d061a641c48ee5028603146c283050ce21fe429387bb096e003c02482a122de39cc17680a707723da203dc07b1ce6051406e8fe7071221a477240dd85821a1c18388a280f721a47728049013a3e7416083891fce1a1c18387f7101a0d7409f84b92c1a1a7430440039ea21a84001803700623b9473985050971000e3508055005e3f7c6e480031ce601ec16980731ad64cf47e586c500ce3fb406e84d5257e37644248ee5113e226c6b78fe681bb45e42b0960880f7000c73986a1005e3f7c7ce8d710ffe1f04282895322f212e47f385271dca050c06280de80071a8402a802f1fbe3d440a282cd00f607b40f08faf1ed2000c7ce8d71100a1eec52c95ee80070ee416893a100fa0a741518fcb06421a94270800280f70b346e4917b1f3a4e6c03d8fcb277a13bc168808d937e3f5a03dd39b09aa0b349f387b3236e016c95f402f9ea201ec788808d1f9600bc7ce809d09e23e22017d1c91ce60514018805b0b9613c40278f891dca0afc18280c5005e04641908c3705b23ebc3278d910fea4f9a017c0c500621f243e587c122ee1edc06e826302e200ba046c07b1e223d449c985031dca00dc2b48f9d0f7e35a48bc8e731f121c0c0468fd68f7f15a47ce93931dca03140a185030d26149c29f8fe701be1efc3e2889d0ff235bc7f693a9054e0b541338f888ad34e4c77280c50286140c34986b7013a3e242b491791fce149c18480df2be21efc153889d275235bc7f6407b9ea2203c03b806f00f601e47b48e731f963e7404e8f8900620acc43f8a5c901f203c7c4889514bb586c7eb491fac2e3eba44ac80f1f1213c444a8fca89e313c49cd4895901e3e2444a8e731b924e447ce82b31ea207bc018805f09be495a44ac50b2735203e7a8809d1f3a4e4c2aa85031dca3f2c3818fd7011a39cc16d8049133d0236182803d057e051c0f780611b5a02347f887b522ee36446a08fae8e070c1401e92711ce60afc0a38061101e0b647d7864f1afd1b8e08b8fe68c9f07cc0f68fd710463d42304c28f1f5d0d6e7eb9237051f1dac7f8417d83f63d4204ec28f1ce605f47e5809d1f7e47247ef86830552154c4a98fed1fce0c9c183891f1e2235c43ff8801112a45dc40692850d0e09941ad8623007a4e9a297c5591f95027604e891f1e210276020817d1f960a3c73980750552097c142832500ca14bc77280430c1204fc27c85531fda1ac492387ff100245dc44f868707863f9c18085470dc63f7c327809d1fad1b8e34786e30e051826020828f1ce614bc772804300ca05f47e582a90aa605447f686b1248e1ffc8bb868707863f9c18085470206030c52e452f80ca05f47e582a90a5e4fa2147c28f1f7e00cc0be8fcb0c12199a4f4d11507410a3e02f817d1f960aa41478fdf0d5627a49238d711fda156478849e980661ffc8749177162a361434384d51dca0e247f3491f82fa22f62aa8fca8ccf15547884609864a05f47e582a90cce1a1c7f388bd0c123f7a45ec2a90d56139c45e90e9162918260be86091f95199e02f852f8fe643a492383a0851f05f47e585551e220aa49c98ee5051e0e862a98fec851f1ac49b6417d855201b4598828f074239cc26d8fbf27263b9418281470a5e05f47f643a1851e135459886b700da0aa448f8fbf00821a3426b8fd713d20e847d78b790ffe45dc9b4868707864dfc7728fe706023fc42a3866727052de69238d811fda155c788491f851e13549728b308d13155c7f6428f9662097c5bc8e730a220a3c7df895327263f9c18c891f18c90a3e5988b791ce614444f484bd05521a241478faf05c607fc05f4b7980662de477281471a912de60198b3105524e4c7df868d26021fcc41c8687236635f47f383010a4e197a598cfdf16f22cc49a28d8496f33f7c35b82a904be0a1426a84e109b213747398fbf1fae27a459880490c9e361403787f31e2243a46c04b319fbe3b9459884d509b24cc47df4b158d062c52598c6830d6e0aa49808b1591161b424f8d2451fe127a635b82a902a2053c7728f11060a00e46c095f12c1e1ffc2938fbf22ee35a44408fde851f0a3c7a88799269e1fcc7eb91b723e2163493e428f8d6e01b43e987ff108e0a3cb0a91f08d133f2c154868905c60e847eb89e58b6e588c60f46899ed20aa434449e18aaa0cf24e8d1e31291270e3b78fd6937f1dbc7d749b98c4205e42c349b38c321ccc4569140871b0e349b049af806a139495549ad89ca4f524d5c013001e07624d4c04726e12696a178b2c934708844f3843493431cc496a499ba3122cc24c6c43f105a20bc86f87e10c860794114481f8876207a4c5cd4d288d1cee232873a91e310ec47848eb8c4223aa06dc62501b526160bc94b092f700fcb1b48f989be23e24b1c2cf2749256602f92b29293017c8ea4945808a2c5249dc469127524f6289895892630b5cb18492383fa336a485c68d2bd90de61bc95f491db04bc5bc451f8df6147a40fc3d5103d23966fc92c8919311e49c04845850a30423e3cd8d1d65) (ReplayFast.packedGroup 6 0x51415f8f110aaa3f2c26d8061003e128c7d78d411fe1013602a805d1ce637240a381451dca3c440268079267d023e161879880ab029c02e8e7300063efc01e8f51007e037c788805b00aa210c3de93e7011e0afc26d84e51f123f2c32b8fd680ab037c053805d1ce600f47a886bf00063efc1338fe7119e015426a850d1f5e085c33282c913fe3e2446c815284cf017473980df1e22016c053803d1ea21afc0018fbf1b921a149e58fd70a1a48bc7f8897b1aee36b429684db1f123b947e5804d01024cfa06fc0a700ba39cc0018fbf007a3d4401f85551f96136c030808f0f6a45546bb8ff10d2234f2053c05d1ce600f47a881ed03c23ebc8c78f6880bb00f47a886bf1b924d547c4805d1dca029c7888511119e3f9c18580031f7e14b401f89930f8a1fe491783791fe1029e02e8ee500063efc6e493551f121a3435f803d1ea248ac7f68511119e3f9c29692a311322104917897b1fe1017603985111c2100f601e86bf00063efc02e8e73014e143427b8fd71f96588c030918f1f5e0b244d68ff10d221b62053c0a70dba3f5a053c05d1ce6000c7df803d0b1a359c7e584db0d7e233c7f382591b92588c8c7807d22a63ebc4cb828f059207cc7c48f1104fa029a02ec03d0b1a24f428891c11fae4a4cb11403d807a4e247c4805d1ce61444498405d80063efc020918f1ed2017402a88430f7a1b747eb84e503d20afc049405580063efc36e8d411fae35e47f8403d81be3c4402a803d1ce63ebc35f88cf1fce0a3c61b8fcb0592099a147c6bf119e3f9c7d780031f7e3724164828f1f9602046b39295132e15342388f89058a13947eb92271a8648bc2cf935f084a10c41b48ff127c60dd4772831d12e50b164678fe700b6000c48e8fbe851f1afc4678fe704cf000c7df84db006a22bc3da87b322ee46dc4b292731f124f5c7f640df80aa00f47398faf0d7e000c7df8dc900f248ac4cb8fed05923e242aa88cf1f963f9c26d80610d5e25948dc84c680ab015427b8fca80ab00f4739806109aa3ebc0018fbf0a1a3f5c2618847109a45543de8d7912d23fc49dc8f88807b0964039804512ee0c8401e929302ae251426a84ff005604fc08f8fcb01863c440339289098500f603989770d7e4b04238935f07961444022825900e61afc9608369005610c44bb84711b924ba44f6812080070154739803d1fbe000c9388f9c8007037c001803d1fbe208c7eb80551ce6142c13392932c4616dc7b4809d1f124e247d782b11089099e01e8fdf00aa39cc08bc2e1054500f602a8e730a0a00f206fc0551ce64724279803d1fbd015602a8fdf01be3e24281939a81bf000c02a8fdf0d26014c06f938b1f95037e15f800300aa3f7c4118fd709be018425e803301be3da4b1181e92539037e04e8f9d000601547ef88231fae463c7d780df1fe2140c9c740df8d1600cc4b4837505864f0a02ac003007a01543078ff10a02037202ac03d09aa000c28085410a7e3f5c7728fe700aa3e24163827d03be07a41478f6880ab015406f8f9c80ab00f426a80030d560aec02a81170f6a1ecc8bb91b7058a140427685410a7e3f5c7e58ee51fce4ae41338f6912463e22162d3b30545045e08b82a3813a3e22147c15700a6150429e90f72345045e01e84d512b23b942a093b280ab00f426a8faf0d9a021400181171dca0a3c01e84d500aa3f2c0308da501be3e22147cf9d05d6272c7c493b9051d04667b491d11e21045e08c8fae81bf000c350811701be3eba08cc0030a82183c14740df81be270a08bc2d1270d037e280803c814f47447724055807a13bc7eb80030ede1da47d7942d1fe100f6001938f1fe21dac01e8faf00aa000c9c78ff10cfe014c05380df013a3e7416b8e730066465ca3185271fce1a1c18387f722ee225c44686f90caa1b4206fc0a700f6000c6e482d7022e39ca053c0031b92029c739809d1f3a037c08bc4e909c23f5c7e58d670b3e27f48cb40df80aa000c9c78ff10e62307206ec7691fad029e001893100f702747ce405580060a9c02a8faf00f63e2416382af1ce624c47ce407b8d424e1a02ac2c5007b4e6c7c4402f854e0b2c48f4003807a3e243508003239600bc7ef80031fae00f47c4807b091a0152046d06f1f3901ee0468fde80ab1da47f8400380063c4445e8e73005e3f7c270807b1f3a017c1668f51006200f47c480031e2201547f680a71fce36a406f880a814f1a8429f92b080ab1aac02f8055064e44549bc867d1dca3f9c2a48313221901ee0178fdf059a3d44018803d1f1201ec7f3867d014e3fb435380dd1f96138440580610da2037e0a3888f1dca1eec9e792bd1fad03760018666814f01ec7f3802f1fbe00f47c480031e223d4491582d11f5e14bc16684e10d52236cb09407b805e3f7c01e8f8900aa2b5c7eb87690ede3fc47d782d1071900f60018f11005e3f7c7a8803d00f603747f380a7111a45dc6c281171dc9029e7398fdf0582029a06ece731fbe0b0401e868722ee2234053c8bd09c224ba03dc09d1f3a3f7c1608683009201ec3fb9177112e22344a98fe7060e029c7e586a901be58b47d784d505ae267a053cfe7009215642798fed250a149c25a407b8582361444086871dca0c047f385492461000e03d80030a0a39ca001c07b09aa000c7c4802f1fbe016c0a28da5014e1b8c772407b80063e2404e8f9d005e))) (q (ReplayFast.packedGroup 6 0xc7a03dc0150cf100ae00a802a80d301a4932406788ae03ca02fc42f0f1d01762e8896c80ab18643d4942e807b4774711402f83d6079c734401f80c603143cf4003803e3f7c0018fbf005e13647e584e31fae3fd4325855312421e52017c0031f7e01547398035007a007c7ef802f1116223c8db87bb115e3c442ab85551fda3f2c3538d9c805f00f400f8fdf00063efc95a8fed0aae007c7ef805d1fae00bc27a8fcb0d52000c7df80551ce600d401e931b1e21017601e801f1fbe000c7df92b51fda007c0018055005e16ec2a9851480ab00bc00f8fdf00aa1aa427c8fca80ab00f40018fbf003e3f7c34086d100063efc00f8fdf0d0222348aa888b236e00f4017850f09f23f5c7e587691b0e4ae47f88f511ed207ec3e9815722e63e2201ec01f1fbe0b3416082cb1ce63e247d7848d1fe2007c7ef802f0a1e0372017c05d1f96017c0018fbf003e3f7c340802f1ce6019c7f8803d22aa01ec7f384ab1dca0234368888f0f760152046c01f1fbe0a9c16782c71f5e53dc7c44055806a015203dc0671fe2007c7ef80031f7e00bc7398035007a45544de85270519019e00f8fdf005e39cc0018fbf007a45546bc876b1aee3f5c7d78ff51ea2192c10485f480bf007c7ef86a70741017600f8fdf0d52000c7df802f1ce600d401e9155137a149c16683b31fae3fd432593d10add00f644688470f6a000c7df802f1ce600d400f8fdf059a4ad44578fed1e2215647e583b300c21aa47eb84c7226a16340ef85f30c963fd2017c0031f7e007c7ef803d1f3a017c7e586a9005e017403d808d108e223495a8fed24563fd4788864b00ce4dac263408d80063efc02e803d1f3a01cc03d92611ea200bc00f8fdf0d0245548bb8d771fe202347d7820b091a2b342568f88811b01cc00f8fdf1b92469c7c480470d3e565c99e407b80ba00f47ce805f1f9600bc03d8201129a3fd203dc01f1fbe1aa40018fbf05a63e244938fe705ae3ebc039876b1fe23fd434b807b111a4ad47f6864b0d8a267489f87870f2a1c8496d837280f745548bb8d7d0786149c180870680bb007c7ef803d1f3a3f5c02e82d7137d01767eb805d005e007c7ef805f13ca4d5c4df402f803e3f7c01782c11f1100be153805f007a3e74039801f1fbe000c02382cb005e3ebc7eb848d26ae24c4b1196210b6e344202fc03d1f3a01cc00f8fdf00be01ec160802f008e3e2203dc03d1f3a359c02f85a5011a4a5461b807b1f12011cb0489a928de15ec13d407b80be00f47ce8073011a49847a88c37252a359c2d2807b1dca010c49a8faf26be301a046c03d1f3a0b4c7c4807b1dca0b5c7d7805f00e6007c7ef80031f7e154c0a88fed25324ad44bf8f5080f7007c7ef8d890741017e7eb805f007a3e7416b8faf003e1dbc7ef405f9fae017401e8f9d1ace1634039825900063efc00f8fdf0d02372494a8c37074611c405e80bb038615ec0968f690b6a3c44031857722e200ac7a889ed0e21017600f8fdf00063efc0218045008e3b947a88f890afa23da026c369294900f600f8fdf056a00f47e5804d256e3c42026c01f1fbe000c7df8681007a3f2c6ee8688807b013401e8f10809b000c7df801f1fbe1a0403289e8807b01d404e8f89008e007c7ef86ab00063efc34085591fda445495a832700d222344458f6922aa43a414583a309fa3f5c0a78d8702fa02e200fc03d1ce64be401e8e73003e045c7ce403d803e3e740018fbf007a3ebc02684db09ca3f2c7eb809d1f121a5427d404d803e3e74159803d1f5e000c7df801f1f3a01740468f51011e3e2416f804d00be2644342807a811f017c34682ad1321023601e8faf003e3e749c482a280f74c2c7f3404d803e3e741598fed00ba00f47d7801f1f3a017c0268f8927123d444e892bc80bb007c7ce82a300ba3da401e8faf003e3e7402f80031f7e00d49c482df1ea2078415980930f6a1ecc8aa90e91aee25247f88fed29ee4c2c772883b1fcd017601e8faf003e3e7402e804d1f121a5416f8949237e3fb202ecfd7244e3f2c00f923f1f3900f600f8f9d00be000c7df8035056e017401e88050f76212c4ba80931fae079c7b4922700f501760018fbf006a007c7ce84db09ca3f2c7eb92270aaa3da46d58f10807b007c7ce805f056e023401e8fcb0aa60172046c03d1f96007c7ce855912923fb201ec04d1f12095c00f8f9d056e017c0018fbf006a22246bd92631ed20c841d1808d109a1ef401e809301223d440ef813f00a2055c0478c6727dd023e0a28f10811b007c046407ba0de3f2a02ecf9d1fda234c9bd404d80f6007e0018fbf0d7e007c15382db05aa0b647398f891f5e00d402684d509b613947e58fd7244e15547b48f1103ce4f9c3da917726fe4e0c7f8404d809a3d440018fbf003e0b547c4868d05b639cc16c8faf054e096402e8fcb00c219dc77280a70f6a45dc04740a780063efc01a88af2c560462047c0031f7e007c16a8f890d1a0b6c739805d1f96018433b8ee5006a0b647d782a72c3a0f0c7f3830129c901760018fbf003e0b6c739803505b23ebc16a8f89054e01743da91772c3a0f0c9bf8fe7060227c202ec0031f7e007c16d8e73006a0a9c02ac8af0ccd01360018fbf003e0b6c739803505b23ebc16a8f89054e07b404787f90f764f9c78888bd007b136cb09401f809a3e2402a805d1ce6000c7df803d1ea2) (q (ReplayFast.packedGroup 6 0x1a7e9ac9493018e05f234cd35921f2524c0c3860501ce05f429c842b02c6079a344c469080208c2342c175266919fe22a826d06c625aa33cc4511cfe0fec05382791c5d19c61fb801c8ca7507c8a794808c9f20b443b88b908fe180e173876d1c4514ce3c991608a17189c3ef88b911d23782277d425144d128eadf8338812b0afc6f64005800a180c33f84ee800b180c277800508f6025224cc43f2515125e23a87590c3900164a586030c66001430d821909463b32249c0af04250a0e34e84b2812b533404a403b88c25642002c03b000a27e207cc0a90dda027c0154005800a13bc2e8892a81d303a407c802a82f713442d9400589de001404ac5df0ce1002e23d8094800b13bc32786790932524c06884970cf213bc24c81870a66524c327852703be186410e800527660a0c4e0850b250500161b884ef0926002c00286531e863ef40bd87a50ff21d7c3b68fc1083e000c7d0897d04d61e1425b8f7a8a6713bc33c849929260344327872b092e388c91689c0892f186424984971182215c29944998e12186424c8497134e19fc8a087332262230c6e289470c66209a33cc5d109dd193e33f91310c9e18cc2e889468c9f44c40ef86190932125c2e889d30c9e269c4a38679228119fe2e285d113c519f61ea82aa8cf3086ca304677830e0d94a4982bf0382026410746718ba2241a333d4270c7913be30189eb09de216c332c8790c8119569ac80dc8c4311ec3ac92a08c3b1e543c64603807627e22cbc577038e060c97541bf888257da0dac1b5037e0afa2c4c123023a00aa2bdc46d0231152609194ca89f7186427cc937228113b60cc924e89730a1c1d8449582ea12e201dc6670076158c301849528ae17c224ac93309f613e44e092690e8a1524495862708de0864276949f134e158c4e4803b13c6126424a87090b921ccc2bd89470c6a165a2bdc03b13c6158c4e485c9092a19548779099136a494c1ed905289db15244958627233200ec4f1890709da251c2b6c5572619152601d84eb8ac61e4ca2b85f1136100ee338803b280e13aa01dc03b128e180c2f389070ce2125493487932342169c2d189b5033a3d8201dc03b09f7180c2dd854889d700ec2b6862509d6180c2f385bb0926126447384fb119915b601d84eb0c06179c2dd8493093215b4473857b119915b601d86030ada274c31084930b7612642f384fb120500ee27585890076159c468403b89d619c430185bb0926126424b862b22924bc406881650ace239c30e8533007616122c4c4eb0b1219942b388e28ccb19c4275885911dd162627589290ada2342275c6030bce16ec33b858909d6274c33c890289d7162433886030bce16ec24984970cca241c275884f10a619f4495914901a2188c299467d8926125c06a86250a65199630185bb0c3a199442f84ee8ccb162433886030bce16ec249849710a2215c275853301a203548a488f28b1319dc33886030bce16ec2b18493092e271c48089c90c3a1624277892510be19948a4467793d6180c2dd85490cee180c2f385bb0ac623cc492867989d6213c42d84ef8926126427746778ce218a4978816521aa180c2f385bb0926126430f858510be217442888bf0cee13ac48646778ac6508c4b8467189f2180c2f388ff138216ec27c85631376124c24c861f0e62160c42f885109d6159c46e46038c06199e27c89c48c07124c2b186030a4e199c3c98fd91f82464425a8fe1009213a473a46678ac62732332c85701a214ca25cc7350971195e41795f68cab1f3c2ac95a28c9f4ccc48346038abe277227cc9eb0ac6180c27c460fa32e4edcaef42d388b21f9c073823701ee0b4a304cfb5267239a2301c5d51399165e251859689d7124c24a84ea89f313e44f542cf8c5611643f380e7046e03dc23d82ce8b971cd48fd45a586c60ffc6cd459f87c256422ccc6050b6516263138493093213ea2bdc62109f515a63f0938c89f71cc427d8d568a93189c2498499283a1cc48e7453f87ee2ff2276c21b0932125c31a85cd104a219c276452f8c0650e2285c73113d513fe3c1922289fb1d642db44fba8321f8a27cc49309321cc430f91cf14f913c63c9864c89df1cc430f858289db126424a819f0b31131e22791ec897316242fc858a896f0c341c044ad87d6245a255c9a51649128e24b84991049123623892d88743174ca178987118617f443080fe871b0f841f283db15d90aae2208de72505025e15580968713012428592e2870f07b429c437986e21ccc3848fac86e7114c8b2436b9aae174c747436988b208e21a1c42b06850d76094833c86b70d6c1ae8aad02f22c2a1aec17102ea2e121adcb6515de05cc66243218dce1ba218fc151008601bc8fe808f12290a2619280650511005600a89a2816700540594095802a025218ec01523a10c2e00a91d6860b00548fc42d5802a4c42169c01510e10b3e00a921a859700541b542c5802a4aa2116c01504590b0e00a88e0857f005442a4007802a001a15bc015070d0a8e00a9072851f00543d7427d802a3a5213dc015238d099e00a8e2884b700547124259802a386212bc0150d8d07b600a8e0483cf00546e7417d802a371a0abc0151b5d04d600a89da823300546cf4117802a096a06fc0151a9d037600a8c66817b005409a40a7802a1d5a04ec01513f5024600a89e6811f0054583408d802a) (ReplayFast.packedGroup 6 0x11743208883106a564a340c68121aa24be31b892b8f2a24a644a8fd88d030dc431b83010f2a46847d88fd9082a17d491c850f0a1a14041368fcd1cea3f847e08f8b0d523674019868126a5249e1fb83eb15d524961a78c7e923f48ac47b491d871a2be41f88cb0922f1ccc3988cbc9227174454043dd87ba281a44cca37145e2264516490d951650bc53849078ba22a2c4ab8a7492071c2448148d188b2061c1b288d09207477485d49018cba1aec25d851491ff17442ef8a0c91ef0d8c1e848f58dfa1bec03d48dd91ba00aa479d51b152614522c3c7310b0d23be2e88ca891b7039c46d48e78a1a0ba2471d185008a14521d0c175074123862e7864091bb273c96f48db81ee0272303c607019d1ca62ba872891b329042d948d38876536a445c1c11115234611d872181ce1c821b4c4590c0a15dc1b4823701ee064a466c0752aa122f62169363139d22be2e88bd8914717a4926489b8e6e2f8a44cc3d50e6e0aaa44bd44f2952248244ac5e90add222e0db802a911306dc0bf8210910b273c21b47c5862a0c6434793f88b2f0f6448941578b2e4d640ab80dd039a02744e787c48cab165c32a465b8f4e196a43fc01b001e064a363c6c71639219e9879459163517562ea87350eed208e411888a8f471e8c4024723a61e582a390c0f700551c462e88c6c8d0b176434246a182ea07d20afc72302be15e21f6c08707da07da275c21f07fa09b41b18e7f116a4abc97082f7030600aa12bce0929c6095a0d1ca9f09d6068c35087210e221f2e20687578f260302390c88518e91a860d188fb0d42068c275824d1a162fb4390855f1722118454f82f51a420354713923307d61bc4707917d19ad1c8631594ad08b2435411b8cd710ce05949d346a190fe2a7a2bdc36107b6516a0d1c4eb153e22242bd86a108d6068c6398353185a10341188721171d068e4448a9f09d615ec350846b0e22103411881a28e2330bc1a98c748d431c44656457b9a5615ec44484eb0d420934a4884510ead1a862bd888909d62a7c44b87cb0d42225244bc869112b32b41a68c2e8af715ec695488f88a222522bdc4eb111215ac2bd892d08a2223c44ad4a310970bd4425488f953e43544338bed0c6618fc43b90df2b7632b2446c6270f5d0efe1df872529c1198e319866291132a7c6a3887e82d711dc42a816a910b0d54685487f995a0d3c685487da42e437c43b8633144d21c6024821690df241463a486988a244a2433c61f0c46346a42fc7330e62333a07cc0f929b91fae22f87ea823311ec08c885588b25452074c0e92295068e27581df153e09340d181a78c662fb20d1c61917da18fc5c88879089a53143f090e30efa194c8a0898126821cac62381651db2314c23287c30346069c00695f890a718cc41348518a3a4ab4427d48d0c211d5e30c8757225e21e431f86410c662fa23abc619165e400c3ab484b8e32232446b48258f462092422c619288218fa420c7e121b91a8630c88410c66224c31f887921c647ac13686a09083210443c8be90c81210687191eb222e09b45e3483ba3b25322413c44b0ca51f4e0c382108f972d744498b2e8ad7061407b960289d72c742b584eb0f962a7a2b5c3c50abe13ac41387d3153e20ec6908b9117da188c06a84610ad520ee23c82f5043a116421b8719255a1c94707913b065e5382413c24d0fa50b4e31582d28f2f1e5c3f9401f814e343a002c005003d0036002800c8f2f00143cb4825800a21ba32dc0050cb5208e00288848f4700143d1479b800a1e6a3e9c7d309d51f26230845f177113ae58e84eb0f922e422ebd3df1a3513ae2eb84eb0789175e1e2855f078a158c67c8cff1a06175c252880b101f4edc8cb925c90173f04403c64b1f69031e22b80c68feb189c6ca47eb88ba322a3e5c35518e90f163e583c51a8e1f4e54f834f19591f2e1e28d0a817b02f4a7347c58a4a4e520ecd1d3220607621e2c3c516362a7c69285ef0bb21cc46fa87038e123f521e2c3c5049a1c0a1e2c703163a186454f87c50f9e493c98785ef0c8221e487187cb0d42155c6f98fd3078a0c9c7c947cb8c8221f43e687cf021611b49b1924f026a15bc26a81310aae155412c8df31fa63f0cb0183c50d5e13040688f93109a052440389488f8b1f145c847c9a7be349a3e2c36b1a4d1f062038db68f7f3834873470799ae52545c84703953e1c0c3838d09069e351c65547078e06351c38347b78ca6340a383c7bf153e1edc3e08441069e18cc38347c18c321b8c64a47bf953e2f6c1a78bb88f6f2c141a78ae48f5f23d40a1958c8f53174c65247038e0634aa390cdf52a0e3352381c7210e062fb23d2c10b24091c0e58e8a9f0c321e94319849f19e61a2438147a58c661e9422886190c7e21e4871912f22822dac55893f5093e2dd23d2cb1d0c3218cc3d28b4d0c7e21dc43c90df0fc2467c6ca8c5327ea311a3d2cb910d8e531a3cfc5df298d1d5e8a08b6a8e432fb46568893153d1c461a48c748e0f194c65247038c32114c617930f19e6021c31e83f910f221ec87187dd228207dc9f28cd7033205941fd83630df355f405b46e98522243c0858dcc8dcf1fac90b46e3821e119c2ef896c8d8f174c69346a58c32509c19c46a1a2823202239d49d053a01f49774387816e485449d416b82d614e40d980bc818f18ac9f58237009611cc1c380c721c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x579a4c0d15f241216da4bfd121265d0a768af949d289e0a74a54928c9297190443b90df0d3a18cc8cf8c790742322234ec69d176d242e75d81451e610ac61588e9291df3e4c7e192b71e0d2346602848b17392256a9195a503251a6e18d869b06291ebeaab84368f0300ac39080ce8d3b2eb41d08ab68a0f15d4aab922100f50c2ea43878084cb0d840b88de2837b23bc7f0406b924e09940358a8b04ca0c2c4868a1e80d70994185806b037a25d4320887721be141c90b8b55121a324a280cc99242e2f720dec55d146504ce2e88d0680d74714099837106160c044b484d509963f340de8fd90a1e14040358e751f82211c8bb890b1f1609dc0a381451dce47f478941bda38a1864132957f037a252a283cb29121a2f6207fc0ff22a2355a1eec783148109968e291610c6e471434e85bb06161ebcad691a112a61f1c132810b298228dc2cf8a2e84cb099428e91c51b961a7409983dd0b42168c3a887550c224d2c18288f50a8a380a1eed1c50d3a099431b8dcb02660f7428e84550c3a1e2c215842d0e26141c6f590d711ea150c8d4450786ca09e413b830511a215d426881c10b710f7631b855d0be9099634e8637112a04cc3d7869d0c6e47144b484d524723f34035884722ee09948d083dc84cb0dc418082a704da3e2c13283c30d063f042838fe08f8f117422f8a608d3b47147ec87af07e7174454e43dd882a3ec41f983dd148512ce259869d0f8d24763c1891c92630d3c1ab8c048f5f1ebc493c6371a8d1ebe4ba89310c361ebc21f813308aa249c1a78bb72bee0d5c5d78b9506c60ff41368d93072e1cac0b290d10fc61f8442e88791b4e25f62fe9480924f25d4498861b0f5e249c417497791ea380a4bac63712a71f3c3ca92d6927b1af42db4931861618dc6a38928925f1744596921716b5098e1b88301249e169c04e8fc304ee4c047bf87f304c524ae599921716c124a61a78b60923b147c16a490da83a174451f49078c3618545be48ef89b23f3246ec3db0ee5226634a86d690070d3c65446818c6e2372332c1910d963d4a304cbbf17b20e8455e45d397be174c55f453d89b21384304424180924a6a099c899026609042f491c5037a3f64483958a837b06f442644c38c6618f2120c13315220c2cad686810cc904ce44c81330bd2090428e91c51b961c247f9891710063fd42d085a30c223f342a285430a7a130c7e08fb111de136c26c8e751fc21b7c170831891df468465948038e123fcc2f488ef1f9a5494101820904163dac7a98e75286213840458fe110061b7c16c8f9e91df1c247f98dcb0a3a4e5ca9284c38a8a130c77346b38d6623bc26c8fda91df3f142738e668d673ecc7db84e11cc9130e105954e8483226409985bb125d04ce44c830b0b1a47140998709048216cc2bb8fd91f9a3fcc48b86b3098624f2359c6b3238a1c241858ff3122e09047ec81330b6615dc2db8899121a0654477820f013e1b7c4a9490d8aea24343aa88f484831acc8e284cb09a23f64519891d048223be7ec88d101be23ba120c51d04421514120491d81f60902489c1431e25243607d87bd2495090677381430aaa3c4a099c6b3238a186444c81c3036e07040de8fd90e123fcc48b82411116234409988ee84831c247f98fd901f63b9c2ae81990bb632e47d881ff03fa39d47a981410afe09045ef4221844250ea3dec04900a6083a359d1c5234247144b484cb11320c2c2c687bd277e15dc7ec8fcd0986103c359484d821211eca7f47bd899618642c681b7037a3f647e684c322c224f44a544c389aa077c15380b51cea0184261884d0f7a024c95e802d032a3d4a359c215042202ac0ca44fd838613f2260cb3327be2faa035c58d0982130c359806b126123762fa819115221b2c7a348d191ba03ac01548998c6e2472365c6cb144628340b88a7486170c2c23a87590c6e1872051c2f501451e2623094d88d03438c48691dd25050c2e49491310d0224ac2f484cb0616061c30c8789277e181446880a10426102c1e986370f2a351c9f980830216155c3c7845b12c628dcac88a308f131a0449491310c3206644ba958b0f86244a185c6811256087422c8929226217a44bb93bf0aee132c2db94e90aba18642ba860b0c0a135431b83010f2a351c44c86330c7e21e4871890d2b1a042ca788789060a10dc33d82f7061625ec04194a9054e09c4483909d1d76380480b497b88b21c844e78185047525de49491310d0225d430c8907113124ae31b892921aa1a04548892a92eb24a489886810c6e066430c8d4712ea28dc5188a2f0e620f8415549759d0e11842338a62913322645184973aaf228224b8c3f72aed24763ca891c92d718dc86a856e92d318dc2b749638c6629224acd197276e08ca49ac34f15d124768d08935071b0e3448e46818d0218dc49491311a8e18644a588ef869e23ba4a9c7691fc125361a78bbc929722bc319863f10ee437c90b89478ba2324a49ec3570ba230aa494c6810ba2177c58c4927a1c60d3c49b46a9a2822efa340c6370d021e5486a863712511a063548680871b0e3449346a98c6e1e547ec85f509aa1e542c692390a1a14042878fcd1fc23f0473a86a9098221343de876512c624c600185a71ed51a064988680926f29f45db49318c6e1e548d08930926b468463746818d021c2431b891712671e547f94931825e) (ReplayFast.packedGroup 6 0x41744b4843705d21b549fb8ad0878301ac2368539038e22f421882f9080e18dc82e83c1015b02b42b743c184de01ac23682e9268625a436a82d507811ff616682b320811a9e75d81471ddd0ca66c286a7064e0ca23d7cf93055e3dfa3bac88b2a4d1d468d2920f0629132635b84c88cab11bc05945478c66485c8cf8c86809f013c165c77b00d50a568d0829c83a70bd489b8ceb052a26c406f404f809e0b2c035854b03a50b2e035804f111e074a14dc90905360b2a27fc0590ffa098e378905683a701ac02780eb88d60bd4228952b240a4ab48b487191096042c09c87510eaa235c96d947105a236d437888f500b210dc3d7916d0c3225a49df85bb0c8221e487180eb12c6105c3bf40eba28246ec3988bc4809f074c035845104c64ca414e8d65009e548cad28557021603ac26585e908de248489394e909fe151ca93860d0f5e477c47996290c321c243a185d10caa122c4b18465191119562e887331789151e0e092cb1a7210da27fcd650a89013e07582630bd201ac22884ff07ba15746b2846f090a449c0ff81fd2c4e08dc02787092c4226b21c0c38106290a86a9891b484c7074c150855704c64a04a4e42638542155c940806b08a2098c9ec42b59f263f0c91e8fd284c7074c209806b09020f4c15085510aae03ac2ae863712421d1413189f90a8e14e44f486550c823e4c43d82b50ee919562ef891c8a8f4fbc32a892e84c70a842ab806b124203ac26584d503a627b44e38539026200b42d38ad30bbe098c7c942a181d6157426581d300d6114423784850a8e0a7496293f507724a042dc91e10e260da471891210541151e035845103a603ac2ae89eb261a27e44b593f50eb2488c1b481910e12013c4d68547134925ae4fc855d12d60f724fcc50f0a1a19aa4b5c19925ee19ac36e962713d225acaca49f18eb224ea4f6c1d30a8927ae986854489ff132c30284ff269927a61a68c9e935b1864654848b17d525560e189c8923b1744aca848b15c51ace552941d159d151630c88d081f710c40b189ce809f4ecc027930323fd03ae07d85570aaa01ac0e989eb0c6e4a0449086df0ade0a743a88755123a435433588f50c32151407589e906321acc13c8a928a8b35944d64543967e4e3461340fb80d611440e980fb017e18dc2b7851d0a86156c3c1895527b1150e2b7851d114e133c7fb85530ffa0c6428f86fd0a8609ec49040fb83a638c4075c06b08a218dc36f856f0a3a03ec07585450a82088401584d10d66308c335829d00fa11a499494d5077612124f5d2fd1aca02fa4f4cbff09162e624f3c7090dc12796904916f0d8a4b1a4f1c06b13bb11449ec40b9817201d4a6a856f0f064d2a4edc26f25a1074e035845103a64f624e9c7332359274645a910e939b4a043ac93749397010c007826f118e0c64a9b899693934a043ac956c934745045a843dd899616dc1ee93be92d7122c3e185df15bd22862668082809b072402648998e024ac227ac2eb11320b92113c1451e05074e113806b081a18dc2fa850d09ea143c2408407080211442ae81d30aae15444b5824b278a1ff4996862f2975092e44a952327de08741b48233049616e403c94e90eaa1d44174922104e222824b5c4810a72169c6f941d380d6103431b82270bea157428684f50a1e16ec2408407080211449868e3112d644840e989a3258e16e430687af061a0ba4b00916e93474484904878305d254d4a78496b9c6208741b480f70e520c3421b896b269a523a4b5c21d0a9e1e0c30885b90c260664384896b13461cd44e2cf0f028a39c24d1c12f15ee57845e5496b8c8221e487189a32b0a45045e24901a2823322394c2e90e524d3411b887f242248242dc47298f065804aa085b8878301ec384872886b71e0c2dc41d3a44a44840e9422780d612042038401081a11441ad8227078215549f7896b2b4a16dc302860b0c1a1ebc2ae8a6505f2477c480827b0daa09c417443c1844e0d6c1e0806b090214e431b855d0aae1544497c21f1be618bc8ca422780d64c341ad84d5081a101c1e08191054e11442ae84cb0c32089c16b80ad0a0a0b748ff828d11de151e30c95952c42122c6544227ac4e38c4aca80d10c66122c31f887710f2437c3f0892f0456089c20b84450486079456e435b80d6103420383c10322120431b856f0a8e155c2aa89c5138e4bec4e4835b107e1fc49cd8541063127264c88f46938f14e40e380dc938b54e437e891d2659151e31b856f00d6101c20689c505c60b7438489c70a8e150448a86a300e2134448e85b6938f114418c83150dfa10c448e8729060a24824e2c9912c4d270e2bb89cf0f5d25ae9f793be878301ac2068401080e12044b5821d08a21c241b489c3277e488c1e09221086e0b5436a827105d202b428292110d460c3c11949c3918e457cab149918bbe26424e0cfcf056a3e4a2dac4370f5e53a42da41d3aa8e074a4dfc697132d26f630685069377111c5b749b585ea1144a22914493633cac03d41db83b6393473181f11cd126b659f8ad306d630aa258d30d00d5013e02784b1132d26a632e9318934f18343d745598ab24b32023c2f5275a02ec02392d0832f1fb486f87e121c621dc0cb49a5a6463f542c08fb493472edc3e18c88933f10c417b95a6933b11ac17a8451228a1a6cb1a86fe932f4fec18c499384da38bc88749918c6e)) (q (ReplayFast.packedGroup 6 0x7242fa82bf0b62181411c414f88de4a0444b8453090a104cad785f51f6a053ca0d40b981721e0c05c819b0d1211bc86d86370aae196470385f50bba3e4c1928f068173066c344846f0c6e1e442fa869d0172457c5328a408d3b066c34490db0c6e17d40a785dd8c6e17d4384894b1faa1ccc56e43058106024215ac26d012249fc4df899283ab107c56d414f9f260c9c7e9411b8c2e2ba44d181d51909001631b819b0bea501c18286df027e185c002814f0f061c4c2ab85530cb2454c0cc95711e0e27047c987530235053e94088971e32053c2aa866b0569001609f861715d22254002878108de1d6494089f107f64df4255c71322a50c16473819b0c8221e430b85dd0c6e17d487192970d3a1e0c2a986590b6206642ba9571060a12ac13891ea8d3b11bc94087911fa60cac1938f0714ca3e4a2eec19b027e2ba444a9297000b190443c90e30c2e1a744d188b10bba001463f48e78c6e17d432088790c2e239c44784672ae2258c0cc89c911de1e0c32c48ef82162fc48af88d8911f1f8444748e78c8221e487187e10c2e066c5749297134607546af8c32917b18dca3648b1923607544c44895912a2eca450c8ed1abe315a44acc9b16ae263c002488f9756357c59948858c6613ba3c0cbbd2bc2323a014c1e3005113ae4e787808997115427540958026025218fc31f2461120630d898c8723132c09f848084cb1114132438587220e123e9c4090fa521fe2de939e892b176424a44c788d2131a420c68f227119462e08650904b00640d1480985ea34ba3f7c47112dd13fe09f84fe87034b6c17a846b086a11441c047c787d651f23e1c43f10111e3e2308d8e8ea30f943f7422d88aa08b2394c45f08ba321a38bc45f08c22ed2387d59117d51b2e22f846117791b161f09591163114fe30c853e8d2f177c1fb846101d71864075467188c214f229fc4410a7b177c33845078c3610fc00e44a997ba127c09744a78ca633f20dfc4a9094e20920cdc6190336141c0df86330c7e220c41a853e837f066c28386330c7e220c41a86370f2a468429e81bf025d141e2838bbd0336141c34b845f0c6e125c55d83e12b222b0a34bc45f0c0119961a38baa833718dc24b866503351a0620f8c4c8ccb1864319863f10ee437c584919f19c9066e2838bdc81b311548f586810495001631986170c7e21e43f0887721be23ac9da80d9082e258c121819b000919662b2855329a9141e31b84970d2e55a400c86650a0e1f1c32c4697aad200646d086648d0309b420a4537908a107c37b85ff0a6d1996ab48507151d19665278a03087a156232ac34715b5181e22a824a8c0311042acc5df07ee22c22a5cea711d914f658082811569027604e85388a1f1cdc1ec836102ea18020c5c457031608ca283c0190996006424044cb99320d2463044b1a1ca10b430391aa890336841aa8c3e856b3f0c7e7853d0569098e223921e81d7110400e406b88d60bd40bd85b30ab21c5a00cc06b003203ac2a5806b0032223c075405980b2098c21a40eb80d603ac00c43f3a1b20fec165c407109502e68af80b90b65092e871824a8593529c51642a1854219aa159cd6d215502b638491dd1fa9013e81e82a9202d006603580ad003211440279329112d013e05682b30bd201ac0278019149a11bc1f982c2856701ac0278019015a293423784510dbe2a4424289c1041619aa158c2b120520acc74b42b185920ac2056c0ad05950d6e14e8c37258a0ee42dc429994222a14af08a3a815b006414c8c37009e01ac44b92810eb21b148a9835b016e1c241b480ac87bb3e4c1598e68853301ac2378019009e23fc5268299017e27e4161cf9313820aa49a193d31efd0a66035846f0032013c47f8a4d0cd64d0c36c86950dba58a2125d43f108101e68a08a7880df53a44424019803201aca05806b003201bc027948b0cc901be037806b0032470ca91821d29161144243804f08de1e343c7870f14ca53a416a843704e2477c17486d500f102e68af95a880df01ac00c80c1003201bc035948b09961354027830108de1e3c38786550cf609c4153870923ba408c79c90a71c024adc76582d7209101be00c806b009e0304a05840700de25a203cca0b0c6e17d448140198032157403c40ad8d960644450407993c60064035804f081a101c037d0d50d01006603584510362278c161806b08a2006416e807900de1d4203cc01905ae02b4035840d058618dc03c84cb09aa0a9c027850f11fe23ba03cd1b101710066035840d0586013c228801912d223fc125807905a21d42125c40d080e225426584d509020a9c2288557056a143412593c50d9639347a28ecf0cb23cfa00cc4b112d21354056806b080e1034240804f08a218dc26583dd0a1a1f0c16889e5003221fc14c85070f06168439481010d963bcc7a28ecf1bb23d32283c04f00d611442dc860d06d2141c8ff86cb0d2e22868ee8f4e8f870f7428684cb11420ba419b8271138616e43c194f10a460b52258c06b0902381c03582c3081a101c4b484cb03321354153804f11fe23bc28685a70c321c248ee8a3b1c263f243e19254815b18dc056806b081a0b0c912826f2b4a003c4b484cb07ba279447342c3a9a201ac2368451058612121e0c26f20ba272c17242c3896201ac23689c700d61144258846d0a72071c9b183c1058609bc4ed846d043e) (q (ReplayFast.packedGroup 6 0x7c630b85c70da208e203cc63700f207c48818dcb112a1e520f8c0790c2e00140f883a11a1618c42e3863d10f20a5c20d8a8a852f185c14b80f10cf2171c2b98631000a18dc2f787951c3e3bbc6f8852b210e159425943a183e201e400283a11a1516162c28a8a8cf32f643688c928743185c2e386310c7a21e41b1845507420b241db860988362df21dbd0e30fc237a21d0c61719321b445ee42c984da11546eb82f708ea0d8c10f922104f209dc05381ed1be6247c124429b96aa1b44594407d88ea11541b1821d086e0bdc91083fb25c219e480d80b700fa461a0f8d3f500f3185c0028079076e0a6c16486310b8e18f443b887921be216c0f8898914e107c60f8810b0252366430442c9800a32fc1d08d028537239c14d8a9f021618c42e3863d10ee21e486f90e31b3248a416443b780f200141db86670c2e171c318863d10f21f84180898f11ea2d8a1dbc07908a251bc02c80a325b60edc9564667a8de2a7a03cc00500f2199c4c188eb0d51252e1f88a7091d711d41e982308ccf01e4333894b0c2e18c42e3863d10f21f841f8887710b623aa4b1c1ed249d252e1e984752255199e002894a80f300144b180790d52199a4c4c98915151aa62e38637122e17bc381469d8c2e18c42e3863d10f2438c35486d109f631ea333ca9f197e199cab48bda8ccf177c30b86330ccd01e600289830d3a185c2e386310c7a21e487180788d3b185c2e386310c7a21ec3ee80f12c06059448d81f50332493c34e49838c6e219c2f7870910be3f524b1c00512c6260c4c6899b89f629e24c9ccc3131f52545c1498d92c6171c30b86310c7a21dc43c940710b61f844c688eb96c632f42c2c2190ae623ac0b98584931b185c31885c70c7a21e442d87e1292a2df44c4c735251d260e54f940712d72dfca968cbe92c7252c4b1896a92df2ccc6ca8bca92d713ec20d8bc492c7185c9b784170da2185c31885c70c7a21e487187e1134636549da8c7e9297578c43c87078fc21c1a45ac2fb05a90a5e078845926b208cc2a48183139e375a04dc0f107fa09b488788b505ee096404d829728cd250622f853c927330ec4828b5c925f0d1c5a646c78d8e33ccaf08bec8933322c24c8b5c91ab0d2c65643e383420f8a2c2c8d50b09247653c86511539246e2e39496893f2f6c24f8ce0921311b4078960304624d8c481d1830a7123fe20f8c3e91eb330c6308455225d23bea3a81d891b3185c24f8cf290df21bc5c848b1825251dc123488f883e529c62346d188ce4dba350c45d08c22f3a0f5c2fb1a5d02e630c95e119b900a621f861b0c6611840f5863d003a00a474340058172001458943e3810e0f8c0fb4005800a093405c8be7017200142ef86192bc254ac676453797162a643cf8c6a890328d48cf8a7e857b0af432044718da22d221ecc3d90d4102e6002824d08e202e45644471817211c430b86330c7e21e4871801903a911c605c86331162185c31f887921c6075205cc48108e202e400c85371755120623880b90032578c43c90e3145111c605c8019000a185c319863f2a56228217ed5c503250b5623891ec8173120405c8883106a21dc40d82d511de0bf4002812d255a1d14097834107be542414284192b0d0b5616a848117b9208e08f81250055120630b863312820bf4477863310ee437c8cf812e88270d4460641f188e2087422c82f501e2266a0f5c43f03e212044bc87df03d648d20f8d0d1087e12040f8897885fb22c447782fd082602e632085650171104e447887885fb185c319863f0c66228216ac82311de001423582310c6e0b54203812d255a1c641a087550aca4a549dd85f511b10b56002882311de11ac0ac865f0462104c384812d255a0d0417e82d50aca0b4416c82d70d464edc0a948efaa5600120acc453043a0bd40788381014612840cd960302b209bc0c948e7a7ea1a2445ec2f503350e060788380914321dc43c90df0fc2467c45048b1a8de001244ac3fb21b1208e002946f0bbe190443b887921be1f84871841f294e208c5908b430c66467c9fa8b44904729ac6f093f112be18cc8cf93f511411e0606883808ea7500c8a0472d97a62f2c2cb8bea8deb176c31c46f38332576a0cdc45301e21284a219602800b001465180050336006454c834918d51b466ca8c428337001465186190da200140cd940717cd1b46368800516251b460cd80050c66177c31e95e12ae221e4676819921c61d6405b94a719991aae63e8d9516b11a765f583a117950eae3298b18800b0eac002853781ae185c29b4005875600143a943ab8756001400c8c3e8757066c002869d06921a7400c88950f02185c320887710f221ec40d90e30fba1eac458846d0a7253440cc898315b631c4097941f0e62118c1f284190ef21ddcae1872d069a0eac37a86f30d56208c36848b18c2e122c5d547818f0222562ef8ada8f03190443c87e1271a2d3a34ec019279a1a743a9c41f1186218447f86408d3b006450095e310f2438c8dd873114b5196620f8a5e8bbb484411945d3883e2eaa2d8cbcb12722cca1c1cc85292a2d8211cc617047a1e0457440058aca00120a7c44d137502e62ed85d2800b264445e8991033618dc002940701721b7c0a787830bba000c229821d08de154c32c92250bea16c47e786051aea4bc411c876524224c5c1c18fa48bbb114c2a9865903a2) (ReplayFast.packedGroup 6 0x18c429e411b88be00a41a38ba90c6214fa08bc41f168102b623d821f045500960398617004a18c42e3863d10ee21e444190df106a572c05684551d4e11f431b879522c201e45de8b61191e0b241b183b6815b185c31885c70c7a21e443b90df2b961f844b7922900f20e0a012c00500e6045c0d1812b049211eca37802508aa11f431b861d0236235405684991806072c0e283bd056902b622f80ac823720cc430930f0c81045e0d1946f004a18dc3e4815906c6115423e8795022e09e4056882f076e2e42056c4411ba50096383882f195a117c0128cd680f3117c29f407380e6046c03c813f000a18dc05685c70f9e093432f813712d217bc26a8fd10aae15546f98fd31f860a9437286af1f2641bc424889f0e1502b609f81d880e701cc4ba811a810b02141754073823648a403c813f104a171c08d80050c6e02b43e781370262493c2f789690aae155426a8df31f860a947c9906f108e455403989ab1c12001c25d8f471f6a35dc8ab8fd480e7135422883a30d1201cc92a40ad8c2e01e409f88250b8e18c431d887b0fba21e43f0811b054202b4161905d11da06841f183e503ee150c042840728cd0b0e2288617027e20942e386310c7621e487182c91bae0fec11c899f0e5650443bc40ad8c2e04fc41285c70c6218ec05688788543185c03c813f104a171c318863b0ad221e214bc45105920fec98f423988a20b241fd92f4823701e408d813f03b218dc6a386170b8e18c431d887721be14020ecc0050345046e30b813f000a068c2e386310c7621e4871811b0ba6185c2e386310c7621e487187e110ee219486f813f23164dbc0cf8d99082e042c52288ff0e324ab43a2859d097a156c9a6852503b2114c70b41d9908a2d3a043c08727b5046e08d813f104a171c228846f000a18dc0ec90db0bde01cc14b854480e711bc09f80871cd24d4403982c283b3046c10e8451000a076417a80a30e324ab41df88d683b3185c09f88250b8e18c431d887921c60764a538bca83b3185c09f88250b8e18c431d887b0fba21dc86f918b033e08e434488d107da321208dc13f104a11bc08d90db03b20a5e44a884a83b3185c2e386310c7621e43f0887721be4e34495411b827e185c41285c70c6218ec43c90e310ee437c2d8918b1b321e9408d41a78ca22faa03cc079000a069c15081a700f2001414b85c70c2e18c431e887921c6107c63041a780f2069c0ec85c7000a18dc32f85ef1fa2501c9e642a986660a620ecc005280e2a7a0d3c1a700f2076430b85c70c6218f443c90e30ba6171c0028637033e0aa2158c46f0dd25402154c5ef1ec64fd40eb41d983b2069a14fc6370e45076623780050c6e436c98785ef185e07641fd83f91f49076630b86c6834f01e400281d9034e0a7c150c2a10c2e18c42e3863d10f2438cab495c8854355a454f429f853e01e40ec81a70c6e351c34e429f80f207640d38005052f2f6c14b8c5c853704b40f842978c6651e20d3c0050c6e069c32f930f0bde3f44ab493cc834f00140d38a9f0c2e18c42e3863d10f2438c32c41a788a6185c0d386310b8e18f443c90e3052e47cc38c812d255a0cf41dd88a10ba50a5e30b86310b8e18f443c90e30ba61b4427d8c84834f00140d385df0c2e18f443c90e3111d07c6148834083b301e430b800510de171c318863d10f2438c3f080ad1b2a257c6f040d9883e2c82056d0e3294e2dba03cc617000a01e405681d901b207c40d18a7b0c62171c31e887710ca06843a79107151507c622a800501e207c4046d24f0f9e26ac046823283e3185c25440d980f202b40ec8617000a03640d18a1f0c62171c982887710f21f8442d858481b307c423d821f000a0364115c2f5025223bc12440d983e2417400285df0c2e18dc3ca8d0f0212538c70486c100f61bfc095871d0e4a09240cc8d0b0c6218f443c887b0fba03641368f05260e0f4c87e40d988aa105406c839b072a0ac206cc0d9167107c6002946f0c2e07c431885c7053618f406c887883e3185c24f41d988aa001431b846f03e2087401c8a9f0b8e08ac3e79359249e4d8c2f78df9000e076461a823320ba0c347c98f7f21b60aa4526426b8596436201cc46f08aa0dc418080050c6e0e0448480f10462075c86d8233261e17bc1c5838f1db63dfc7ea8f63132e1f1401c868b0cba38247e7826b053e000c16087f31f2643a403441f1800a07c41159229000a07c4115905d08de115414b840704da0f048ff87010dfe226414cd4e31be50a5e526846f052e4d8c150429788aa4d0c98492870db108ae30b8a9f0b8e0a620f8d40728de08ac2e381f117a60684002863703ae3d8c2b285f28457501c002815991b22fb2056c0790c2e00140568159045618c42e3863d10f61f7414b8a7b14e206841ec8a8a852f0a5ca37869c8457056454f822b052f03c422c924f13561772115cce10c2e18dc5ed86752bc1056630b896b0c62171c31e88790fc2264a056c079015a0e8411581592452171c30b829884570e844cd940d0c2e18c42e3863d10f21f8443b90df052e4dbcaf08d99082e042c4ce80d1045623b21d0c0050ccd02b603c80050742260c25985c70c6e17bc05644b38c2e171c318863d10f61f74228846f0462242407883d30466059448d872c8743001403c8983133600144c181f1280e0a5e30b85c70c6218f443c87e112dd)))) (q (q (ReplayFast.packedGroup 6 0x1de2083c65516110336230821b06c21f1a05cc5bb295502b674d88fd1d31023658f8b13011a23ec32f879327fe2b6a046cb1f011a2c4a006c1550019023658480ad011a033405c811b281a2b2205cd44928de2ba45648ab508be02e45af8af68173117c1b182c3105e02e2066c0ad019a197c083811b8caa2ba2083c4610c46110456d81d5129e1bdc48288c515ee2ad441a836306a218ac22b8dbb08fe2b4c7f493eb07a6243c18e8d54819b11843118441289251bc55a8ae9129e2bdc1b180b9105e438ca0f8b1881731154220847f06960f4c5698d9304da259a046cb09011a2c02056cb1314220d5456d808d160211d40568ac9126a087c1699103156a2bdca89925e815b0d5456d8623129e2bdc1b184ff220224d2046c45d0d8902160ac8d94807317e43d84031804a033431b800500160f140188039025e1864039887b110620d475387ab0ea21cc467e4039804a002c0188637000a0f1417580cd0c3201cc43b887910f6220c86f87e121c61f7441a80390f9e493c6fc89ab000e040404285c70c623a9c5448b7b07c6531c6f090f1182e3164378872b1b85021630c8cdd16e229fc9e08e2306ae29ac378872b181e370c115403185d6113c2378637000a002c1e285c7019a009401880850f9e493c4b493630bde37e44d5800709aa30d4715960311ca0c3486d830f073e3dfc96e8fd1240258a40838fb4810b18dc002800b078a009406682eb011a068430c807310f61eac3ee88771036171c0568a2107c61d3c1f2957b16760ec40fb86cd080e0a1404240ad804a0334175800b0c6e00141e2808d0c3201cc43c90e321e21cac6f086f10fc24d040b28a6b01a218c40568dc30a6d02b62e3861900e621ec3ee88790fc22a641f18542811b1864039887921c61f842e3863116e229fca638a6b268237848788c4f01a20594378872b228a370c643834d181d00c631b800500160f140668025011a089447686190b8e18c4af08030811b00940668637000a002c1e2818b03ae171c31882eb0c3201cc43b887921be1f84240808d0236101c7ae408d96e22f3ca638a6b0a8e1e0462740398b8e02e40c586431d4e2f3a018c18b179e2f8c3a783e5220e21ac40b400b85d6033401280050062002c01c80ad08f6023492787cf281a4d8c6fc89ab186a05be15482fe815b18641ca403999d233fc8a68d1a801700c411282eb019a00940028637007218642ef85ef04f223b40d08f6303ae37e44d587cf281a002c2c4815d03b100c609f80cd004a00140b782b5015a0f940d0861900e621ec3d587dd10ee219440d85c70c6207d40fb80310ea21d3c2ce957b07621cbc1c140ad804a033430c816f000a0bac15a839500e621e487187e10b8e18c466e8b7127820fdc283872911d202b462743958b8e18c405c84410d4214f215acce9171233fc226845d0ab105bea038619000a0094066827900e621ec3d587dd10f2438c3f0887710ca206c2e38631027e062c15a95e1165611349a0877d0e9e0f940b7872f07621674abd81f707071adc03684e105764e7215ac61900e621e487187e1179e2dc46f086d114d61bc464380d1228a0c24627427999d2177caf082788237171caf08073146a2e6c08d887a85331d3c4d941d988f6087c2299603086e0bfc98b8298831706840cf8bce817302e45eb40cd8706076415a82eb0c320014066818b034601cc43c90e3004a18dc6a3959f069e29f454b4383819a0094680418ba49e15243e781c5057e062c2c440cd856a076410e87cf08a60bac1b183fb098e03344b194f503150bae00286370bde00942ef86190e123f5442f807310f2438c3988900856b00945f38633056a009400282eb0c324dbc20b8461094d0bae34b8cfe856b076415a82cb88ea0fec11842b5800a009415a861905424dbc20b82ca8563100415842cb8c62194c27d8cc8856b2f943528cca854313ec5e141d9804a2e2c30c8005004a0a8403982b503b221e487187e11bc20b0c4748c6a85870d8c1648455076d076630c8005004a0764150807310f21f846ca90e319764f0422082b50c6214f422f88e90d5648a423842b58c32001401281d90542113431b8d4700e621dc86f8631056a2f5c38b853c856b572c3688c908543175c5c441d98c32009400282a100e621e40ec836307f62e2c2278d5883b318640028025054201cc43c87e10c3207646ca8ccc8543068c5c482790c66356c665844f07f60d8c2514279a80e2f92115ca7f01a6313a0ecc4fb16cd05660b88e1a82371f741f140738c6250f2012c07308fa046c23d86370c3a185c00280252ad2068c2e386310c7a220c41a82250f2a0fdc2a585ef20c20ef4426413797560d445ce411b80e6046c30b85c70c6218f443b90df2b9621e4871847d0c6e1e548b08079126d046e039847d000a18dc3ca91610f92180208bc3911bbd023622c80f1011903661a38c74804b009403984410c2e001406c811b026e18c42e3863d10f2438c4a0824d022d04de23e8637125e351c5ae411b88fa18dc08d8631260a21e43f08d5f026e351c61f41378882185c4a0411b88fa18dc220811b1a8e24e208dc45f0ab103662208617023604dc31885c70c7a21dc43c90df21c6572c06c4137965e18cc338411b823611f431b8029026e4c1443c87e11abe351c5cf4137805224145d4411b8882185c22f811b125e) (ReplayFast.packedGroup 6 0x38aa149c019022d09f62d28bae80173214084800b15d20a4c018827d10b2177c31986190c7a21e4af0844f052d09f642c827c85270a4c0188ae885270a4c2278bbd15d2177c30c83392bc221e414bcc8f06c60fec6ac8b6085270a4c00c88251c3a12ac318861902ca18f443b887921be216c87182971ba20a7c15281d915c50a9630c936f082e1df4395807c853f0764644429783b22eda149cae90bbe2ef431986370c32578431e8c8f10ee437c14983c51a6a105c2514293843a131c94093172295002e005829e84fb2c8c9ef8bb683732d54a0e8c92801715840058ae882df2ec43198c932aea194a084c1b9021205bc6429367193105be0dc810902de09f4a038c7a84fb0a4ca03827c8527501c570806716aa4f7c649416f821205bc64241eda83a31fa0b7c29302122ba4018844f0c6e0a941e286310b8e0dcc0b7861900e621dc43c887b10ca1f8442d90e30fba0a5caf582c314d64d046f090f101a20594378872b1b8607b214bcb5b0ae6076429a8165052e2d4a0b7ca6f0c6e0f142e3863116c257ac0b742a5803245942ef82a514324f7c53442a58c8221e43f08b6129920dac61c4293821206e464c427d95c2009464841ed94d232241f18c0082df531c61c4109aad2042453c816f03da04240dc8119198621a413e890d069a30220b7c10902de29e213ec34d166d099e7048df284731c9c1b741ed82122bdc11c810904ce00640f642678032068c13390d515e2106c5794267a1aa0baa11cc109047205bc5028481143508e608481b902de2814538837305d505be084816e83db12ec5b7416f8692312a084c47b1a66042209ac7cf08f637fc19990d31be5042609a847b224e07b40dc81352262068c34c8109143e43bc0b74109a262068c2e2863708aa11ec10f87950c3a042438987bf086208e4a6783ff04ce55f211cc47b043e115430e81090e261efc2188e0922ae1f3c133957d073e494ca7e84b70d4d05be53d8a8b0e9e13b40b741ed826a11ec8938116826b55a409a416f9a62507209ac29f02de04d40f68019089e209413e836307f60a5c11c81650e5614da13ec825026a07b423d90db249e006482e92dd0c6211ec86d86370c3217bc987863d10f2438c1ee86b283db1f3c098847b21b64d8c9278019089e18dc9ac825903464d4430c85ef261e12c461a81ed2c0618c41e9863920ba0c3443d827d1ff21eac3958acb10222b3a09ac135089e12e423d8293006104d641285c708f6436c9b1924f00320c0422786370062149c09a852b07f60b2414b81c5056a0fb42f7894523d20a949798e691efe4aec7da452b8c32171c927863725ba17bc734807310f221ec3f087ab028e29ac29744b9ab5a2094039887910b612e414b823902ca1caca5c82c3144512e641295ad00e621e487187e110ee219440d85c70c62150caf5934114d643c46f08a8102ca034439586f103420f943a78dc3097214aa2a1ca1d144614f62b985348a6f18c498786190c7a21e442d8d5922122aba29ac1a10e9e166a297cb8d11da1cc43a8416f853e14bc508816f144a4f7c54e452f853e05bc29a829f0a5e05be3e7813108f64d8c227849f04b212c41fd816e8a6b2ad44868b188a5f0d245a793df18e114ae50a95eb148d135651280ff15390a7e08b80190c6e0a7a265c68119b912c62368230893f459400243b5a83a2bea0f3ce8f299106e6ab483b482570f8424f4095825634cc9208423036606e415f80950962079a25dccd72bd6334a259c65316b512ae25585c70f5112ae57185bd15c912a61a58ad282df11ec9b1924f135638ac3e784572b1205bc89244a7868e2d3a0e7c47b1a764a043108759039e23dc1fe922a80f725dc03d4123a1f2524c07680e1024511de3298c7e876b0ed423b88250c621104251c6531951127e3a7895a876b0ed41a78441068e294441286310933194c53a4481a7be29d223bc47d022d11c62e281a2876b0ed423e834f08be368441280190d3218c4507853f01d60fd452183e10996281a1dac34f088256b422f8da1104a115431886532936171443c80eb07a6092c511429f8f2a0a7a163c24b10f105be10f83b502de10da15dd0f510422042157c45327b90ab61568e8320320aec7fe41dd8026003c0ee42ad855a0abc1638e90855b40fc1568ebc83d33d1c79e81e91c991066119862e882b550c83843d981de37da17bcd0d05ee32ba12dc1df07b10926108820d016217b20b1c8190ba9048e0be86050a72092421581230b12096c0b141f5841a02bc9e4403982e207d401c808487db0fec1b195b70db234f435d893a807300e43ec414b833a0f940a543d98b9a219a1cac98510c60e520c6c3f703190f0685c841928a10d9e218836717e5062617a818913150bfe1ff82fe82530bd4094418988b221540788233031205fc41143b7824e00aa1d0c12d03110e6e0488152872b1114a9442d385da0b4c1724383a81e51344c242f985f21bba0b3c85d130a3412094c24702ce11dc09481b3037222c40488188861f026401542ff86c64e1217bc34b18610b4e35f94fa856b11d48c3937d09561e420c4c0af02a506060c0818900550aa6202910484f309b420589d082430bdc09042558ae616fc2e5425384a609543eb422b954606ac55441f7888e113455341d98ae6161a0c5c5730a5d056613b802a8237188c39885351056)) (q (ReplayFast.packedGroup 6 0x1cc8b091c501ca0dc41f9807280f703941b88073006201ec41285c7003218dc06791030bde36f203dc47923a6115407a807b086a028a067c37100e618dc0d08d4680f7115417a80f5019e01ec18d869b024a00aa0d0c0e506e209ac03940e583da00c430c80e5293621e487181a081cb001414940cf85f6047c29080e5019d0496092836683db15841b8807322c20ccc1b880730c6e07b4a38879483db18dc2ae85f5017e1b7c7348fcf059a57920eac5c30921044ea828878815b3a6c05688fd11f2232a076c35517f5026e3fe937280fb112430d822880f70bd422a8c6280e7002c012809b00e601ec084807d059603b423383fb06c611a4227858d0c6e4c3c30c8e8703320f1c05b957d02ca53b429b931d0e56121c1cc94eb0f060cdc1c28275031e029c37585230ac218bc86740ed822603b20d0c1d5162501f61fd8363089e18c42c6930f00fa21dc43c90df10b62b24233918b04861864506819903b202dc0b2957c80f701ec0398025001604240d080ed08ce18642c6930f1d0e06ac58041a180e6026c012800b0212216408984670341075e6e890df10ee50aa0d0c58d261e01f430c8e8710f208ac0d590e30769044e42c8631154611343298ac281db2b0c20d8ac080f701cc012800b02122b2403d90df10ee01f6318858d261e0b9a03dcdd1242e281a039c0250136002c08480ed0062171c22786310c3201cc43c885b03da06841b183fb1ab2044c599836308de113c2c6821d1c3a03f403e9221070e565c38e807a82270d8c5d38b2103b208743168165022639fa0d0c61900e621dc432858d0c6e17bc01885c703ae08ec13e8bd103423d8a13ec5c70c6215ccaf58535164d08ee31885c70c3201cc43b886503da43545d3853d174507b622582a4822708ec89281078cde4c5207fc65317b1026e01286310b1a002c08480ff020e2c2422f809b156a4c3c089409b9612117c564861901362c62083c1ed020e03b422f805d00e6065c59941ed820e241c3688b292bd62f6204dc5bd1d0e56140d58a11025e026c2544107a1aa00c207fc025001604240f6810701db1864368402580520b1c076922d004a09f42b0882481db00a416380ed245a00962938025163903b6084800b00520b1c5f680ff1a421024233863306d6068c30c8c75172203b431e85bb053e176c68b40ff821200a416380ff17d90dae42c81a281ff09f41b58633163a03fc693436b834621645c842c98592288a187c5d1052f176c68a40ed90f21f8443b90df0892574c11480d1052d03861b281872926038407682bf1116026410642c7805248b416342c9904e285a163c2c705920c3a199c55d13210c3e014800b08ce186418780050c3218cc2ae89912b0a1354508430f800a147423796430c6e18b4382828f09a215744c88e8712da066408594d50f0652d2163c029245a0b1a175c0a5061d0b4e2e88bea858f042416382c98ac20012163c0191756112c5648beb04fe507a152c65317d509f60188b1084971134319896d1d0e18f48a8800c835f29544138a8a832f11542208879110619cc12541138a0e0f4c13e4111964224345d340d9889a065a031c5d1174d017630d8615165900de20580af04da36dc2fd82d280530174005810901b20a943198467006e04445c889ef0c3600a421f8062822318cc5bf844d0f6d00de00582a50212017406c82c7006e17442ed85651a2903ae2208653171900de233863301d6186c28394c11d0e18f4088811310f21f84adc90d1006e05542b081af000903ae075853f07c22ad42d288ec858f18cc5c1844d0ca6341a0d7c3e103be06bc3ea879b0b4a26da161c61b0c2a2e32152c10917da042400586370f2a2f7422f91a117a60f8438740d981b20a940338d4d052700c458e40d985860a4c06c8d0a852718cc163829306ca061ca4986770c3203b407082bf0b76222c04c863d041a220c1e9883517f90b1e31b87950c660a4c1b28187292619dc30c80ed01c20afc2dd85e91116026431e820d1cea21e420590e318321b7c1668fe0858707b46a68bdd08be2b2493a8bea854b3534149c067000907b63328bdc83cf2e9459488af03cd017614981a2801704240b78bad0c66002c5a8844d08ed002e0b7861902122eb40f682c3054a002c228932918f2119407889df02a631fc085805c858705bc0848bad0c660b1c63d42a582de0a9461941ed82de0b0c619882505922d4430d949b10f2438c0f642c982de435463f841b18f90b1e2208476858705bc152c109175a18cc2258476853f3df405881650de6085214bc165052d09f622a82c705cd07d61b18457030e524c0da81f482df002c916816e837317a47be416f8212002c13e86330c3205bc23084410c9e194c86f8643048a06e42e2829f0882077c5ad8995194a00342d287e10cae322214fc5c50b7618cc2208653194a19dc4128a6906aa30e20dcc4410c66118432790df0c86091432986190436002c0ef863d01d621e41e983e10fc2438c3d0800d1c461cac2598457030e5194644416f928e0424005827d0c66186431e887921c606e40c3816f1926353470e88250836324213ecbb108822edc49b8653118a18c441a8bb92bee09f2031c64f0ca6437c3218245001a1f843f4882f10f223143018bfc801b018c0068228852f10242278243048a0664085820d03ea0264052843125be) (q (ReplayFast.packedGroup 6 0x42c230824521be20b44468275016e5364528429f83d608a4319807d0216118412290df0a150a661aa8a3a83d702545d582750452025405b835503d509d603e82750c66042c230824521be20b4096829929b2437c43b8633016e5204622429988c20d1ca6c800a84eb08a404a80b704ea0a645d0826b174d0a6604a829904d60d1c5db4275825a01f2114c07d021602dc114829f0c66118412290df105a09d421e835512f20fac50d429f812a08a45908355142508a603e810b045218cc230824521be11043274275a9b22d0a114c07d012a2c8409683471645079e0e189cc80fb09d430d8229012a02dc03e8ba5188218cc31f88790fc2543462d407d84ea08a403e81e70c66531405b8a7104d62a2a0f3c229012a01f40f38a3084eb08a45c14249aa56068a114c229049202541aa888d1755092603e8a5f00fa08d408b835106824ab452682850e8a0a4440f8a84846b02dc53c422984520d545a7422980fa28920f5ca2d04d628da0bec095016e0a7a03ec17d012a158403e85d117b22df462d888519f901f62b0817d120e025405b82c90c6618f443c87e103d62df403e8c5a83d705f448380950ac20b24319863d10f21f8405b8b8300fa0b9a0bec2490c6605f430c81eb045208d4638950d0fc221e48cd856518c908d60be82490ac218640f5822908c208d468f83eb1ab908d60f5861904d608a631980b7045218f42e88cd2845310fc30d80b710ee21e444190df0fc220d4321822912f206640b283d30926104c62541eb971a17440f58234849302542b08249058609d214cc347001505f604a80b70b76158430c817d066e0a64319863d10f21f84199433782fa158430c85bb012a2dec59486330c7a21e487195d0866701f462d82e7aa1a310203ecd5f00fa33f40bc8cba85932ca45d28e9d17ad0b0e1358ba7120a2f8a13ac0b717422f0c4828b2482fb158430c85bb04ea18cc230863d110620d4a6c85bb0c3218f443c87e1016e08d40be8c4a84eb16ec04a8275016e2f2a14fcb2905332efc1358bd883d7118431981eb07d6141a0f5c2c303d50a4e23a83d084eb092432088790fc254345f54249812a2cca0f5c4610c6610ec743801d03320f541f381ea846b02dc5b741eb841a07ac15488ec83d707ac59a417d9abe333204ad131012a0a6205ec2351aa606cc05e817c812b025405b956904920934084829304ea0a7c6b28b7d18b6544ca64429faad20a66126827302110a4e12682492ad20a4c52d834714d10a4e1aa834f187109d653a8a8b1aca09ce27d81a284930924126810904d754343f088790ba225f42e5424984d655a46b28249049a490c50f4249aad209ac6b2824d24860922135c24d021255a40d189f710fd08ee39a823a8493285c1a38a1884571714115423b87b62042115c3db0531084e1b083db072908362538b6083eb04b40a94111915a575205bc37104760094318810902de033c08880b7041a09ac115845f068e28ac0fa9582841b2cb44138b20816f0dc411d80250c32171410680b706e208ec0b784670222009431880cf0c7a3a1c43c81ab21c6084c0c3908103ea132c1a3829e8427084c1a38b8284272d2c53e8b46841b0dc411d80250b1a18642388371019e08ec0b78025016e084c1ff8363022218c4ac282c9035e365c395893e816f0dc411d80250b8a08341b880cf0c3208ec0b7846702220094318858d0c6e18f47438879033206ac42d824902ca061c139863706e200942c68409089e02dc1e381b1263a0264173821484e707645b9420d86e2186411d8025041a1634238420d86e2033c204823b02de119c08880250c62163431b95851d0e0b240cc81872666580c3e994df041a17b405a95f28427084c30a81d715020d3c66f421388ce3a1cac2827303560d1c53d411186e208ec01286310b1a04240b7811117d234fc43c90e304260d1c115826ba45a033a109d41d174d04461b8823b004a1714088844906e208ec30d80251a7e21e43f090e311d21dfa088c371047605bc23381110c360894012858d019e0a4c13a8e8710f206ac871833304d60ffc2c684670c360a4c743819904250cce1128371047600942c6829304ea21e43f0816f08ce186c74381990222033c31b9647049310241244213844a1634149827510f21f8431b8c6121a20d2c0b28bfb015e084c173c5650bd90446112837104760094318858d02120b9c5f481110892531c3298a3682230dc411d810902210b9e30d837104760094318858d02de033c23382e706c60ffc199833708e234fc743887903321f84ae3834702ca06bc22786f8866f20ec8c543338c3608942c6829304ea561443c94af14b50b9e233861b0b1a0b9c2388d3f1d0e21e40d590e3283a2a0217dc5c504950b9e30d82cd8b8a5612139c4670b1a0a4cac28e870356294a006c7e1001907ae1a88b3e801b437c10d824504a6003208fc40b06c60a4437693ab04e600ac08f81ea859706ac1f0878e858f174c5f342a58816115c1b186ed024a4eac936802a841b085c10685bb2ae50a7e53e8c50847708ec06741f587fe07d2149c5c50e2109f63298b7c849718cc31e88790436113432987a104950396072888d0ba22d2a13acd3f10fe2d2a135cc51283a2d1211dd491124d08ae5ec8827174907b65ec941d165106861b193ab0302049611188b481cb174462d40cf86e2) (ReplayFast.packedGroup 6 0xa64320426188be053ea6c90fb294d03ae1ff822c81c70004075845104c2000407595d711da114430c846f224e2dbc0a7836104561ccca538b91117222fc4618d65102a21845999483043618cc232825f0fae0bbc4d3831501de038c3ba86f5170d09864ef80f1046615ac127c15302fe04841db42398aee1dd2075c0eb000207660788459046605fc42a89df024200ac093815281d703acab48b290c660764223827c83b303ac0008b630ac22deca378609004903ae075956912ae2cca075c1d90c6603aa0ecc00100122cca06cc61f01b106861ff81a08373187c0ec41af8c3e51720c9c453093d05f61c088bc82f3002c641416f8602000203dc1df00f501ce1b88072804b0dc4012416182c208e20b1c37102dd048607181208063077c018412988f21ba2089c4470a1d0256471819280fb10c41df400982520422000c001012a00245d38633016e311401ec619284e18fa004c0090c66000405b803d1895017612791f280ab0fbc6a24009812a2eac000c17900020174229822500aa002404a80b717d6334c30c914109f622e445f81a321be205403e92171856528c654405d816e0254004805500ba05e431981130c32058c5c641798012015454e405d946e01745e28b2d02c7545ca644113a98a2da202ac8530226002404a80b70e121cc45e582d300aa068c2f48fd480ab18c402a4113812a02dc0898be10c6606bc6634113822618cc30a85cf0c7221e48719422822702dc00081130012025431b8bcb02c60594978862d0add058e237816312862e72089c5d10226185415e8095016e05e4319805516dd05e615e8b328227002404a80b7144a112451d8a790c2a05e408940098012000405b81b910b21c2432f8261081a0abc2e88cd32bd205f2130c0010372216405b80090b76098432f8709016208542e88cd32bd21ccc2e290691a4e0f6c0e1812e84c30c3c00441b98012000413082c305922e3414b81b9080610346788c2b222e1ccc15041b9837205944e9424f884e093a164c5d100110b0e00485c50ba2349a130c009012a02dc2e885db16d22f14662863309de157466440098c320004004846f012a0984112885912860b0ca5388bf11862054430807d09862e72161c0b7012a257c5e5863312a1098630c8095016e0b0ca5388c310c2130c164407d8e66112c13083ef00fa0dec476835f0806366a164c09517d6025405b82c31666529c45f885d0e6626e42fe95dc85872f2c4298cd28577100c6cd84252651044e31981130c790aa6233824a854344f403e424f825a50520becc2b0e66098480e400982fa18cca59800882fb002404a94b30c622fb2004c001001221640be824f1a4109d62378942849f000442c80b7049e347c0008133125a04ba127c859199905f6000800910b2025405b824e801302dc30c8095001205f43198275053f18f414cd12d10f109d65c68095016e002413a817d97d609ac59940098c322f2c3198009089218f443c90e3283e334a004c56116cd000600080b70012310462d8095174a18cc01ec4470ca500260be8001012a22bc004803c82fb000404a80b70c3200f438489171faa0a642f4817d0c6646720bec17d17a90a66000803d0c320254072919c807b000401e8095016e2f5c65d8cfd04eb18cc0d7c4430ca505f620f88c110ae230c43086f704ea52cc3198bd882c71cd41f786cf02c60dfa099c73507b60aea072c6310c662f6a03ec44304c20392000c07d000206ba03ec0951756000605b8133000201f4319835502fa1e24ac7882e82fb10f424c407d800205f200ec1c321e500060998001001318cc422400180fa04fc099801d0b1a02540ef80b70532107c1a388c3118a218441a835111a60a7c38482a1015e00045db8bd1025a0aa2000c73111c23d9c73880010f720022150cb952a562e5a14fc1b7038607045cb8baf057e0e8214cc41f0dee23044618857053215945e0429990c22f1413ac617094a466c2ff8530826702dc04a803d17ce18cc21e89570ca6332200ec43d016e04cc319801d12ae194c667401d807a186409980b7003a18cc2e2919c803b18642308633087a171431e801d10f2438c1f58a7d1991098e4018a9c8267025405b861917d204cc5e3834704c6481a099c0b7012a00f45f486190c6218f443c90e30265098e3a292ad1771093e1508be484531d1423a861c8267107c711889b178500f604a803d026615743318bd911c22f52099c229049e21ec3d5887721be00f404a80b7198614046838133255a54ac39a874511ba3392127c2290ac200f403e8095016e093c0d1887721be374443d87ab0c5a0874acc8cc30a02339468392ad10a21cd43a286ed0ee60fbc60d424f812a00f45ee42298ac200f4547406387de0dea01ec03d012a018c0d7c1af045220ba031c24f00c61902127c8790453438c05b8c4b285e31c20d7c46129b202dc625403d86aa06bc3198561016e00f44ab948114e900f605b887921c600f20f5c03f049e1e5c3cc41af8ac205f604a829881cb0f5caaa40d98e6e50bc8e6858a80fb08a40f58095016e01f413a8633016e098c30d81af122e512c43c863d2302039203ec22903d601f40be8633025a186c08580b704c6036448b953f19261df42338e2082fb07ac0be40d98c6632f400580d923b509d65df953f17b108a65c181eb853e08a40f5863300fa))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc22c811680f3000403c8c971776329c099892d191901e6000803117de00040d6810f00f101ee2b985bf130d01e63ca846f00f2114c1b8858d043a24b403d862d229622a4978816102fe10dc083857880f700041b887950e12114c399887500aa197c45c88bf1e66437c42e8e1522ea08fc309960319de05948844079a1aa015445c90df047e24b4039c00119e901560009141285e188c68e403180022a82014c00121fd009e10e82d4804b088c09e401f85022892005c71908f249ba004c45507fe04940d08363263e4eac0ac400581be0012000c0010052249a002d2ad0e32065a000c01f0002002403981091796007c00580050002002403980250c6601e2012c00915ed0006000807b000a007c005834f14f1000600f8001000a04244a6801f0002042451d4001803e002c002845f0002209401290d5069e009c512402580160004412942b00160004412802501c6117c084887721be462c6e88a85004e24fc1ff836324160982012c6190049000605b8001069e2812012c2cd14f1001600f800b021200a431b8005001201cc5df8aed0bbe009436895e1197e125c6584025803e00a430a8cbc800b007c00581090052001403d8bbf0dce29c2002c01f0016042401480250c62001422681ed01fd009600f8029004a20940008aec800b001400f800b021200a40188b29143e241c2454031803e43540fb4005803e002c084802904d601544128029003e04240188619293621dc86f800501ca566403e8bd908362f5a03ec459104a007c005802908ce224c6e8896d048629c453d810b0332061c23a83ff20be029c9be40559652287c43e8b7a806300c430c8abd1412122c5704019953a0d546384005800a0064000401f8456015400f807d21aa033a00fc07d0272058c27d8055019e03d42238619005218dc39994a7129e053c1f5867d117e116c20e881506f6097c18c87950dfa1bec0598ac5003e2bf20b1c029155654fc5814139801201f6125805582c60004014863706e213ec0d1849708220e341bc402982c600a402a92290052015400c803d88a24ab438c813911ae016403e80a2805300f4014819308a607dc11a8619016e01545e585df0c660ce4af0887710f632dc86f87dd05623034043819f0491064e01481f7046a02dc5e58b6f0326312a0fbc001016e2bda0e9d11b000500a6014803d849a0152014c03d00aa177c1f88028807b092c01e800104e500f60e990d5007a18cc12941d383a607dc139c00504e507de125800083a7074c56481d30c660dc40fb83aa83a70154000813985ea11442379205255a1c6409c88d70a3e074c46482b7065e1bf446f426b816e000456a8349140909865c58a2516c221f4599405580aa00c42b0805504c208ac084426184c2002c02a81df00e6186453c86e31795098602a822b84fe529a0ebd52d1449064e319879e80ab0154a0380550212092c0c940558326075c130822b003209ac02a800a84d7064c130822b0032068c0eb807304f208ac00c826b034509e644984fb157109ae27d8a0484c3075c0398af7156a54fc58c41d78326002400c81a30c62075c13089190015098686a8619001200640d182610b8a56145f5841b17cd098686a80090032068c54c841b1539075e0c981d700160024125c01904e5075e0c981d704c2002400c81a304962cca130c1d70012064c00c81a30496186427d949b179621e420486068497186416641d78012064c1258a1308ce002400c81a309f6286c204861908a211bca4d81d70b8a21e450e8e8710b60d8c0cc83cb2afa288c0b281b8849700240c980190346092c27d8a2d08121864a4d860710f1092e00481930032068c0f6c46709f6009a053c363072e50a413680a7186e0c8417c419383da042400080b70c6e092c0c985ef0e124c3c3998fd4849707b4084800115b62ad4a839407142107b600081ed04a6092c574425380022b22125c22b000202dc12588931409092e319822b088e224c3298a0c83db092c00080b703da2ae2125c001016e07dc31983aa8457216406741ed954609ac561419780fa0d0a0bbc6bf079905be81b8c5882c71584067c0090062001458e8009019e00c427d8af681c7033c57b405589f62b92014d2671365009e30d82fa80131594000946f0012038c013802908de449c663863301c6186c8b191168053077c014800b02c6171402a416388ce186c1254055804a331a006c00d105d00a6135895719ed002601380010052575c5f08001001244c4673822b1a2d00a6000802701c6186c014800900162f045ea802508be065ca4d4029804e00a489895a104f900a65ea82611765009e000946f004e038c30d81df0bb600a415080e3004e0a7c014c00108de449c0148009179500a601480e3088a176c000845108de12141e995d7043205bc924836108c61ccc88b89b329f222e445f87490e9a05dc12987d7102a1eac17994830eee015444086830cb500a6071861b09f22ef48988cac804f038c30d81df0bb60a5c1b8802902c6009c43c87e121c60aa400083710012038c11281ed00020dc400480e30c3656e4868834b01a2059413c8b9c852f176c07181df2ad20a6414b8cc301c60a7e30d85db053d0a5e30d86330c7a220c41a82968533176c320829917950a7e319829e85430aa40054297887e25e423083eb049509f600080e30012) (ReplayFast.packedGroup 6 0x2e4a006d5910019007666b8001003a3362006c4610c4e10fc8de878f001a20b200ec01d1342334a00eccd30e121cc42df864b1fa90066099855f026600140d185e7029e0074013880f12aa006436f81390152027c444802b022e01ae23c871901be534a00cc06b0032245a035c06b0e12046c08c911e823733ec6808d0718c21bdc08d41199f7a3f742718fd480d7197c38491dd02c50076099855f02d600140d181330bce00740a7862b03ce1c24013821d1c2a203c21185570aa215543c886110b5a01ac08c883f286105ae0998709004e47742af865f02c74f347f240198e62006200ec1330abe04cc00281a30bce18ac326802702c6053c36f801d05b20d0408b401d800a068c36f801d043a085410b81c122fe061444585250ab61e1c8d787190d2a231c17241638266053c00281a3101e1c242f3862b004e08744aa86e1081e0a9c0b1816b00d645fc05694311ce23f247ee8fd507663ef2035c0050346179c013820f030a01aa0b5d3eb2932045a035c21d045e01aa0b1c479022d05860b082b31ada418c3b390be82c31cac4438d6d215a1db48324159a20a045a064cfd501923f720a7c563026504e6171840e826700043ca954a823339c40a38ee282070004aa540cf80023ddc61040c98ec6000a047c00119821cd4682406f80021c2420a406bab8a040c06485b4807b000453b83eb1519009e013856b000a068c22c803d05ea11aca51892d134e26d4073888b00d6009c01e8459294600140d185e70bd201e201ec027281200f202ac7310e66302201ec001011e033c01e80790e12550c00281a30eb2009c23793210ad6435422c821d04620f4c02a806f004208e202ac00103820154050820f0e8605946128c131816188ca2a40cf800a068c2f4808f00f30004384954300f1023e13a8026807b00040138005034611bc3849543128624b403c85e9114600f491140798002587c36f8fdc80ab133405088f2807b1164302857712f6269a01dc18502fe13aa013c03b05ea009c00281a30bce023c22c80050346070400d821d08f201542da403b804e00140d185e7011e046401e80550c56179c32684590e1208dc0b287e7011e070486a8563286605ec30787450f0a1d543c1860b134e26f4a5a9327061a51cc35183d30d9a00ec03c8cd3019e1cc43b840cf9156438c53e892480f31ccc3b888ab1166204c41a837d069e1e245d7403b9986245c3b888ab21c600ea02ac1c1139100f60138005034618ac2f3864d08b21c2411b8165011e070486a87e70ac650cc0bd89550c1e1d143c287550f06182c4d389bd296a4c9c18694730d460f4c366803d14f247743b888ab10260df4542403d94e22a2c0d78a7a804f01f400080b71519001602a824d00020014a568df5000a52b40138055007a0a9417f402780020014a56845700aa0bd40b580271bea00f61b880cf01c9001601e9409007a157c03c803d00aa0014661813314f1046e06b811a82674584325895f0cbe3f442df8355188900eea178d06800b0014a04803c800b00f401d813300aa0014095812e800b001400c4133807601540998139049a2f6209cc44700aa507c45f87ab047609345e641339a0e04cc0974135a4ce044205ec7350b7e42ec1049070807704d405e803d00aa43bc1f5800506aa2eac01d8c70826b02f401e805521de2f74223862b0b1a0874683807b0212059428b82370c221164630835318361bb41488405079215e2084c6350436187c0c540bd951e02f47a0874507d6256c54e40bd807a01e402a8109017a57fa084c62b046e029c54e40bd880a521203cc03d00aa00162c6821d08b2023c42a80a30036001201ec00119b201e402a8453294600f49ee8109024a053c05e862d02724bc40b283530269053e00095430e12197c43a9401203904e60008a83153604cc51c403d80aa01e42c6816b007904d6000807b185104960008c76821324b403ccd4700ab015403c8109295a3212084c079281204241a7807900aa52b4661410980f252b402a8a71088204241a38a50821301e4a5680550c56116486a823714e6477453a81650c461df4083c5bf239a06e203cc00100aa01e40bc80ff14d901e602a807908f6041c89380f4820f01e423d87cf249e163410e810708ae4ccca49869f241a04d430e87bf2b2e49ac51e4107800201e402a8a7702320d246244079800201e469440ff800237d2072c0011535038e0008cd080f3015406780e300aa01e449680e481eb000466c4079843a01e422b818706c639fc1ff91250cde4c54a4940e58002317c1a48a8c81c70154067800108ea038c03c892d1981038e22c818706c60ffc8ad4079800201e2067c0cf000237d451c873b1505033e0008cb50e762f2203cc34f14ed015603c8055058a046408b405580020154653861f0e6e01e48778c8d02321d3c1ed85bf022230f202ac0b7000201e41b8821d21de493c23d81b300aa01f41b98453019e046409a88750cbe10dca74874f1fcd033e00083490232315202ac00121de2a34541874f06e60f6c02a9405153501f600091e680f3033c315807904c611f403e40cf800201e40678bbb069e28e2067c0790002033c071834f194d038e30f894e819f000423e8a9b07d604cc4ad8229150502de000847d0f2a557203cc079281201e408b8d070c56116411b80a782ca01ea03ec07b02ca)) (q (ReplayFast.packedGroup 6 0x14162804308a611b429c88db046604fc0e38d6506e64c344e3815700a215bc2aa85571242169c3e2809480870b1402183490249010e98682c5027608e2003c0450086580a002d4070346001402b94531bf20134048845306e623940038232809b11b4229848508da14e4229846d00ae020ca0381a3000a4354046824d058a4c3418e807725e201e4390861305860af402680e508c60bbc18685c102260a64203847326a209242f78ff88123015ca0381a3000a11b44d5853881074d8c041405788da14e4a0381a3000a07140e591e5280e068c00281c5039603a404682c50122580c39092310bde076c1fd80568123072ca0381a3000a0714074808d058a04c412c80568107240c119400788da4c34003853880f303f4073846d01ee027409f81a3000a023407f80578bde096c1798702809b11b4229821d0a72057421b403d85e2108201dc01b04f100a6014803781fe00c2014c07d0079006e1fb829e802b006c00a81d902c600a40078565006e36dc52b85fb28d500dea37801b000100a600d80b1015e1e54009401582420054175836503cd005600d87950206003c014821500361e5401b801480530484007888b014a03bc0e1801b0ac200ec3ca82d500dd006e4ee800f8036003c01480af081a058c42a80f108b2093c1194029803651bc02692c50002575c014944f2659013600d804d016201e2026c04d0cd6092a026c5650dbd006e204840b28de0002007c5610242003c0e081c303fe080c44581b7012215940a981f7025a006c8bc826f053a1b7c056866b047d006e0ff81b7038207f400d403b88aa0f6413b93fd204d00562f480138dbe0bec7f0400f81321584007820f002613442a6855503ee00ec317822080270264007820f002a15942b085b30b6e15dc8cb8013009a0c640a68304809b26a402688cf015a033a026c84105d1004e2d985770b6e0eec009809103ea4822009c5b7077616cc3028d750c1a182c10781272ad652d422a840b22320cd4a27400f802a159404c81210412004c0fb801b024e020c0a980f10ac2159402680570e12003c38486dd0165015e20583ff21ae0bd414e404d93522244146817f001f003c205816705e624ca00dc09100560c643f88056802715942b0801300360d942bb94a5009a04e438480fb085606444d488910942053431782210a9e02cc19f895c802b02642b081ed00360054189831102a615443ce8221041210620f6c09903ee07b41078e790b6601440ca86051ae907de2688555073507b66fd85610aca026409081ed002a00ac146827704de02ca0f6c565024e020c0a982d129ee05fe17d80b308121e547f040b385f60bcc7ee40158ac215948bc809902420054048802b02a60f64028826f0aaa083c36e870903d9005600a85610aee02cc104817f0c5e16cc2a68610816715dc1b28013002a15842b291790132529407d820f084a10ac1b6831b1bf603c4aac862f04424e6429181ed081a09c43ca80b283db0bcc17d9089213e3af426d822a827315dca5280fb084a0c5a04cc1210162026405782eb114a0d9409c41e78ac2277c317812105d615dc052888b0272081c2d9854d044104e60a88577014a0264a5280fb084a04e418d4191884a4caa0b9c4e3106e21b4159401d803a03d666981f703da2bdc07a8b6f032205cc38487311ead03d60f38bcb29a207dc0f680f5058a1c241c684110e6241c20fbc1ed15ee079c5e580f50f26330c66994d1229a32da0f6c1e7179607dc53c81ed0452330a0f6c2f703ce2f2c0f68cc325ae4c320f6c1e7179607dc53c82ff19ae48ec0f642ff83ce2f2c66990ef025632da0fbc1e72ad22f2a0f3c1f703cd0bde3c980f483ef0bdc62580f503ee2dbc2af890519990bde47d80f48003000417b408d8002023217dc0012c3d0be60009400835b00040d642f38002550a173c00110e90b560008ce285a700048ac42cd80022b1a164c00115b10b0e0008a82857b000453642b7800227d2159c0010bc50ac60008b76855f000468942a980022c5a152c0011a550a860008bee853f00046864299800229da14bc00115e909fe0008b1a84fb000457f427980022c7a13ac001156509ce0008b0c84d70004605426380022db2130c0011851094e0008b3c8497000461842498002292a11fc001184108ee0008ca08473000465742358002348a117c0011a5108ae0008d1883ef000466c940903ed08a612681ec83cf079c0fbc1f70452330a0f3ccd3198607dc23081e700022dbc6618cd92b224bfc9ef83d302ca2bdc06f85e717f108a60008cd908c218ac6ba8c4b19a656441f08347082632dc14d8c8483ef330c53c835518960d5c60681e71ac207b61a78c8483cf330c2308cb707c2564466941d38f7a12d2064c1d30191075e73a81e11ea506860eb8a78832f448470841938c5643e400c418b87e200e20c3c7550e2905ee23c878c82f31a544cc416b89ea1b7a0b3c40d0036027c0e094b682c7000406f8b811a120004660911702ce22fa0a7c2f12ac904e605781512a31046e0008b928233588c24e800281bf007406f83eb08762e4410c91171172231440d8835237a2fb4877940d249e33cc3f58cad03320d84191914281bf007406f9117117e21744c288b9103604648778cf1249e1d3c439411987d6037c88b88c5106a46f445f885d130a2faa06fc0010ace) (q (ReplayFast.packedGroup 6 0x11a48ae952d0235035e9ef822e819f007c07f801d02ea17649f289f30fb5026e206921280bb0bb4a3582e4809f14cc02e80c100ba4ab4a0b8759019e4fd41dd95610496026c99b81d50dbe144c13c825b009d0176956878300ba0eec1bb405da55a1e0c02e40cf880206c4a4280c0800f114c20183b90392074415f82330e120bcc90880070e85033638480c88137026c9f686c880c7092c17c8062818f1ac496140bd817a05bc0698b7a816302c40028952816353440589131045e54fc13a8597056102c6058826322620a5c9ef80e2817b035406b8b4e8167165c11740b181fe00e204ec57d02e502667e98fab03e639ba04ad3972b0101e60f4807903c207bc7b140799cd2079472c4031a7ea11bc86d824b07f2046c11787310bb2003431181df047a23b40ce803100f205f409a812480f311bc86d824b089e08e444b828700a203c4b018183071e0e2c7b687c5268e0ab2028c345024900c62378230801b00c4006801c8063014468082d308de590a006c0511a0208d4a048b8b001a02343fa87e3102a00c467682650e6e347a018c0511a0208d403c9453033250245c592690e8a003404680a51a420fc42e6803080f308d40288d0128122e2c9348745001a02345f38079003a1fd43ef881b04ba33b40528d210c6a067c04e4079801a023411a80511a0250245c58be7089a0b4c24d8ced0296347a028c079194601441a7801e80f3110403c8d21001a023485c824d17cd01e603c8ced001a02341fb8d1f095a564400e8461039e2f9a02bc00d011a4f7c68f40519a3e0034046805124ee2f9a028c095001a023411a94d1249e1f3c6768199039a047402b8b8b0b2e18ac147801c801b003405880991a010036028801d0162003468085a5012902c611a8051293e0072006c01f0162348468080b3001a33b40958d1e801b08d4028801d295a2e2c0ef90ef17ce118431a800c81670f841fa8ced184e0d541a78c6b1ac2328a058c051003a34042d2809999da01e622e83e12b22347a028c37100f2014204ac0431a41014611a8d0101620dc404c8051012902c6a048b8a813301e4680801d07b60fbc6768c27013234843448b8b04aa347a04cc0a50469014603c8d010806014203cc01d046a159c11a807921de2f9c230847d03262d7c5c5407980f2348411a847d03262e2c67682131a3d0256676857b1a3d01e611a847d003e064c5c5834f194611e4a66807917cd02166b3935a8087159c0428461008611f408d822f0e760954ac892ff00e600741e9803b07ea0594125811f13aa08e41a381248087010c042c5672ad20a82021c13f044a010c03dc07b156a020c1e983e107ea23b459f8b8d0b1a037c08f85bf14fa22fc42e81b902ca2754106408388c256445c6407b8106021404a9449088200741f585610cbe1ccc3158709013215cc2df807b0c3e29f4095810912b6059445f88ed0e8a497411b885d0f5606d421284230b061ddc1e584050e7a02c46358bfb0a520b0480e40b186a20d1c9568c0481331ccc1f58d1f18e257a4066906911da0d442028c2a812b021400e808d2102059403d8b18810b52b4033808c810711f408d82790f2a01bc6a68125068e458411c406f888211f43ca82b7003a0fac399822f00de1c242b985bf00f6256c30f8a7d02da042405e90bb0e8e1d2c45f90810406217411a8f750b06146c28c81a9037d010e01c804324320a82021c039008623b4041874f07be256c5f540838e9e0f7c1e040438072007c02194490c56020c11b8165031a2eac1a38bbd053604da041c457003a23c40d34043a4322cca01cd569003d00c601c85f70109007e0218a8f003e2a141f0845d0105007e00f87311539007e00f8a3b249e06ec50894d1153e17340188095144a031c48e409580862a3c1fb801f1476087c112948903421f0c3a2845f14de1fbc88195fe808700c43c98095003a1ccc04c8a1107e2007c51d8005144a05c4313804328aa2a12021c095003a1ccc04c8a11003e28ec0028a2502e211b4018945324d20ef4244845114be036c02140998132025400e4099803e28ec8778a851aca2a7c0028a2504262a72021c55f1531007e01880430162007ca9f8a9c80872a3c23080431422007c1b8801916be2892021c01f01322a7c0cf80b3151e0fa402140b381322a7c0cf8635003e00c4a049269144a1d1404ec5cd03150266018809d151e0264058d4091449026604c809d151e00c4052c7932341010e399844117fa1e3c021882e813b0fdc230808281332a141f2844d05722a7200fc01d003e0254547401f88c20074018801f144a52b450883f7010502560188091889e5082041d5911539007e00f807988c22d7a00fc627089a007400f87e121c629ac9a090f10efe034418481650e561bc452f935d1b8629bc1a58a4c803f0074230847d00f208943f6882f237a2a741e98083048609140cc810b003e4b9c1fa92ff149a05944ea8158810718d40d1801fa342007c54240798c4e11340188793151e253c00e80830fda20bcafb91bd150a0f4c1fa83f706c629345088d9b153e18d4094811700f22a72041d0e3283a2a7203cd53f003a00c43c98a8f25fe1184ac8816507a60fd41f08a4d13aa2a1203bca95193a0d3c67d4057887e49ea028c379003901360b281ae804b087c01240438bee512a002c46d1a6600141628030800b) (ReplayFast.packedGroup 6 0x22078c4e30011022e045800881df178400440e98b920022073c4e10011039626f800881c7137400440e189b6002206fc4d90011036e26b800881af12fc00440c789d20022035c6cf00110046008806a813304fc0c94019827e0062049c5ad02bd019603280c71002227c19686b125490186737806109ca3eec9c98ee109be3f1c2aa8f0d0282054c00f40619cde0a9c004850d09ee140c3698fd301323f1c7dd8061135e00d47f580930f6a1ecc8aa917721d246dc92880030e3a46347cc81791f0a25943468d7d07863f8c134852706020dc439f40cf803a3c1463040b9835a007a05bc11913b102ce4948b828113022400440af85e63eb2056c3f71295026e1ab834d193100e6107803881230b8436f407b801206f47e040799b2a05c49e3407792e225ca039c0ad0011004e25280098012004c67d40638abe0232009c0730122018c5c3801304e64f7c15740138026527c039c0670e1250c47f9401380ce502c00940678f260002031c043001233ea021d40900010026018800908fa01da004c03100120c0488f40318ace0002004cc6500c604fc126800108fa00245c3819317c200c45874009849a2f8423c8063027e118403381a300122d7c663400988aa474c004912f0fd900262308d351bb637440858ce7008600244048acc80cf01cc03c843f12f20a041e9806680f320bc8718a7d1a2901ce039882f21c650c487840738f1203d2033c22d19cd018e00f946f18c9015e1fe867e809b015c860804d2199015e02b875d0ed242f202bd0c30ebe42ba026c7632175010ea37911c807b035402b403980f20232018c46107ee564468a400fa502179c2a984fc800f077c7808f071e063c24102809d1de50016399801c800300140038073000202cc13c4005803a003c000800504f1003e14f800104f2001c039914d045d0006000801f00f6003c204840d049600c40138353024900c6003807300f6003c204801d06c20f4c08d945b045d003e000801f00f60f4c0038073053e117407f801d003210ec23f8067023500060038073000200741b080390236113410c800f006200f41ae82a108f2119419d82ef2a2100f603d82390086001c0398001003a00e408d844d0432053a000c07b08121e54205800f28f6000201cc07b0072007420584091a9a092c14f8351024900e6117807b07a600e4026803c807300e4007818926ee00f639b861f088e001c039836106e201ec1e9840d10b20be4173830a801f1c6411c807b001e1e0c01e801d08161024000403d80f600f4206829f068e010a01ec37100f6001c125840f068a1dec092400f80c655a40038073047201ec3ca840d08120074399844706c2118c1e982a10436003c09282f90079018e3c6846f0071010e0078124807308e403d8039003a102c0004039853e001c039807b07a60d84117945b068e046c0268124806301ec018840b081a04ca018c03100f6001c962944f00720a9499682948073033c00388970063001c03d803900e650341508465050a0f4c01880430e8a351c204801d06c20eb440e881321c6018a018c00700f601cca0682a108ca11e414283d30816103400e879506c21e343a283ad103a438c0184063800e01cc00e8361088e1ccc88b80630312046a021c18727764a5423c878d232616e43ca8483066210244d34039850a0a9404d807b07a6001c039874f00860ec414f881d0812438c01c409b800e01cc0cc81ab048e0a8203dc09b00fa007c03d811b0c4e02bc00e809b053e1104003807308ba02dcafb91132a9a20bc1848607024902de04d829f000e0f84039407b815e007404d829f03be08940708123054a01ec15040af81360a7c220800700e611741b083d5015e046c0268125006222e445f8815068e08e4a0682a104361f5c1818737045d0136003807301e21164119804d045d02be14f8371044a189c06f9131129e0a8204dc00700e611bc118811b089a02dc00f912b224e00741b091170e660f6ca7c88bf02ca20543d5948300c6097c057809b01720bb205bc46f0462046c10c8627089a001c039813f224e00741b091170e6622fc46188c5102a1eb4a4180b704be068c6b282a108ca52f45358829024a03441779290816f11bc118811b224e007488b88b91036001c03980b701ae118c11c40d7800e01cc3a783610e660f6ca7c9489075e05942dd8dd4816f001c039874f08de08c408d90d9003a0d8439983db21ea53e4a4482a102ca16ec2e48217045602ac1514039803a00c6a17822e800f001c018801d00720a7c1f58378800f001c13c80b7125a046a05bc031003a54fc1174031806203fc00f82790b4a0a9405b80cf80860a7a05bc007276209e2037c3f1003900e601c829f0806001c13c4067905e1f84a86822e807300e405b405188fa1e5201cc039054211f4028806704f21e548d082a500de037a033c03905420f4c220847d21c2125c152405180720a84220847d07fe1e5413c90b923420a9201cd24f08fa0ef47164031800e0a7c03e801b00720a842309591045d001e003801d000b03fc00f800501ae046a002c225000a019c01882a0800f0fc41bc84010496001c067822e800f100412580db2a5a046c00282a108a60dc423e81df009e03cc11c82d30c46450445c90df2a5e0a943ac8051033603c41b484312c060d6c1498923000d0146028824a81b7)))) (q (q (ReplayFast.packedGroup 6 0x4342fa404b85c61a3c36a867b054e01041e1896504d24da41808eb506e238cc10485f50096159c2af82fc815f0a9c36a82e301b61a4c874926307461adc6c0806d248e46dc05781090b1a17c441e8e40807f0b6417186950d1e1a4436a82a7022a00fc07e80e31d5a3a44760868712c247bc3f98e4721d2491c2ab8ec4822b394c7288e4f1caa01b4020868712c21fcc71a90e9248e155c72b40fd822a03f42058004815f1adc03690e9236e498c9238d810212163470480af0aae3adc763820307523972057ce411c92080c1d480ae822b0b6417186950d1e0a9c73d8e8b1d520454090c7f321d2227408f8eab0aae38fc6c086b51d5e1e0c758411f8dca0c9c358870c81fb160401f82d905c61a5433d82a701fa12bc41c884321d21e9c08a8e7700da1adc6c092471c76155c74040fd8daa036c29380310ade03f417186951cfa04363258e8481fb149c36a80310ade036c16c82e30d2a1a3c15381150fe643a48db810d00c63a34183806d248e20f407e410d85b20b8c36a864b0be21634749810980da132207ece411d1a39f4b078ea481ef4e642f8406380c63aa406d8eb481d71ccc3a940e3a016038474140d78c960272069c3cf01f9032e73a8fc1016303847e640a79d86428c070908c80fb01f47548eb501b63a7a03ec0632106039483c40638012038484a404f9cd601f47344037811a013c01b806312a5013e2af80b0806f032c228806304fe023401b8859280e09d4166844d05521cec12a80f704fa0a5c0b2804f00ae0fec76c83632852455c15a403780c6032c13f8037052e0aa4046825504ea029c70e40cb8196158404640cb80c609fc16480cb05920aa4229808d0c5a112ca1b80f68197018c154801f04fe09d40698383006e0a5a061c063000102be77c8ef701c238da04cc01f126a2c2204ad1471aad023e75f80f11d4501f60788e6480bb3aec75f80e31d61015673380db1cc900a600087cb0052000447d811e808f000c4eb87670eca3f3a014c0010eae000447d840d01ea00a423591270e12011c000813f1ce2051c771855f0209011e8938004805300042359127027e114ca099149030a08c40138709294603d4002813f138a157c906400b801600962f580008017000400587570bce002c201919924d250843608e0929c610a4322854f04f5006608480188017002c012802908160154023839104da36dc2fd805c80ab01f42f380550116002c014840b0c961e340bd878b08560e4435c93831b25022e704913880ab002c014840b00fa009409f8db70242045a014c13f00fa179c0d18099024200a2023c405052253740b586bb0d721232014c01d016609544018d068033399473580df1ccd002e005864b22c2026a005c13f005200dc00c800b004a011c7388fad01160824130826b15ce094a023c08f06ae098439a826a801703b4384809b05ea03ac0054025804a0154076809b08aa04fc0234055812a009438480550c963fca02ac05506ae245a023c479008d00960128095827e00a401b820b0e1202ba012c0a9013e082c1008207027e179c04c81a3004a191432580950abe13fc06189131dce0404aa480cb1f9a560430840c389fe04fc06f81230286030c76e8f65020255242ca80cb109e000a061c143054e04fc97482e101863b447ad8f59020a0c04b0740c381ae1654001884101863ea47c689611ef1030e0a18f8b01863d2c4b08f3e8187055409f81eb0f32030c08687f32a6643a46bd8ed48247037c1538ef51de63c0478492e905c23bfc77e931321d61e6204ac09f004a191409f85e70346026405482010abe04fc27f93391e063d7c0a18ed7020255240658611012a523483b402581ba082c04f85e7004a04863259160804b04fca918025027a1494322864b0c2215e4a46871f0cc219a436b8646823b102c07a40dd8002047409f824d022e026c898924f036643bc82e87cf01ba02a413782e908f64d0c2b1855704ce1b5a04dc13f1262026a08ec001049a04743e5811f823e30fc1a98c04823f0d241a68bfa823b23ec00040ed81da0d5c1a98c6081db03b460d411b813a014c438410982123edc0708fc48213039c0798fb2820f341c1ab8c2a8207158400f40fd9ace0f3207dc56f0aa60b9c00a8d370be6168c3c840878b9a021a07bc107283d03d60008563018b082c0ff8001000e03148cc84f10aa61662062c0010abe001c00087930416001c20493390dbe027438486df079e0132003c0f701fe4be4003820b040a03f47a48fcf01fa2fac2bf857d1fba58947db400781fe001c016c0010abe4ce2003c0ff041600b404e88a7000d00b607f86de800f001c07f800103fe082c2b3809d079e000c0d181030aaa00b42c980f11ebd00b603a80bb005a0f3c0018d671ec63c1c7c980f51db606940d480c504a21e8c034409d82123f147e780db1f6d001e07f80fb0002157c08c813f032e046400080ff0416157c99c86df013a3f3c7db80db000e3f1204ec119000203fc105855f26721b7c084800783be0814105858d013a0f4c2aa8143000d02767678edb1dba027476b41198002159c00f41139fb23f040788fe08213042407180f11f6504267e180df1f69040e7e785931ec903fe2b1800081fb01ac5ce40fb8002064c102815124b9026e60d809b003d03de0ff924e81eb359c7fb87ae8013139400440f389ce) (q (ReplayFast.packedGroup 6 0x1a4c34a800b0066008c00a855f0076003429682a700c21fcc874805500b60c1c2ab889d00a2012c1ba80351f99016e8078eeb01c2016a030c06912ca038478b8eeb00b70c7c7424055805e1a5436a82a71e523c5c07089651c961fcc16d91b71e3601b404b80551e7500ee0178033002a1a44349805a802b02e401d8561002a0b9a02dd0910eda202a01ac00b0d1e1a4437286af00020074067870d0ace17ec6d040238aaa154c01182db1ace020401a401bac0e006a01ac54d0002157c2b38ffb003e581c485876d015d008e153833d0046016c01a8fff20920dd41838c3f1e0a007201ac06100ca1ac4262803505164a9c1d38f3a80cb432479b87610512432c1d292a71ee501863ff880122ee227c4b2811f2041016e8178f2100ca423a02ac65d0cc2498c92d8108809742940708ec8806b1ac426293651df500ce36a802f00161a54349868f209e41ac6fe9005054e25943f9889d00660b6c74b80e100124154830854d1ace581c0004033a052047c83685530aae038a017c0010c9600ba002c39d000900be00087930d221a3c36a800b0d2a1a4c324855f0ace00bc16d8033006a016c025876d1f91012e06d876d1f7900d63498001100e1a443478695001600043c98567005e1b5434980330c92157c16d805b1f860a9c01a8055216240d480890b3064e012a02dc5550aa615348e0807506823fec08b92791a6e1e4202ac6d50d221a3c349869500160004017803305b6159c3c982a7006a3e4c02a80fb20250156036865d0cc225943f990e9236e491c931809702120e8c92c90b6806b1e0c2ab8719022e0c0401a80552c1e40e43b0903a80ab3cbc3b08f2c806b404c3b0901480670b6c153803320b24004826902512ca1fcc44e811f20b6154c2ab905112c23c72019c5670abe1e4c077808d003e159c0c9855f1f4200340098fa901fa57a2017c6d500161a4c02d80010ace157c32487930daa002c349868f0cba00cc6e0807d0aa600d410a808d005e396c0448077015a4a040424035a2fe566a019c0010ace157c32487930d221b5400586930cba00cc01a8061042a01542a992a72b361e44217917e80c3023403b80ad06c64c9201ac6d50d221a3c349869500160004019864900aa157c2aa85530a9a043415380352c4e040c0328060821b359c69b84ff24f21e42081cf03001238e2030c0611cc100ce2b3855f279a00cc02a85552c4d00ce2af8567279a1db401940fd801a341c5c6843f069e497c65487e11ac220bcafb8cf0806700cc2aa89c481f71a543b68f7e81c74154814900512c23c7a025c04b1af501460288eca815f3b2c004909080c300247c7405580aa39a440580e11f85015602a800901ca3eca02dcfa51cc600247d0403580c23f4a019c0350065014684880e1214d012e02091f4806b00d475080db1d5900d6072800920f500ce842909901c23ae2005c68f05c6002c0198035028a39b201ac033001600d416c868f0aa6012c19583252085012e01a855505b2154c19e80510daa012c018801314d1012e025855f0ace299a025c01f0ac208ea019c00b00a200d416c82e30d2a0a9c05780331cbe39844b290eb01c500ce057800b006a1a5434786d5028a00cc7c5864b020603ea019c00b028a016c02880af054e259401987f303be43a4005803505b20a9c0718f9f0c96012a071c65d0cc2360414486b507461fec00140af8016014401a82d90d2a1b540578009028a3dfc7c983072c32154c7e940af806a002c02882d905c61a541538e5f1cc225943f990e9098a154c737400b806a038c057800b0aaa0b6434a8efd1dfe0c1cb0c87d081c715543478f0a815f014401a855505b20b8c34a868f054e38f471d8e4312ca1fcc44e8553023e3912005c0350aaa0b8c71c86d500a2002401a855505c6589c005804b0c963c4a028c0350aaa1a4c028822700a200d416c86950d261a3c7dc8f7b1f1e0c1cb0c85531f7500ce019871b0d0d014617186931cc900d60288693006a3eca028c693006a0b8c73286d501ca0144349803500c7201c0004051806a0b8c3498ea320fe1a3c3498035211a00d434a8693200e1b54349803500a20a9c01986870fe643a44a48d2d1e42155c847405185b240bc16c902b05c63a24072902d007f192c000403585b21b5401f80e100c600d4000864b206500d603186d5007e038434a868f054e00d4000864b214a25243ff917700d100d6031803f006a1b540708695054e155c02887ff100a45dc3dd80af0c9603f44b280e31e2903f6031803f006a1b54070868f054e3c94071c04b03be4f9a057c03f0daa038434a868f054e01a68078965214501462ab80630daa00fc070868f054e014403481ad023101a62ab80692152153c32285670abe02bc6e08f250c220a242d083a31c1102be794865d0cc2051414493cd07460164a5d875a80d31ad445b8f2880a3018c01f86d501c21a5434782a70c961e0c02880690d6a22dc77c8203009501468068fe71e4e0c1c4b28325028a1fdc406805106b1018e36a803f01c2002416c82e30d2a1a3c1538063206240244b287f321d2252484b909d0aae3c8c6c086b50f06426a01fc2d905c61a5434782a7007e39ec7458ea902422592025c6d50be900fe01f82d905c61b5406d804b015e3a3410485f505c60b643258e92809700fc17186950daa1fcc0258e7d0412) (ReplayFast.packedGroup 6 0xe00180050062002c0038f6b03be02fc007801705ae077c05f82a700f6154c03a89151fc23e7c7c58fef06523b9a007c1df000a00c40058007001e0114466807a801f006c7b540058062001c7b580050006077c05f82e30035000e003800301850016003800f0186001c018800f017e0b8c00280c11f6200cc45d401b9f62078c7a94017802e0b7405f400b805a001e00d80070056002c02d8fe08017006c03480070b761b3401c800b1a9603da01cc0f3014d00ae02480c303ae3daa00dc01b00560104857803b1d76039c01c909c8083006c020804700ba031c07290a0808f00e40154041803600ac01dc0470099006e00d80310082033c0d1803b004e42f2020c01b00623dac2c8804e803700c407d80cf0346009c00d403b8b2a163c7b8402f801a015400e4025a7fa0c62011c4510f89005e0ff8002801f07ec0014007804a001c07d80612322005c01f80ca800f003c03e8553007e001a007c03f002e00940078e74802f08040114007802e00fc034854d0aa6001a007cfe101ce3f32003c78b00be095a001c0ff000e12f40078d67079e00bc01180750d86000c956803b1ec63e4c2aa83a91e32323a01dc007097a003c01880e9034500be01783cc800f001c0138031004616dc05b81a2800f001c011806103a602c2011c03f000d006e011909c800f4584018803b00ca010403181a300d2001c2a980b7003603fc02c40078082493c01d80690052001c10880ff29424bf403a934c807701040318073010a4be401d878b002e4b3c704806c8077154c01d401b8a221aec00d86da80db472c012807a80830104031c07d001e02b425e8598808302d4036840501a601b405a804100c61014108809d271e1b82036c063034602d40398065267201b404583cf013901b63c58553016d018e05a80630aa60f3c3c54063816a018c01dc03b00f5018e01380350f15016e02586bd019500ee030803a80b34ce404e40298052046202ac62500f1014e01881a2809f033c0d140499ac601a48cb80530a8214ec9d186110cc201240ad807d0af10126029815b21ee063a023c061050500e603092a7232e00e201dc509267100d635c804a805700d401d90af01e6421a005cfcd0016037c0738ea280173afc070908a801300fc6348009011a3634077806300163f3c0798e688017002c2a68d8d005602e414680751aa20322015cdb91b7a03c46df400b9b1a0272004cd8d013a002c6c680088017363425e802b0016027c4d484d28013011c004804e808f00fc023804e805700c4033803f0dbe00ac3f8865f00aa1554707809b003d00ae01886df007e00ac02480bf018a0a3404981608057012401f82410dbe027405f80c5097a153400580b9043e10cc217807f0055012605f80c504821b7c01f8211294201d404e4047818e03cc03140099f9e00247db402b80e2077405d400f8016011c05a80a900c212d2005c049008e02d404f807d00620284005800f005635442d7821100c2153416b805b022e0164055402b80fa002c015811d019900ae03e80b50152084444582230b561534055400f80fa10340608e0b042201b48bf400b81c615d42d4800b040a003c267802b01b61ce4a518f9a805701f410281608017038c2d48577006202bc054809f03f6154c00780610aaa00ac03e80110f22260400540e3840a027c03e80e30302279a071c0b500fa153411180ab8172044a005c42d28fe002c5fa81948143012402380b500fa0272024c04705c6001405a807d0dae009c35e804920fa412c3b390748093011c05a80050dae1af401386b900fa033c0fd82db05c60b84153804900061d9c7d14049a06241448048f55212e426c3cc90eb0d59011e023804900fa01d405086df0139011e03e80f501c6011410880ab01da16bc02380fb8d7a012a076c0ab0dbe03d4055807d0235038e01880ff0175036e1c987088093012401880db01ea3e8a024c3890062036c7e2876f071201f401880db0092424c28290ed0ed6426206dc04900ea13cc05d40d788ba167a067c04b004e24f2000c2cf0001002e0058000817305a400040b181ae0002057c193000102960528000815b50d400040a79016000204bc5330001023e9348000810b48740004081a332000203ec5e7000101de2f2800080e71934000406d8c920002034c64500010196314800080c3157c000405b8aa6278202ac51500e5012e36f80050dad003e007804a80a303b400f404b8576125a020c6df080a0014019403b818e00248454035811e3aea019c02702ee1b5a017c40501e9009e36f80052271008e7b785932151006e00286de802b0674077955a801752b40134005805e001400580c0800b00cc36a802f0d2a1a4c3478691054e001484690c7203e01049bf87f30ff243a43dd80151e6a15542ab80a72146431416d93492089005684682a7002a029c85182db208a1adc6c040159b820a9c2a9854d218a131482282db1ace3b0c00493e7003642d2002c03b005e00cc34786910daa1a4c34a800b004600140588e74800b00d401d802f006600542b3868f0d221b5434986950016008c15382db1f3e3e2c4b289610fe6429c8748289074a3dbc4888004806b00ec0178033002a157c36a86910d1e1a4c34a800b00460a9c006852d00c21fcc874889d00aa155c01a82db063e3bb408f8ef0806b1b5401786910d1e))) (q (ReplayFast.packedGroup 5 0xa400480530c6a003c5c1844100160b2c476400b801e00a45c192ad00160fd459f8d6100922d3a005c74500520024029800f1706256c5c640098012002ca9588ec8017003c0148b8307c2003c014808317050026007802900f1000e00380090022002c0ef823d012e019c04780a501fe2d840778003008e169c02c8f308023002c02985cd033e025c0478b610e8a119c2478b8c80172e0c1fb80828013002423083f7243249d45fe805310621f7407f8077002a04bca958033195100260218d070c3e17643988011117e00243ee885d00a6002c22c845718c20074037811102ea125434280eb03f21d142b8801701e5002e0058d068023010c683941f0872002e03080210019002690c819f117222fc86f87dd1ba23664027807f19ca042c64c81f11835001e00480ff00c2001c112804100ce00340228ee6800f002c230800b003208940368051007a0044956800d0cda00fc013807507c203e40034019a2c201b2005c65f044a002c02080851dbd002607f80610012016c00680650fd22314226941f1a0d00260048029011a01dc077823d0032034400d8e6b001a008c03587c100ca1f943f187cd0fba00ec00a8047182a2254602402380de00ba00dc009003200a4046807701de089436f80fb006a012c35f88d700aa156c292803904de0b941e98407005d006622880250032012c4d4933b00460b7c36f40198032155402e400980521144112804d0062018c012800904de01cc00d400980520894018845106320c540049202804b45e401240638122008a01fc08d00ee03bc01f8edb006239a202dc46101fe018c029805b00e1018e07f846100f6016e8b0800905ea0894006806307d6007402d8e0e80f700cc230847d0c4e253c00e8ca9010e44442d2807a810f003464783e100c501c60448dd108fa189c4a7808700e2015c00e4089a1be1f7c02f800c810f323c0198ce4810b003437b8c60806300c44bf40518062014203fc087023101f6083811880f700c404c40798166046201ec03d023101de044811880eb1d0408c407380622332038c931023101b61c8811880d30d5c08c4065a71a0462031ce270231017e92f811880bb38c408c405b806245f202cc03127dd015601893c4809f462c08c404d806202fa024c3550231011e0878118808b035408c40418062041201dc149023100e6018810080670d3c08c402d92520462010c0ff12b20082015c0dd0231004e07f80128043004c07780a6800b0934002401f8556444caa6882f0e561bc406887e12c8e370a00dc0b100f500460108010802f01dc911400f806200a4057400b806202f400f40078dee315a002c09b0231) (q (ReplayFast.packedGroup 3 0xc59980610006003402f87e10fd220bc462828117a600cc0348bbd173a1c64aa982c6800b000401480c2800300040218003098200042b680808003000c004800117d6002c0078b33000a087422b927500920d8c36580a31755003e000800317b9002e001806100022fac2ec800b177e2f5c0ba801301b1002e256801c800b000c5ee80d711d90006000824d00d90006004800100162e3406b800500f23584476400b801200045c140098016002404a804918e1002e9ef8d0680130024a96801c8013002404a807c80130fdc04a844d0c4e015c678845d003e5422003c00f0185000e0038003018600a40078b83005a) (ReplayFast.packedGroup 0 0x200ac00140018006000401b4003800a000c5ee8001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36192 : (runProg 6 (evenMask 217) (s36192,get4 s36192 0) p36192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h64 h80 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s36192 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,Z7515,(R u1 Z3 1)⟩,⟨Z600,Z4736,Z600,Z600⟩,⟨Z1444,(R Z5333 u106 106),Z1444,Z1444⟩,⟨(R u45 Z2308 45),Z6542,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3763,Z7748,(R u65 Z130 65)⟩,⟨Z933,(R Z4842 u106 106),Z933,Z933⟩,⟨Z1639,Z5515,Z1639,Z1639⟩,⟨(R u49 Z2525 49),Z6802,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z295,Z4083,Z295,Z295⟩,⟨Z1095,(R (R Z4998 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u104 Z1855 104),(R (R Z5721 u56 56) u120 120),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7071 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z488,Z4345,Z488,Z488⟩,⟨Z1335,Z5143,Z1335,Z1335⟩,⟨Z2156,Z6154,Z2156,Z2156⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7405 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R Z7563 u64 64),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4759,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5377,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2336 45),Z6654,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z176,Z3823,(R Z7786 u64 64),Z176⟩,⟨Z985,(R (R Z4894 u56 56) u120 120),Z985,Z985⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5554,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z6845,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4144,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1148,Z5058,Z1148,Z1148⟩,⟨(R u109 Z1906 109),(R (R Z5803 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2928 113),(R Z7136 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z522,Z4422,Z522,Z522⟩,⟨Z1359,Z5209,Z1359,Z1359⟩,⟨Z2218,(R (R Z6234 u16 16) u80 80),Z2218,Z2218⟩,⟨Z3323,(R (R Z7434 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R Z7622 u64 64),(R u1 Z45 1)⟩,⟨(R Z746 u16 16),Z4787,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5432,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6741,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z193,Z3877,(R Z7841 u64 64),Z193⟩,⟨(R u24 Z1002 24),Z4928,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1786 u39 39),Z5603,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2612 113),Z6875,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z354,Z4216,Z354,Z354⟩,⟨(R Z1199 u88 88),Z5088,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 Z1963 104),Z6006,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z2997 u106 106) u126 126),(R (R Z7191 u16 16) u80 80),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z547,(R Z4527 u106 106),Z547,Z547⟩,⟨Z1402,Z5237,Z1402,Z1402⟩,⟨Z2246,(R (R Z6330 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3373,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R Z7717 u64 64),(R u1 Z92 1)⟩,⟨Z894,Z4814,Z894,Z894⟩,⟨(R u29 Z1556 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z275,Z4012,Z275,Z275⟩,⟨Z1031,Z4968,Z1031,Z1031⟩,⟨Z1828,Z5657,Z1828,Z1828⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z6942 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4296,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1255 29),(R (R Z5111 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6078,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u60 Z3056 60),(R (R Z7298 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z567,(R Z4650 u106 106),Z567,Z567⟩,⟨(R u60 Z1420 60),(R (R Z5273 u56 56) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2262 60),Z6406,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3452,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3545,Z7532,(R u1 Z9 1)⟩,⟨Z607,Z4740,Z607,Z607⟩,⟨Z1451,(R Z5345 u106 106),Z1451,Z1451⟩,⟨(R u109 Z2317 109),Z6558,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z159,Z3774,Z7756,Z159⟩,⟨Z957,Z4850,Z957,Z957⟩,⟨(R Z1655 u80 80),(R Z5525 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),Z6808,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z299,Z4104,Z299,Z299⟩,⟨(R u24 Z1111 24),(R (R Z5008 u56 56) u120 120),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1859,Z5738,Z1859,Z1859⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7076 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z499,Z4369,Z499,Z499⟩,⟨Z1345,Z5159,Z1345,Z1345⟩,⟨Z2160,(R (R Z6174 u16 16) u80 80),Z2160,Z2160⟩,⟨(R u127 Z3255 127),(R (R Z7409 u16 16) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R Z7587 u64 64),(R u65 Z32 65)⟩,⟨(R Z694 u16 16),Z4769,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5398 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z6674,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z181,Z3854,(R Z7796 u64 64),Z181⟩,⟨(R u24 Z990 24),Z4909,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1730,(R (R (R Z5568 u56 56) u106 106) u120 120),Z1730,Z1730⟩,⟨(R u49 Z2578 49),Z6851,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z334,Z4155,Z334,Z334⟩,⟨(R u24 Z1157 24),Z5062,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1930,(R (R (R Z5843 u56 56) u106 106) u120 120),Z1930,Z1930⟩,⟨(R Z2942 u125 125),(R Z7144 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z530,Z4446,Z530,Z530⟩,⟨Z1380,Z5216,Z1380,Z1380⟩,⟨Z2229,Z6258,Z2229,Z2229⟩,⟨Z3331,(R (R Z7439 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R Z7631 u64 64),(R u65 Z65 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4793,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1508 29),Z5438,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u104 Z2475 104),Z6746,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R u65 Z226 65),Z3922,(R Z7850 u64 64),(R u65 Z226 65)⟩,⟨(R u24 Z1006 24),(R (R Z4933 u56 56) u120 120),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1791 u39 39),(R Z5618 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6880 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4238 u56 56) u120 120),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u24 Z1204 24),Z5093,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1969,Z6022,Z1969,Z1969⟩,⟨(R u60 Z3003 60),(R (R Z7196 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z554,(R Z4563 u106 106),Z554,Z554⟩,⟨Z1408,Z5242,Z1408,Z1408⟩,⟨(R u60 Z2250 60),(R (R Z6342 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3384,(R (R Z7458 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,Z7724,(R u1 Z102 1)⟩,⟨Z907,(R Z4819 u106 106),Z907,Z907⟩,⟨(R u93 Z1580 93),Z5475,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z282,Z4028,Z282,Z282⟩,⟨(R Z1038 u88 88),(R (R Z4975 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1838,Z5674,Z1838,Z1838⟩,⟨(R u113 Z2713 113),Z6956,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z465,Z4316,Z465,Z465⟩,⟨(R u93 Z1292 93),(R Z5120 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 Z2067 104),Z6094,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u60 Z3066 60),(R (R Z7305 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z574,(R (R (R Z4658 u56 56) u106 106) u120 120),Z574,Z574⟩,⟨Z1425,(R Z5292 u106 106),Z1425,Z1425⟩,⟨Z2277,Z6426,Z2277,Z2277⟩,⟨Z3458,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7547,(R u65 Z20 65)⟩,⟨(R Z614 u80 80),(R (R Z4747 u56 56) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1462 u124 124),Z5357,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6582,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z164,Z3800,(R Z7767 u64 64),Z164⟩,⟨Z967,(R Z4861 u106 106),Z967,Z967⟩,⟨Z1659,Z5533,Z1659,Z1659⟩,⟨(R u113 Z2550 113),Z6815,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z314,Z4124,Z314,Z314⟩,⟨Z1139,Z5023,Z1139,Z1139⟩,⟨(R u104 Z1863 104),(R Z5768 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u103 Z2829 103),(R (R Z7080 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z508 u106 106),Z4384,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1350,(R (R Z5179 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2198,Z6194,Z2198,Z2198⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7414 u16 16) u80 80),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z7598,(R u1 Z37 1)⟩,⟨Z715,Z4773,Z715,Z715⟩,⟨(R u93 Z1493 93),(R (R Z5408 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z185,Z3863,Z7823,Z185⟩,⟨(R u24 Z994 24),Z4915,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1754,Z5587,Z1754,Z1754⟩,⟨(R u49 Z2588 49),(R Z6855 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4174 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1187,Z5068,Z1187,Z1187⟩,⟨(R Z1945 u40 40),Z5962,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7157 u64 64),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z537,(R (R Z4456 u56 56) u120 120),Z537,Z537⟩,⟨Z1384,Z5224,Z1384,Z1384⟩,⟨(R Z2236 u111 111),Z6282,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3341,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,Z7698,(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4800,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),(R Z5447 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),Z6751,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z247,Z3979,Z247,Z247⟩,⟨Z1017,Z4947,Z1017,Z1017⟩,⟨(R u103 Z1809 103),(R Z5633 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2651 u56 56),(R (R Z6917 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u104 Z392 104),Z4256,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u24 Z1212 24),Z5102,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6038,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u127 Z3037 127),(R (R Z7200 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z558,(R Z4594 u106 106),Z558,Z558⟩,⟨Z1412,(R Z5251 u106 106),Z1412,Z1412⟩,⟨(R u60 Z2254 60),Z6362,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3418,(R (R Z7469 u16 16) u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R Z7731 u64 64),(R u65 Z116 65)⟩,⟨Z922,Z4827,Z922,Z922⟩,⟨(R u93 Z1590 93),(R (R (R Z5490 u56 56) u106 106) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z287,(R (R Z4036 u56 56) u120 120),Z287,Z287⟩,⟨(R u29 Z1044 29),Z4982,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,(R (R (R Z5689 u56 56) u106 106) u120 120),Z1847,Z1847⟩,⟨Z2734,(R Z7033 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z471,Z4331,Z471,Z471⟩,⟨Z1307,Z5129,Z1307,Z1307⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7382 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z581,(R (R Z4678 u56 56) u120 120),Z581,Z581⟩,⟨(R u60 Z1429 60),Z5313,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6446 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3467,(R (R Z7486 u16 16) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,Z7554,(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4754,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1469 29),(R Z5366 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6598 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z172,Z3816,Z7779,Z172⟩,⟨Z972,(R (R Z4872 u56 56) u120 120),Z972,Z972⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5538 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6839,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4132,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1144 u88 88),(R (R (R Z5038 u56 56) u106 106) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1879 45),(R (R Z5779 u56 56) u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7100,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z512,(R (R Z4405 u56 56) u120 120),Z512,Z512⟩,⟨Z1355,Z5198,Z1355,Z1355⟩,⟨Z2211,Z6214,Z2211,Z2211⟩,⟨Z3318,(R (R Z7419 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z7615,(R u1 Z41 1)⟩,⟨(R Z721 u80 80),Z4779,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1500,(R Z5424 u106 106),Z1500,Z1500⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6733 u16 16) u80 80),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z189,Z3873,Z7830,Z189⟩,⟨Z998,Z4924,Z998,Z998⟩,⟨(R Z1762 u106 106),Z5598,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2602 113),Z6866,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4196,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1195 u88 88),Z5077,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1950 u40 40),Z5986,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7171 u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z543,(R (R Z4498 u56 56) u120 120),Z543,Z543⟩,⟨Z1394,Z5229,Z1394,Z1394⟩,⟨(R Z2241 u111 111),(R (R Z6310 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3355,(R (R Z7448 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3677,Z7713,Z88⟩,⟨(R u113 (R u65 Z872 65) 113),Z4804,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),Z5455,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2498 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z265,Z3990,Z265,Z265⟩,⟨Z1024,Z4961,Z1024,Z1024⟩,⟨Z1821,(R (R Z5643 u56 56) u120 120),Z1821,Z1821⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z6937 u16 16) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4264,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1222 24),Z5106,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u103 Z2022 103),Z6058,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u127 Z3044 127),(R (R Z7293 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z562,Z4602,Z562,Z562⟩,⟨Z1416,(R Z5261 u106 106),Z1416,Z1416⟩,⟨(R u60 Z2258 60),Z6382,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3432,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z7736,(R u65 Z126 65)⟩,⟨Z927,(R (R Z4834 u56 56) u120 120),Z927,Z927⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5509,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2521 113),Z6795,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z291,Z4064,Z291,Z291⟩,⟨(R u93 Z1077 93),Z4991,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1851 104),Z5711,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2757 u56 56),Z7059,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z478,Z4336,Z478,Z478⟩,⟨Z1327,(R (R Z5134 u56 56) u120 120),Z1327,Z1327⟩,⟨(R Z2133 u106 106),Z6134,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7400 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4695 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1433 60),Z5318,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2298 45),Z6518,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3495,Z7494,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,Z7516,(R u1 Z4 1)⟩,⟨Z601,Z4737,Z601,Z601⟩,⟨Z1445,Z5334,Z1445,Z1445⟩,⟨(R (R u45 Z2312 45) u61 61),Z6546,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z139,Z3764,Z7749,Z139⟩,⟨Z934,Z4844,Z934,Z934⟩,⟨Z1645,Z5516,Z1645,Z1645⟩,⟨(R u49 Z2526 49),Z6803,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z296,Z4087,Z296,Z296⟩,⟨(R u24 Z1096 24),(R Z5005 u106 106),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u104 Z1856 104),(R Z5732 u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2783 u120 120),(R (R Z7072 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z491,(R (R Z4353 u56 56) u120 120),Z491,Z491⟩,⟨Z1336,(R (R Z5144 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2157,Z6158,Z2157,Z2157⟩,⟨(R u127 Z3242 127),(R (R Z7406 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R Z7565 u64 64),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4761 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6658,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z177,Z3824,(R Z7790 u64 64),Z177⟩,⟨Z986,Z4904,Z986,Z986⟩,⟨Z1712,(R (R Z5555 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2574,(R Z6847 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z331,Z4146,Z331,Z331⟩,⟨(R u24 Z1149 24),Z5059,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5807 u56 56) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2933 113),Z7138,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z524,Z4426,Z524,Z524⟩,⟨Z1360,Z5210,Z1360,Z1360⟩,⟨Z2223,Z6238,Z2223,Z2223⟩,⟨Z3325,(R (R Z7435 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,Z7623,(R u65 Z62 65)⟩,⟨(R Z747 u16 16),Z4788,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),Z5434,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6743,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z194,Z3878,(R Z7842 u64 64),Z194⟩,⟨Z1003,(R Z4930 u106 106),Z1003,Z1003⟩,⟨(R Z1787 u39 39),(R (R Z5604 u56 56) u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2613 113),(R Z6877 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4220,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1200,Z5089,Z1200,Z1200⟩,⟨(R u104 Z1964 104),Z6010,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7192 u16 16) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z548,(R (R Z4538 u56 56) u120 120),Z548,Z548⟩,⟨Z1404,Z5238,Z1404,Z1404⟩,⟨Z2247,(R (R Z6334 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3375,(R (R Z7454 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3715,Z7720,(R u1 Z99 1)⟩,⟨Z904,Z4815,Z904,Z904⟩,⟨(R u29 Z1564 29),Z5464,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z276,Z4015,Z276,Z276⟩,⟨Z1035,(R Z4972 u106 106),Z1035,Z1035⟩,⟨Z1832,Z5658,Z1832,Z1832⟩,⟨Z2681,(R (R Z6943 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z455,(R (R Z4298 u56 56) u120 120),Z455,Z455⟩,⟨(R u93 Z1281 93),Z5116,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6082,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u60 Z3060 60),(R (R Z7300 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z568,(R Z4651 u106 106),Z568,Z568⟩,⟨Z1421,(R Z5278 u106 106),Z1421,Z1421⟩,⟨Z2264,Z6410,Z2264,Z2264⟩,⟨Z3454,(R (R Z7479 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3546,Z7536,(R u1 Z16 1)⟩,⟨Z611,Z4741,Z611,Z611⟩,⟨Z1453,Z5347,Z1453,Z1453⟩,⟨(R u109 Z2322 109),Z6562,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z160,Z3793,(R Z7758 u64 64),Z160⟩,⟨Z958,(R Z4852 u106 106),Z958,Z958⟩,⟨(R (R Z1656 u80 80) u88 88),Z5526,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z6809,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z300,(R (R Z4106 u56 56) u120 120),Z300,Z300⟩,⟨Z1114,(R Z5014 u106 106),Z1114,Z1114⟩,⟨Z1860,(R (R Z5739 u56 56) u120 120),Z1860,Z1860⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R Z7077 u16 16) u80 80),(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z502,Z4370,Z502,Z502⟩,⟨Z1347,(R (R Z5161 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2162,Z6178,Z2162,Z2162⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7588,(R u65 Z34 65)⟩,⟨(R Z695 u16 16),Z4770,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),(R (R (R Z5399 u56 56) u106 106) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z6678,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z182,Z3859,Z7820,Z182⟩,⟨Z991,Z4910,Z991,Z991⟩,⟨Z1735,Z5572,Z1735,Z1735⟩,⟨(R u49 Z2579 49),Z6852,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4163 u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1158 24),Z5064,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1931,(R (R Z5853 u56 56) u120 120),Z1931,Z1931⟩,⟨Z2946,Z7154,Z2946,Z2946⟩⟩,⟨⟨Z531,Z4450,Z531,Z531⟩,⟨Z1381,(R (R Z5218 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2230,Z6266,Z2230,Z2230⟩,⟨Z3333,(R (R Z7440 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,Z7688,(R u65 Z66 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4794,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5439 u56 56) u120 120),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u104 Z2478 104),(R Z6747 u64 64),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3954,(R Z7851 u64 64),(R u65 Z227 65)⟩,⟨(R u24 Z1007 24),Z4940,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 Z1796 103),Z5619,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2617 113),(R Z6882 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,(R (R Z4239 u56 56) u120 120),Z380,Z380⟩,⟨(R u24 Z1206 24),(R Z5095 u106 106),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1975,(R Z6026 u64 64),Z1975,Z1975⟩,⟨(R u60 Z3007 60),(R (R Z7197 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z555,Z4568,Z555,Z555⟩,⟨Z1409,(R (R Z5243 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2251,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2251,Z2251⟩,⟨Z3385,(R (R Z7459 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R Z7726 u64 64),(R u1 Z103 1)⟩,⟨Z908,Z4820,Z908,Z908⟩,⟨(R u93 Z1581 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z283,Z4032,Z283,Z283⟩,⟨(R Z1040 u88 88),Z4979,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1840 u40 40),Z5675,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2714 113),(R Z6958 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z466,Z4318,Z466,Z466⟩,⟨(R u93 Z1293 93),Z5121,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 Z2069 104),Z6102,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u60 Z3067 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z575,(R (R (R Z4659 u56 56) u106 106) u120 120),Z575,Z575⟩,⟨(R u60 Z1426 60),(R (R (R Z5294 u56 56) u106 106) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2286,Z6430,Z2286,Z2286⟩,⟨Z3460,(R (R Z7483 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7549,(R u65 Z21 65)⟩,⟨Z615,Z4751,Z615,Z615⟩,⟨(R Z1463 u124 124),Z5358,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2329,Z6586,Z2329,Z2329⟩⟩,⟨⟨Z165,Z3810,Z7776,Z165⟩,⟨Z968,Z4862,Z968,Z968⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6817 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z317,Z4126,Z317,Z317⟩,⟨Z1140,(R (R Z5025 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1864,(R Z5769 u106 106),Z1864,Z1864⟩,⟨(R u127 (R u103 Z2830 103) 127),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R Z509 u106 106),Z4388,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1352,(R (R Z5183 u56 56) u120 120),Z1352,Z1352⟩,⟨Z2199,Z6198,Z2199,Z2199⟩,⟨(R u127 Z3300 127),(R (R Z7416 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R Z7604 u64 64),(R u1 Z38 1)⟩,⟨(R Z718 u80 80),Z4774,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1494 93),Z5418,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z6726,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z186,Z3864,Z7824,Z186⟩,⟨(R u24 Z995 24),Z4916,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1759 u106 106),Z5588,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2589 49),Z6863,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4175 u56 56) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1190,(R (R Z5069 u56 56) u120 120),Z1190,Z1190⟩,⟨(R Z1946 u40 40),(R (R Z5970 u16 16) u80 80),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z7164,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z539,(R Z4486 u106 106),Z539,Z539⟩,⟨Z1385,Z5225,Z1385,Z1385⟩,⟨(R Z2237 u111 111),(R (R Z6294 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3351,(R (R Z7444 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,Z7702,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4801,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1529 93),Z5448,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2493 49),Z6755,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z261,Z3980,Z261,Z261⟩,⟨Z1018,(R (R Z4948 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1815,(R (R (R Z5634 u56 56) u106 106) u120 120),Z1815,Z1815⟩,⟨Z2664,(R (R Z6932 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4258,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1213 24),Z5103,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z6042 u16 16) u80 80),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u127 Z3038 127),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z559,(R Z4595 u106 106),Z559,Z559⟩,⟨Z1413,(R (R Z5254 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2255,Z6366,Z2255,Z2255⟩,⟨Z3422,(R (R Z7470 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R Z7732 u64 64),(R u65 Z117 65)⟩,⟨Z923,Z4829,Z923,Z923⟩,⟨(R u93 Z1591 93),Z5494,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2517 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z288,Z4051,Z288,Z288⟩,⟨(R u29 Z1057 29),(R Z4984 u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1848,(R (R Z5694 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u62 Z2742 62),(R (R Z7038 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z472,Z4332,Z472,Z472⟩,⟨Z1321,(R Z5131 u106 106),Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z6118,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7394 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z585,(R (R Z4680 u56 56) u120 120),Z585,Z585⟩,⟨Z1430,Z5314,Z1430,Z1430⟩,⟨(R Z2293 u124 124),Z6494,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3488,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7556 u64 64),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4755,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1471 29),(R (R Z5369 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2333 45),Z6630,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z173,Z3817,Z7780,Z173⟩,⟨Z979,(R Z4884 u106 106),Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5544 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z6841,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4133,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1145 u88 88),Z5042,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1880 45),(R Z5796 u106 106),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2893,(R Z7106 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z513,(R (R Z4406 u56 56) u120 120),Z513,Z513⟩,⟨Z1356,Z5199,Z1356,Z1356⟩,⟨Z2212,Z6218,Z2212,Z2212⟩,⟨Z3319,(R (R Z7420 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z7616,(R u1 Z42 1)⟩,⟨Z722,(R (R Z4780 u56 56) u120 120),Z722,Z722⟩,⟨(R u29 Z1501 29),Z5425,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6734,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z190,Z3874,(R Z7831 u64 64),Z190⟩,⟨Z999,Z4925,Z999,Z999⟩,⟨(R Z1763 u106 106),Z5599,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2603 113),(R Z6868 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4200,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1196 u88 88),Z5079,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 Z1951 104),Z5990,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7172 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z544,Z4515,Z544,Z544⟩,⟨Z1395,Z5230,Z1395,Z1395⟩,⟨Z2242,(R (R Z6314 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3357,(R (R Z7449 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,Z7714,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4806 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,(R Z5457 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z6774,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z267,Z3992,Z267,Z267⟩,⟨Z1025,(R (R Z4962 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1822,Z5653,Z1822,Z1822⟩,⟨(R Z2677 u120 120),(R (R Z6939 u16 16) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4272,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u24 Z1223 24) u56 56),(R Z5108 u106 106),(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6062,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R Z3049 u124 124),(R (R Z7294 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z563,Z4604,Z563,Z563⟩,⟨(R u60 Z1417 60),Z5262,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2259 60),Z6386,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3433,(R (R Z7474 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,Z7738,(R u65 Z127 65)⟩,⟨Z930,Z4838,Z930,Z930⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5510,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2522,Z6797,Z2522,Z2522⟩⟩,⟨⟨Z292,Z4068,Z292,Z292⟩,⟨(R u93 Z1082 93),(R Z4995 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,(R (R Z5713 u56 56) u120 120),Z1852,Z1852⟩,⟨Z2770,(R Z7067 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z481,(R Z4342 u106 106),Z481,Z481⟩,⟨Z1329,Z5139,Z1329,Z1329⟩,⟨Z2150,Z6142,Z2150,Z2150⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7401 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z593,(R (R Z4696 u56 56) u120 120),Z593,Z593⟩,⟨Z1440,(R (R Z5323 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u45 Z2299 45),Z6522,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3496,Z7495,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R Z7521 u64 64),(R u1 Z7 1)⟩,⟨Z605,Z4738,Z605,Z605⟩,⟨Z1447,(R (R Z5336 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u109 Z2314 109),Z6550,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z141,Z3765,Z7751,Z141⟩,⟨Z936,(R (R Z4845 u56 56) u120 120),Z936,Z936⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5517 u56 56) u120 120),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R Z6805 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z297,Z4088,Z297,Z297⟩,⟨(R u24 Z1107 24),Z5006,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 Z1857 104),(R Z5733 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7073 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z496,(R (R Z4354 u56 56) u120 120),Z496,Z496⟩,⟨Z1341,(R Z5150 u106 106),Z1341,Z1341⟩,⟨Z2158,Z6162,Z2158,Z2158⟩,⟨(R u127 Z3244 127),(R (R Z7407 u16 16) u80 80),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,Z7581,(R u65 Z30 65)⟩,⟨Z671,(R (R Z4764 u56 56) u120 120),Z671,Z671⟩,⟨(R u93 Z1485 93),Z5385,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2338 45),Z6662,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z178,Z3825,(R Z7793 u64 64),Z178⟩,⟨Z988,Z4905,Z988,Z988⟩,⟨Z1723,(R Z5566 u106 106),Z1723,Z1723⟩,⟨Z2575,Z6849,Z2575,Z2575⟩⟩,⟨⟨Z332,Z4151,Z332,Z332⟩,⟨(R u24 Z1154 24),Z5060,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5838 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2934 113),Z7140,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z525,(R Z4442 u106 106),Z525,Z525⟩,⟨Z1368,Z5211,Z1368,Z1368⟩,⟨Z2224,Z6242,Z2224,Z2224⟩,⟨Z3326,(R (R Z7437 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R Z7626 u64 64),(R u65 Z63 65)⟩,⟨(R Z748 u16 16),Z4789,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5436 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u104 Z2472 104),Z6744,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3879,(R Z7845 u64 64),(R u1 Z195 1)⟩,⟨Z1004,Z4931,Z1004,Z1004⟩,⟨(R Z1788 u39 39),(R Z5610 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2614 113),Z6878,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4226 u106 106),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1202 24),Z5090,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 Z1965 104),Z6014,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2999,(R (R Z7193 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z550,(R (R Z4539 u56 56) u120 120),Z550,Z550⟩,⟨Z1406,(R Z5240 u106 106),Z1406,Z1406⟩,⟨(R u60 Z2248 60),(R (R Z6337 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3378,(R (R Z7455 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,Z7721,(R u1 Z100 1)⟩,⟨Z905,Z4816,Z905,Z905⟩,⟨(R u29 Z1565 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z277,(R Z4022 u106 106),Z277,Z277⟩,⟨(R Z1036 u88 88),Z4973,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1833,(R (R Z5659 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z459,(R (R Z4300 u56 56) u120 120),Z459,Z459⟩,⟨(R u93 Z1286 93),Z5117,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6086,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u60 Z3061 60),(R (R Z7301 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z569,(R Z4654 u106 106),Z569,Z569⟩,⟨(R u60 Z1423 60),Z5279,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2273,Z6414,Z2273,Z2273⟩,⟨Z3455,(R (R Z7480 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z7537,(R u1 Z18 1)⟩,⟨(R Z612 u80 80),(R Z4744 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1456,(R (R Z5348 u56 56) u120 120),Z1456,Z1456⟩,⟨(R u109 Z2324 109),Z6574,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z162,Z3794,(R Z7762 u64 64),Z162⟩,⟨Z959,Z4854,Z959,Z959⟩,⟨(R (R Z1657 u80 80) u88 88),Z5527,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z6811,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z303,(R (R Z4107 u56 56) u120 120),Z303,Z303⟩,⟨Z1127,Z5016,Z1127,Z1127⟩,⟨(R u104 Z1861 104),(R (R Z5743 u56 56) u120 120),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7078 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z506,Z4376,Z506,Z506⟩,⟨Z1348,(R (R (R Z5174 u56 56) u106 106) u120 120),Z1348,Z1348⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7412 u16 16) u80 80),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7590,Z35⟩,⟨Z696,Z4771,Z696,Z696⟩,⟨(R u93 Z1490 93),Z5403,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z6690,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z183,Z3860,Z7821,Z183⟩,⟨Z992,Z4911,Z992,Z992⟩,⟨Z1736,(R (R Z5573 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2586 49),Z6853,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4164 u106 106),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1167,(R Z5066 u106 106),Z1167,Z1167⟩,⟨Z1943,Z5954,Z1943,Z1943⟩,⟨(R u60 Z2949 60),Z7155,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z535,Z4452,Z535,Z535⟩,⟨Z1382,Z5222,Z1382,Z1382⟩,⟨Z2231,Z6270,Z2231,Z2231⟩,⟨Z3337,(R (R Z7441 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z7690,(R u65 Z67 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z4795 u56 56) u120 120),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5443,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z6749 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z232 65),Z3975,(R Z7852 u64 64),(R u65 Z232 65)⟩,⟨(R u24 Z1008 24),Z4942,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1800,(R (R Z5621 u56 56) u120 120),Z1800,Z1800⟩,⟨Z2628,(R (R Z6886 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4240 u56 56) u120 120),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u24 Z1207 24),Z5096,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6030,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u60 Z3008 60),(R (R Z7198 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨Z556,(R (R Z4575 u56 56) u120 120),Z556,Z556⟩,⟨Z1410,Z5247,Z1410,Z1410⟩,⟨(R u60 Z2252 60),Z6350,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3395,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,(R Z7729 u64 64),(R u1 Z104 1)⟩,⟨Z920,Z4821,Z920,Z920⟩,⟨(R u93 Z1582 93),(R Z5488 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z284,(R (R Z4034 u56 56) u120 120),Z284,Z284⟩,⟨(R Z1041 u88 88),Z4980,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z1845 104),(R (R Z5676 u56 56) u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2720 113),(R Z6970 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z469,Z4319,Z469,Z469⟩,⟨(R u93 Z1299 93),Z5122,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u104 Z2071 104),Z6106,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u60 Z3068 60),Z7329,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z579,(R (R (R Z4660 u56 56) u106 106) u120 120),Z579,Z579⟩,⟨Z1427,(R (R Z5299 u56 56) u120 120),Z1427,Z1427⟩,⟨(R (R Z2289 u106 106) u124 124),Z6434,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3462,(R (R Z7484 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7550,(R u65 Z22 65)⟩,⟨(R Z616 u80 80),Z4752,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1464 u124 124),(R (R Z5359 u56 56) u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2330 45),Z6590,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z166,Z3811,Z7777,Z166⟩,⟨Z969,(R (R Z4864 u56 56) u120 120),Z969,Z969⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5536,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z6833,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z321,Z4128,Z321,Z321⟩,⟨(R Z1142 u88 88),(R Z5036 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1868,(R (R (R Z5770 u56 56) u106 106) u120 120),Z1868,Z1868⟩,⟨(R u127 Z2831 127),Z7086,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4393 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1353,Z5194,Z1353,Z1353⟩,⟨Z2209,Z6206,Z2209,Z2209⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7417 u16 16) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z7613,(R u1 Z39 1)⟩,⟨(R Z719 u80 80),Z4775,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1496 93),Z5420,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z6731,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z187,Z3866,(R Z7826 u64 64),Z187⟩,⟨(R u24 Z996 24),(R (R Z4917 u56 56) u120 120),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1760 u106 106),Z5593,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2590 49),Z6864,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z343,(R (R Z4176 u56 56) u120 120),Z343,Z343⟩,⟨Z1192,Z5073,Z1192,Z1192⟩,⟨(R Z1947 u40 40),Z5974,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u60 Z2962 60),(R Z7166 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z541,(R Z4487 u106 106),Z541,Z541⟩,⟨Z1389,Z5226,Z1389,Z1389⟩,⟨(R Z2238 u111 111),(R (R Z6298 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3352,(R (R Z7446 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3674,(R Z7704 u64 64),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4802,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),Z5449,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),Z6759,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z262,Z3986,Z262,Z262⟩,⟨Z1019,Z4953,Z1019,Z1019⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨Z2670,(R (R Z6933 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z408 1),Z4260,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1215 24),Z5104,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6046,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u127 Z3042 127),Z7258,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z560,(R Z4596 u106 106),Z560,Z560⟩,⟨Z1414,Z5258,Z1414,Z1414⟩,⟨(R u60 Z2256 60),Z6374,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3424,(R (R Z7471 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,Z7734,(R u65 Z118 65)⟩,⟨Z924,(R Z4831 u106 106),Z924,Z924⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5495 u56 56) u120 120),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2518 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z4052,Z289,Z289⟩,⟨(R u93 Z1070 93),Z4986,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1849 104),(R (R Z5698 u56 56) u120 120),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u62 Z2751 62),(R (R Z7053 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z475,Z4333,Z475,Z475⟩,⟨Z1322,Z5132,Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z6126,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7396 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4693 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1431 60),Z5316,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6498,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3489,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,Z7558,(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4756,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),(R Z5375 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),Z6638,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z174,Z3818,(R Z7781 u64 64),Z174⟩,⟨Z983,(R (R (R Z4885 u56 56) u106 106) u120 120),Z983,Z983⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5547 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z6842,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,Z4136,Z328,Z328⟩,⟨Z1146,(R (R Z5043 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5797 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2921 113),Z7121,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z518,(R (R Z4407 u56 56) u120 120),Z518,Z518⟩,⟨Z1357,(R (R Z5204 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2214,Z6222,Z2214,Z2214⟩,⟨Z3320,(R (R Z7421 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R Z7617 u64 64),(R u1 Z43 1)⟩,⟨Z724,Z4784,Z724,Z724⟩,⟨(R u29 Z1502 29),Z5426,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6735,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z191,Z3875,(R Z7832 u64 64),Z191⟩,⟨(R u24 Z1000 24),Z4926,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1765,(R Z5601 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2604 113),Z6871,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z347,Z4202,Z347,Z347⟩,⟨(R Z1197 u88 88),Z5083,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 Z1961 104),Z5994,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7173 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z545,Z4516,Z545,Z545⟩,⟨Z1396,(R (R Z5231 u56 56) u120 120),Z1396,Z1396⟩,⟨Z2243,(R (R Z6322 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3359,(R (R Z7450 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3710,Z7715,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4807,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z5458,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z6775,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z268,Z4007,Z268,Z268⟩,⟨Z1029,Z4966,Z1029,Z1029⟩,⟨Z1826,Z5654,Z1826,Z1826⟩,⟨(R Z2678 u124 124),(R (R Z6940 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4278,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u24 Z1224 24) u56 56),Z5109,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6066,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u60 Z3054 60),(R (R Z7296 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z564,(R (R Z4607 u56 56) u120 120),Z564,Z564⟩,⟨Z1418,(R (R Z5264 u56 56) u120 120),Z1418,Z1418⟩,⟨Z2260,Z6390,Z2260,Z2260⟩,⟨Z3434,(R (R Z7476 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,Z7739,(R u65 Z128 65)⟩,⟨Z931,Z4839,Z931,Z931⟩,⟨Z1606,Z5512,Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z6799,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z293,Z4072,Z293,Z293⟩,⟨(R u93 Z1083 93),Z4996,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,(R Z5718 u106 106),Z1853,Z1853⟩,⟨Z2779,(R (R Z7068 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z483,(R Z4343 u106 106),Z483,Z483⟩,⟨Z1330,(R Z5141 u106 106),Z1330,Z1330⟩,⟨Z2151,Z6146,Z2151,Z2151⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7402 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z594,Z4733,Z594,Z594⟩,⟨Z1441,Z5329,Z1441,Z1441⟩,⟨(R u45 Z2302 45),(R Z6530 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3498,Z7498,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R Z7530 u64 64),(R u1 Z8 1)⟩,⟨Z606,Z4739,Z606,Z606⟩,⟨Z1450,Z5342,Z1450,Z1450⟩,⟨(R u109 Z2315 109),Z6554,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z158,Z3773,(R Z7753 u64 64),Z158⟩,⟨Z941,Z4849,Z941,Z941⟩,⟨(R Z1654 u88 88),Z5523,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2529 49),Z6807,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z298,(R Z4095 u106 106),Z298,Z298⟩,⟨(R u24 Z1108 24),Z5007,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1858,(R (R (R Z5734 u56 56) u106 106) u120 120),Z1858,Z1858⟩,⟨(R Z2785 u126 126),(R (R Z7075 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z497,(R (R Z4356 u56 56) u120 120),Z497,Z497⟩,⟨Z1344,(R (R Z5153 u56 56) u120 120),Z1344,Z1344⟩,⟨Z2159,Z6170,Z2159,Z2159⟩,⟨(R u127 Z3246 127),(R (R Z7408 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,Z7582,(R u65 Z31 65)⟩,⟨(R Z693 u16 16),Z4768,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5386 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6666,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z179,Z3830,(R Z7795 u64 64),Z179⟩,⟨Z989,Z4908,Z989,Z989⟩,⟨Z1729,(R Z5567 u106 106),Z1729,Z1729⟩,⟨(R u49 Z2576 49),Z6850,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4152,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1155 24),Z5061,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1924,(R (R (R Z5839 u56 56) u106 106) u120 120),Z1924,Z1924⟩,⟨(R u113 Z2939 113),Z7143,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z529,(R Z4443 u106 106),Z529,Z529⟩,⟨Z1369,(R Z5215 u106 106),Z1369,Z1369⟩,⟨Z2225,Z6254,Z2225,Z2225⟩,⟨Z3328,(R (R Z7438 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R Z7629 u64 64),(R u65 Z64 65)⟩,⟨(R Z771 u80 80),(R Z4792 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5437,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2473,Z6745,Z2473,Z2473⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R Z7847 u64 64),(R u65 Z221 65)⟩,⟨Z1005,Z4932,Z1005,Z1005⟩,⟨Z1789,(R (R Z5613 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z6879,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4227 u106 106),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1203 24),Z5091,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 Z1966 104),Z6018,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u60 Z3002 60),(R (R Z7195 u16 16) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z551,Z4555,Z551,Z551⟩,⟨Z1407,Z5241,Z1407,Z1407⟩,⟨Z2249,(R (R Z6338 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3382,(R (R Z7457 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,(R Z7722 u64 64),(R u1 Z101 1)⟩,⟨Z906,Z4817,Z906,Z906⟩,⟨(R u29 Z1567 29),(R Z5474 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,(R Z4023 u106 106),Z281,Z281⟩,⟨(R Z1037 u88 88),Z4974,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1834,(R (R Z5668 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z460,Z4314,Z460,Z460⟩,⟨(R u93 Z1287 93),Z5118,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6090,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u60 Z3062 60),(R (R Z7304 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z573,(R Z4656 u106 106),Z573,Z573⟩,⟨Z1424,(R (R Z5281 u56 56) u120 120),Z1424,Z1424⟩,⟨Z2275,Z6422,Z2275,Z2275⟩,⟨Z3456,(R (R Z7481 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R Z7538 u64 64),(R u65 Z19 65)⟩,⟨(R Z613 u80 80),Z4745,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1461 u124 124),Z5354,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2326 109),Z6578,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z163,Z3799,(R Z7765 u64 64),Z163⟩,⟨Z960,(R (R Z4855 u56 56) u120 120),Z960,Z960⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5528 u56 56) u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z6812,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,(R (R Z4108 u56 56) u120 120),Z308,Z308⟩,⟨Z1131,(R (R Z5017 u56 56) u120 120),Z1131,Z1131⟩,⟨(R u104 Z1862 104),(R (R Z5757 u56 56) u120 120),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u127 (R u103 Z2827 103) 127),(R (R Z7079 u16 16) u80 80),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4381,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1349,Z5178,Z1349,Z1349⟩,⟨Z2197,Z6190,Z2197,Z2197⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7413 u16 16) u80 80),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R Z7596 u64 64),(R u1 Z36 1)⟩,⟨Z714,Z4772,Z714,Z714⟩,⟨(R u93 Z1491 93),(R (R Z5404 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6694,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z184,Z3861,(R Z7822 u64 64),Z184⟩,⟨Z993,(R Z4914 u106 106),Z993,Z993⟩,⟨Z1737,(R (R Z5577 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2587 49),Z6854,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z340,Z4168,Z340,Z340⟩,⟨Z1186,Z5067,Z1186,Z1186⟩,⟨Z1944,Z5958,Z1944,Z1944⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7156,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z536,(R (R Z4454 u56 56) u120 120),Z536,Z536⟩,⟨Z1383,Z5223,Z1383,Z1383⟩,⟨Z2235,Z6278,Z2235,Z2235⟩,⟨Z3339,(R (R Z7442 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,(R Z7696 u64 64),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4799,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z5445,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z6750,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z244,Z3976,Z244,Z244⟩,⟨Z1009,(R Z4945 u106 106),Z1009,Z1009⟩,⟨(R u103 Z1808 103),(R Z5632 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z2648 60),(R (R Z6902 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u104 Z386 104),Z4254,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u24 Z1209 24),(R (R Z5098 u56 56) u120 120),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6034,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u60 Z3009 60),(R (R Z7199 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z557,(R (R Z4576 u56 56) u120 120),Z557,Z557⟩,⟨Z1411,Z5249,Z1411,Z1411⟩,⟨Z2253,Z6358,Z2253,Z2253⟩,⟨Z3417,(R (R Z7468 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,Z7730,(R u65 Z115 65)⟩,⟨Z921,(R (R Z4822 u56 56) u120 120),Z921,Z921⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5489 u106 106),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2515 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z285,(R (R Z4035 u56 56) u120 120),Z285,Z285⟩,⟨Z1042,Z4981,Z1042,Z1042⟩,⟨Z1846,(R Z5688 u106 106),Z1846,Z1846⟩,⟨(R Z2731 u125 125),(R Z7021 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z470,Z4322,Z470,Z470⟩,⟨Z1304,(R (R Z5123 u56 56) u120 120),Z1304,Z1304⟩,⟨(R (R u104 Z2082 104) u120 120),(R (R Z6110 u16 16) u80 80),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u60 Z3072 60),(R Z7369 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z580,(R (R Z4677 u56 56) u120 120),Z580,Z580⟩,⟨(R u60 Z1428 60),(R (R Z5303 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6438,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3463,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R Z7551 u64 64),(R u65 Z23 65)⟩,⟨(R Z617 u80 80),Z4753,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1468 29),Z5364,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),Z6594,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z167,Z3813,Z7778,Z167⟩,⟨Z970,(R Z4869 u106 106),Z970,Z970⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5537,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6838 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4130,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1143 u88 88),(R Z5037 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,(R (R Z5775 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u103 Z2832 103),(R Z7094 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z511 u106 106),Z4400,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1354,Z5196,Z1354,Z1354⟩,⟨Z2210,Z6210,Z2210,Z2210⟩,⟨Z3317,(R (R Z7418 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z7614,(R u1 Z40 1)⟩,⟨(R Z720 u80 80),(R Z4777 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5422,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2435,Z6732,Z2435,Z2435⟩⟩,⟨⟨Z188,Z3868,Z7828,Z188⟩,⟨Z997,Z4923,Z997,Z997⟩,⟨Z1761,(R (R Z5594 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u49 Z2591 49),Z6865,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4194,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1193,Z5075,Z1193,Z1193⟩,⟨(R Z1948 u40 40),Z5978,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 Z2965 62),(R Z7169 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z542,(R (R Z4497 u56 56) u120 120),Z542,Z542⟩,⟨Z1390,(R Z5228 u106 106),Z1390,Z1390⟩,⟨(R Z2240 u111 111),(R (R Z6306 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3353,(R (R Z7447 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z87,Z3675,Z7712,Z87⟩,⟨(R u113 (R u65 Z866 65) 113),Z4803,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2497 49),Z6760,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z263,Z3988,Z263,Z263⟩,⟨Z1023,Z4957,Z1023,Z1023⟩,⟨Z1820,(R (R Z5639 u56 56) u120 120),Z1820,Z1820⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6936 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4262,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1218 24),Z5105,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6050,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u127 Z3043 127),(R Z7291 u64 64),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z561,Z4600,Z561,Z561⟩,⟨Z1415,Z5259,Z1415,Z1415⟩,⟨Z2257,Z6378,Z2257,Z2257⟩,⟨Z3427,(R (R Z7472 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,Z7735,(R u65 Z125 65)⟩,⟨Z926,Z4833,Z926,Z926⟩,⟨(R u93 Z1593 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z6793,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z290,Z4062,Z290,Z290⟩,⟨(R u93 Z1076 93),(R (R Z4987 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1850 104),(R Z5710 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u62 Z2754 62),Z7058,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z476,Z4334,Z476,Z476⟩,⟨Z1323,Z5133,Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z6130,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7398 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4694 u56 56) u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1432 60),Z5317,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2297 45),Z6510,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3491,Z7490,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7560 u64 64),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4757,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1477 29),Z5376,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6649 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z175,Z3821,Z7784,Z175⟩,⟨Z984,(R (R Z4890 u56 56) u120 120),Z984,Z984⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5552 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z6843,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z329,Z4138,Z329,Z329⟩,⟨(R Z1147 u88 88),(R (R Z5047 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1905 109),(R (R (R Z5798 u56 56) u106 106) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2927 113),(R Z7127 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z519,(R (R Z4408 u56 56) u120 120),Z519,Z519⟩,⟨Z1358,Z5208,Z1358,Z1358⟩,⟨Z2217,Z6226,Z2217,Z2217⟩,⟨Z3321,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,Z7620,(R u1 Z44 1)⟩,⟨(R Z745 u16 16),Z4785,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6739,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z192,Z3876,Z7840,Z192⟩,⟨(R u24 Z1001 24),Z4927,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1774,Z5602,Z1774,Z1774⟩,⟨(R u113 Z2605 113),(R Z6873 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z353,Z4206,Z353,Z353⟩,⟨(R Z1198 u88 88),(R (R Z5084 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z1962 104),Z6002,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7189 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z546,(R Z4526 u106 106),Z546,Z546⟩,⟨Z1401,Z5236,Z1401,Z1401⟩,⟨(R u60 Z2245 60),(R (R Z6326 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3372,(R (R Z7451 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3712,Z7716,(R u1 Z91 1)⟩,⟨Z883,(R (R Z4809 u56 56) u120 120),Z883,Z883⟩,⟨(R u29 Z1555 29),Z5459,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z270,Z4010,Z270,Z270⟩,⟨Z1030,Z4967,Z1030,Z1030⟩,⟨Z1827,(R Z5656 u106 106),Z1827,Z1827⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6941 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4280,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,Z5110,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6074,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u60 Z3055 60),(R (R Z7297 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z565,(R (R Z4608 u56 56) u120 120),Z565,Z565⟩,⟨Z1419,(R Z5270 u106 106),Z1419,Z1419⟩,⟨(R u60 Z2261 60),Z6394,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3451,(R (R Z7477 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R Z7740 u64 64),(R u65 Z129 65)⟩,⟨Z932,Z4840,Z932,Z932⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5514 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z6800,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z294,Z4079,Z294,Z294⟩,⟨Z1091,Z4997,Z1091,Z1091⟩,⟨Z1854,Z5719,Z1854,Z1854⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7069 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z486,(R Z4344 u106 106),Z486,Z486⟩,⟨Z1333,Z5142,Z1333,Z1333⟩,⟨Z2152,Z6150,Z2152,Z2152⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7404 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z599,Z4735,Z599,Z599⟩,⟨Z1442,Z5330,Z1442,Z1442⟩,⟨(R u45 Z2303 45),Z6534,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3500,(R Z7500 u64 64),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36192 ok36192)
